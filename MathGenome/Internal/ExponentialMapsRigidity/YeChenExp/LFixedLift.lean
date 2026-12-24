import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LFixedLift
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L203
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDepth
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInnerKernel
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LReturns

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L201
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L203
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L213
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LBandAvoid
open Filter Set
open scoped ENNReal Function Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.Limits Specs.YeChenExp.LReturns Specs.YeChenExp.Scales
open Specs.YeChenExp.CAnnulusDef Specs.YeChenExp.CReturnDef Specs.YeChenExp.CNesting
open Specs.YeChenExp.LInnerKernel Specs.YeChenExp.LLiftData Specs.YeChenExp.LLiftNormalization
open Specs.YeChenExp.L213 Specs.YeChenExp.LFixedLift
open Specs.YeChenExp.CDepthDef (depth)

/-- The band excludes a first entry outside the inner disk. The time of the
recorded visit bounds the minimizing time, including a possible entry at zero. -/
theorem first_entry_inside_avoided_band
    {param x : ℂ} {r c₀ : ℝ} {k : ℕ} {Dminus D Dplus : Set ℂ}
    (hr : 0 < r) (houter : D ⊆ closure Dminus) (hinner : Dplus ⊆ D)
    (hvisit : ((Exp.f param)^[k]) x ∈ Dplus)
    (hmod : ∀ j ≤ k, ‖((Exp.f param)^[j]) x‖ / r ≥ c₀)
    (hband : ∀ j ≤ k, ((Exp.f param)^[j]) x ∉ closure Dminus \ Dplus) :
    ∃ s ≤ k, ((Exp.f param)^[s]) x ∈ Dplus ∧
      IsFirstLiftEntry param D r c₀ x s (((Exp.f param)^[s]) x) := by
  classical
  let f := Exp.f param
  let h : ∃ j : ℕ, (f^[j]) x ∈ D := ⟨k, hinner hvisit⟩
  let s := Nat.find h
  have hs : (f^[s]) x ∈ D := Nat.find_spec h
  have hsk : s ≤ k := Nat.find_min' h (hinner hvisit)
  have hsplus : (f^[s]) x ∈ Dplus := by
    by_contra hsnot
    exact hband s hsk ⟨houter hs, hsnot⟩
  refine ⟨s, hsk, hsplus, rfl, hs, fun j hj => ⟨Nat.find_min h hj, ?_⟩⟩
  exact (le_div_iff₀ hr).mp (hmod j (hj.le.trans hsk))

/-- Compact containment at an inner edge follows from rectangle coverage and
nesting on the common cylinder. Rectangle coverage can be used at the same
mark as the band theorem. -/
theorem rescaled_visit_neighborhood_inside
    {U : FreeUltrafilter} {r : ℕ → ℝ} {A K : Set ℂ} {f P Q : ℂ → ℂ}
    {p q : ℕ → ℕ} {a b X Xplus : ℝ} {H : ℕ → ℝ}
    {Φ : (n : ℕ) → ℝ → AddCircle (H n) → ℂ}
    (hX : 0 < X) (hplus : X < Xplus)
    (hP : D12Complex.BiholomorphicPair (returnStrip (Ioi 0)) A P Q)
    (hK : IsCompact K) (hsub : K ⊆ P '' {z : ℂ | Xplus < z.re})
    (hAnn : IsSectionAnnulus U Φ (fun n Z => (r n : ℂ) * P Z)
      f p q a b (Ioi 0) X 1) :
    ∀ᶠ n in freeFilter U,
      (fun z : ℂ => (r n : ℂ) * z) '' K ⊆ annulusInnerDisk (Φ n) Xplus := by
  have hKA : K ⊆ A := by
    intro z hz
    obtain ⟨Z, hZ, rfl⟩ := hsub hz
    exact hP.2.2.1 (show 0 < Z.re from hX.trans (hplus.trans hZ))
  let L := Q '' K
  have hL : IsCompact L := hK.image_of_continuousOn
    (fun z hz => (hP.2.1.2 z (hKA hz)).continuousAt.continuousWithinAt)
  have hre : ∀ Z ∈ L, Xplus < Z.re := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨Z, hZ, rfl⟩ := hsub hz
    rwa [hP.2.2.2.2.1 (show 0 < Z.re from hX.trans (hplus.trans hZ))]
  rcases L.eq_empty_or_nonempty with hLempty | hLne
  · exact Eventually.of_forall fun n _ ⟨z, hz, _⟩ =>
      (hLempty ▸ mem_image_of_mem Q hz : Q z ∈ (∅ : Set ℂ)).elim
  obtain ⟨s, hs, hmin⟩ := (hL.image Complex.continuous_re).exists_isLeast
    (hLne.image Complex.re)
  obtain ⟨t, ht, hmax⟩ := (hL.image Complex.continuous_re).exists_isGreatest
    (hLne.image Complex.re)
  have hsplus : Xplus < s := by
    obtain ⟨Z, hZ, rfl⟩ := hs
    exact hre Z hZ
  have hst : s ≤ t := hmin ht
  obtain ⟨M, hM⟩ := hL.isBounded.exists_norm_le
  let α := X / 2
  let γ := t + 1
  let R := max M 1
  have hαX : α < X := by dsimp [α]; linarith
  have hαplus : α ≤ Xplus := (hαX.trans hplus).le
  have htγ : t < γ := by dsimp [γ]; linarith
  have hplusγ : Xplus < γ := hsplus.trans (hst.trans_lt htγ)
  have hI : IsAnnulusInterval (Ioi 0) α γ := by
    refine ⟨hαplus.trans hplusγ.le, fun y hy => ?_⟩
    exact (half_pos hX).trans_le hy.1
  have hX' : X ∈ Ioo α γ := ⟨hαX, hplus.trans hplusγ⟩
  have hαs : α < s := hαplus.trans_lt hsplus
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right ..)
  let ε := (s - Xplus) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hsplus)
  obtain ⟨hnest, hchart⟩ := hAnn.2 α γ hI hX'
  filter_upwards [hnest, hchart s t hαs hst htγ R hR ε hε]
    with n hn hc z hz
  obtain ⟨w, hw, rfl⟩ := hz
  let Z := Q w
  have hZ : Z ∈ L := mem_image_of_mem Q hw
  have hnorm : ‖Z‖ ≤ R := (hM Z hZ).trans (le_max_left ..)
  have him : |Z.im| ≤ R := (Complex.abs_im_le_norm Z).trans hnorm
  have hrect : Z ∈ returnRectangle s t (-R) R :=
    ⟨⟨hmin (mem_image_of_mem _ hZ), hmax (mem_image_of_mem _ hZ)⟩, abs_le.mp him⟩
  obtain ⟨Y, y, hY, hclose, _, heq⟩ := (hc 0).1 Z hrect
  have hYplus : Xplus < Y := by
    have hleft := (abs_lt.mp hclose).1
    dsimp [ε] at hleft
    linarith [hrect.1.1]
  have hband := (hn.2.2.2 Xplus ⟨hαplus, hplusγ.le⟩ γ ⟨hI.1, le_rfl⟩ hplusγ.le).2.2
  have hmem : Φ n Y (↑(annulusBaseHeight (p n) (q n) a b 0 + y) : AddCircle (H n)) ∈
      range (fun u : Ioo Xplus γ × AddCircle (H n) => id (Φ n u.1.val u.2)) :=
    ⟨(⟨Y, hYplus, hY.2⟩, _), rfl⟩
  rw [hband] at hmem
  have hZ_eq : P Z = w := hP.2.2.2.2.2 (hKA hw)
  have heq' : Φ n Y (↑(annulusBaseHeight (p n) (q n) a b 0 + y) : AddCircle (H n)) =
      (r n : ℂ) * w := by
    simpa [CAnnulusDef.annulusIterateChart, CAnnulusDef.annulusTime, hZ_eq] using heq
  change (r n : ℂ) * w ∈ _
  rw [← heq']
  exact (show _ ∈ annulusInnerDisk (Φ n) Xplus \ closure (annulusInnerDisk (Φ n) γ) by
    simpa only [ite_true, id_eq] using hmem).1

/-- The same annulus gives the first-entry assertion for every qualifying
recorded visit at each sufficiently late index. -/
theorem qualifying_visit_first_entry
    {U : FreeUltrafilter} {param : ℂ} {r : ℕ → ℝ}
    {E N : Set ℂ} {P : ℂ → ℂ} {w : ℂ} {η Xminus X Xplus : ℝ}
    {p q : ℕ → ℕ} {a b : ℝ} {H : ℕ → ℝ}
    {Φ : (n : ℕ) → ℝ → AddCircle (H n) → ℂ}
    (hr : ∀ n, 0 < r n) (hminus : 0 < Xminus) (hX : Xminus < X) (hplus : X < Xplus)
    (hAnn : IsSectionAnnulus U Φ (fun n Z => (r n : ℂ) * P Z)
      (Exp.f param) p q a b (Ioi 0) X 1)
    (hN : ∀ᶠ n in freeFilter U,
      (fun z : ℂ => (r n : ℂ) * z) '' closure N ⊆ annulusInnerDisk (Φ n) Xplus)
    (hBand : ∀ᶠ n in freeFilter U, ∀ x k, QualifyingVisit param E N (r n) w η x k →
      ∀ j ≤ k, ((Exp.f param)^[j]) x ∉
        closure (annulusInnerDisk (Φ n) Xminus) \ annulusInnerDisk (Φ n) Xplus) :
    ∀ᶠ n in freeFilter U, ∀ x k, QualifyingVisit param E N (r n) w η x k →
      ∃ s ≤ k, ((Exp.f param)^[s]) x ∈ annulusInnerDisk (Φ n) Xplus ∧
        IsFirstLiftEntry param (annulusInnerDisk (Φ n) X) (r n) (‖w‖ - η)
          x s (((Exp.f param)^[s]) x) := by
  have hI : IsAnnulusInterval (Ioi 0) Xminus Xplus :=
    ⟨(hX.trans hplus).le, fun _ hz => hminus.trans_le hz.1⟩
  filter_upwards [(hAnn.2 Xminus Xplus hI ⟨hX, hplus⟩).1, hN, hBand]
    with n hn hNn hBn x k hk
  let D := annulusInnerDisk (Φ n)
  have htime := hn.2.2.2 Xminus ⟨le_rfl, hI.1⟩ Xplus ⟨hI.1, le_rfl⟩ hI.1
  have hout : closure (D X) ⊆ D Xminus :=
    htime.1.2 Xminus ⟨le_rfl, hI.1⟩ X ⟨hX.le, hplus.le⟩ (by simpa using sub_pos.mpr hX)
  have hin : closure (D Xplus) ⊆ D X :=
    htime.1.2 X ⟨hX.le, hplus.le⟩ Xplus ⟨hI.1, le_rfl⟩
      (by simpa using sub_pos.mpr hplus)
  have hv : ((Exp.f param)^[k]) x ∈ D Xplus := by
    apply hNn
    refine ⟨_, subset_closure hk.2.1, ?_⟩
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr n).ne')
  exact first_entry_inside_avoided_band (hr n)
    (subset_closure.trans (hout.trans subset_closure)) (subset_closure.trans hin)
    hv hk.2.2 (hBn x k hk)

/-- The inner-edge depth bound gives the strict threshold uniformly over
the inner disk, including the periodic center with infinite depth. -/
theorem depth_above_section_of_inner_edge
    {U : FreeUltrafilter} {D Dplus : ℕ → Set ℂ}
    {φ : ℕ → ℂ → ℂ} {H : ℕ → ℝ} {X Xplus : ℝ}
    (hX : 0 ≤ X) (hgap : X < Xplus - X)
    (hdepth : ∀ ε > (0 : ℝ), ∀ᶠ n in freeFilter U, ∀ y ∈ Dplus n,
      ENNReal.ofReal (Xplus - X - ε) ≤ depth (D n) (φ n) (H n) y) :
    ∀ᶠ n in freeFilter U, ∀ y ∈ Dplus n,
      ENNReal.ofReal X < depth (D n) (φ n) (H n) y := by
  let ε := (Xplus - X - X) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hgap)
  have hlt : X < Xplus - X - ε := by dsimp [ε]; linarith
  have hl : ENNReal.ofReal X < ENNReal.ofReal (Xplus - X - ε) :=
    (ENNReal.ofReal_lt_ofReal_iff (hX.trans_lt hlt)).2 hlt
  exact (hdepth ε hε).mono fun n hn y hy => hl.trans_le (hn y hy)

/-- The little-o conclusion of the time basis gives the case (i) cutoff. -/
theorem return_cutoff_ratio {U : FreeUltrafilter} {d p q : ℕ → ℕ}
    (h : Asymptotics.IsLittleO (freeFilter U)
      (fun n => ((p n + q n : ℕ) : ℝ)) (fun n => (d n : ℝ)))
    (hpos : ∀ᶠ n in freeFilter U, 0 < p n + q n) :
    Tendsto (fun n => (d n : ℝ) / (returnTime (p n) (q n) : ℝ)) (freeFilter U) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let C := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right ..)
  filter_upwards [h.def (inv_pos.mpr hC), hpos] with n hn hpn
  have hn' : (p n : ℝ) + (q n : ℝ) ≤ C⁻¹ * (d n : ℝ) := by
    simpa only [Nat.cast_add, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (d n)),
      abs_of_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (p n)) (Nat.cast_nonneg (α := ℝ) (q n)))] using hn
  have hden : (0 : ℝ) < (returnTime (p n) (q n) : ℝ) := by
    exact_mod_cast hpn
  apply (le_max_left B 1).trans
  apply (le_div_iff₀ hden).mpr
  change C * ((p n + q n : ℕ) : ℝ) ≤ (d n : ℝ)
  rw [Nat.cast_add]
  exact (le_inv_mul_iff₀ hC).mp hn'

/-- The ultrafilter limit of the depths retains the full inner-edge lower
bound. Compactness of the extended half-line includes divergence to infinity. -/
theorem first_entry_depth_limit {U : FreeUltrafilter} {D Dplus : ℕ → Set ℂ}
    {φ : ℕ → ℂ → ℂ} {H : ℕ → ℝ} {z : ℕ → ℂ} {a b Δ : ℝ}
    (hΔ : 0 < Δ) (hab : Irrational (a / b))
    (hz : ∀ᶠ n in freeFilter U, z n ∈ Dplus n)
    (hbound : ∀ ε > (0 : ℝ), ∀ᶠ n in freeFilter U, ∀ y ∈ Dplus n,
      ENNReal.ofReal (Δ - ε) ≤ depth (D n) (φ n) (H n) y) :
    ∃ κ : ℝ≥0∞, ENNReal.ofReal Δ ≤ κ ∧ LiftDepthLimit U.1 D φ H z a b κ := by
  let : (freeFilter U).NeBot := U.1.neBot
  let g n := depth (D n) (φ n) (H n) (z n)
  let κ := (U.1.map g).lim
  have hκ : Tendsto g (freeFilter U) (𝓝 κ) := (U.1.map g).le_nhds_lim
  have hlow (ε : ℝ) (hε : 0 < ε) : ENNReal.ofReal (Δ - ε) ≤ κ :=
    ge_of_tendsto hκ ((hz.and (hbound ε hε)).mono fun n hn => hn.2 _ hn.1)
  have hle : ENNReal.ofReal Δ ≤ κ := by
    have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := by
      exact tendsto_id'.mpr nhdsWithin_le_nhds
    have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (Δ - ε)) (𝓝[>] (0 : ℝ))
        (𝓝 (ENNReal.ofReal Δ)) := by
      simpa only [sub_zero] using
        ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := Δ)).sub he)
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    exact le_of_tendsto hlim (hpos.mono fun ε hε => hlow ε hε)
  exact ⟨κ, hle, (ENNReal.ofReal_pos.mpr hΔ).trans_le hle, hκ, fun _ => hab⟩

/-- Choose the lattice basis and the band. Every qualifying visit then
has a first entry at the inner edge before or at the recorded time. -/
theorem fixed_disk_visit_geometry
    (hbasis : L201.return_time_basis_type)
    (hband : LBandAvoid.band_avoidance_type)
    {param : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {d : ℕ → ℕ} {v : ℂ} {E : Set ℂ}
    (hdata : LComponentData.LComponentData param μ U r d v) :
    let A := returnComponent param U r d v
    let S := returnStrip (Ioi 0)
    ∀ (T : AddSubgroup (SignedTime U)),
      (T : Set (SignedTime U)) = signedReturnTimes param U r A →
    ∀ (P Q : ℂ → ℂ) (β : T →+ ℝ),
      D12Complex.BiholomorphicPair S A P Q →
      Function.Injective β →
      ¬ DiscreteTopology (range β) →
      (∀ t : T, EqOn (Q ∘ LAut.toPlaneMap (returnAutomorphism param U r A t) ∘ P)
        (fun Z => Z + (β t : ℂ) * Complex.I) S) →
    ∀ (Z₀ : ℂ) (Xminus X Xplus : ℝ), 0 < Xminus → Xminus < X → X < Xplus →
      Xplus < Z₀.re → X < Xplus - X →
      ∃ (basis : Module.Basis (Fin 2) ℤ T) (p q : ℕ → ℕ)
        (V W : ℕ → Set ℂ) (η : ℝ) (N : Set ℂ),
        let a := β (basis 0)
        let b := -β (basis 1)
        let f := Exp.f param
        let chart := fun n Z => (r n : ℂ) * P Z
        let Φ := fun n => annulusPhi f (chart n) (V n) (W n) (p n) (q n) a b
        let D := fun y n => annulusInnerDisk (Φ n) y
        let w := P Z₀
        (basis 0 : SignedTime U) ∈ positiveReturnTimes param U r A ∧
        (basis 1 : SignedTime U) ∈ positiveReturnTimes param U r A ∧
        signedOfNat U p = (basis 0 : SignedTime U) ∧
        signedOfNat U q = (basis 1 : SignedTime U) ∧
        0 < a ∧ 0 < b ∧ Irrational (a / b) ∧
        Asymp (freeFilter U) (fun n => (p n : ℝ)) (fun n => (q n : ℝ)) ∧
        Tendsto (fun n => (d n : ℝ) / (returnTime (p n) (q n) : ℝ)) (freeFilter U) atTop ∧
        IsSectionAnnulus U Φ chart f p q a b (Ioi 0) X 1 ∧
        0 < η ∧ η < ‖w‖ ∧
        IsOpen N ∧ w ∈ N ∧ IsCompact (closure N) ∧
        closure N ⊆ P '' {Z : ℂ | Xplus < Z.re} ∧
        (∀ᶠ n in freeFilter U, (fun z : ℂ => (r n : ℂ) * z) '' closure N ⊆ D Xplus n) ∧
        (∀ᶠ n in freeFilter U, ∀ x k, QualifyingVisit param E N (r n) w η x k →
          (∀ j ≤ k, (f^[j]) x ∉ closure (D Xminus n) \ D Xplus n) ∧
          ∃ s ≤ k, (f^[s]) x ∈ D Xplus n ∧
            IsFirstLiftEntry param (D X n) (r n) (‖w‖ - η) x s ((f^[s]) x)) := by
  intro A S T hT P Q β hPQ hinj hnd haction Z₀ Xminus X Xplus hminus hX hplus hZ₀ hgap
  obtain ⟨basis, p, q, hp, hq, hpEq, hqEq, ha, hb, hirr, hcomp, _, heff, hsmall⟩ :=
    hbasis hdata T hT S P Q β (Or.inr rfl) hPQ hinj hnd haction
  obtain ⟨V, W, η, N, hann, hη, hηw, _, hNo, hwN, hNc, hNin, hav⟩ :=
    hband hdata T hT P Q β hPQ hinj hnd haction basis p q hp hq hpEq hqEq ha hb
      hirr hcomp heff hsmall Z₀ Xminus X Xplus hminus hX hplus hZ₀ hgap
  have hr := hdata.2.1.1
  have hpp := hp
  obtain ⟨_, p₀, hp₀, hp₀pos, _, _⟩ := hpp
  have hpEq' : signedOfNat U p = signedOfNat U p₀ := hpEq.trans hp₀.symm
  have hpeq : p =ᶠ[freeFilter U] p₀ := by
    change (Germ.ofFun (fun n => (p n : ℤ))) = (Germ.ofFun (fun n => (p₀ n : ℤ))) at hpEq'
    exact (Germ.coe_eq.mp hpEq').mono fun _ hn => Int.ofNat_inj.mp hn
  have hpos : ∀ᶠ n in freeFilter U, 0 < p n + q n :=
    (hpeq.and hp₀pos).mono fun n hn => Nat.add_pos_left (hn.1 ▸ hn.2) (q n)
  have hratio := return_cutoff_ratio hsmall hpos
  have hN := rescaled_visit_neighborhood_inside (hminus.trans hX) hplus hPQ hNc hNin hann
  have hav' := hav.mono fun n hn x k (hk : QualifyingVisit param E N (r n) (P Z₀) η x k) =>
    hn x k hk.2.1 hk.2.2
  have hentry := qualifying_visit_first_entry hr hminus hX hplus hann hN hav'
  exact ⟨basis, p, q, V, W, η, N, hp, hq, hpEq, hqEq, ha, neg_pos.mpr hb, hirr,
    hcomp, hratio, hann, hη, hηw, hNo, hwN, hNc, hNin, hN,
    (hav'.and hentry).mono fun n hn x k hk => ⟨hn.1 x k hk, hn.2 x k hk⟩⟩

/-- The signed-time action extends to every element of the return group
using the positive-time representation of a nonidentity element or its inverse. -/
theorem parabolic_lift_data_of_signed_action
    {param : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {d p q : ℕ → ℕ} {v : ℂ}
    (hdata : LComponentData.LComponentData param μ U r d v) :
    let A := returnComponent param U r d v
    let S := returnStrip (Ioi 0)
    ∀ (T : AddSubgroup (SignedTime U)),
      (T : Set (SignedTime U)) = signedReturnTimes param U r A →
    ∀ (P Q : ℂ → ℂ) (β : T →+ ℝ),
      D12Complex.BiholomorphicPair S A P Q →
      (∀ t : T, EqOn (Q ∘ LAut.toPlaneMap (returnAutomorphism param U r A t) ∘ P)
        (fun Z => Z + (β t : ℂ) * Complex.I) S) →
    Tendsto (fun n => (d n : ℝ) / (returnTime (p n) (q n) : ℝ)) (freeFilter U) atTop →
    ParabolicLiftData U param μ r (fun n Z => (r n : ℂ) * P Z) p q d v P Q := by
  intro A S T hT P Q β hPQ haction hratio
  refine ⟨hdata, hPQ, ?_, Eventually.of_forall (fun _ _ _ => rfl), hratio⟩
  intro g
  by_cases hg : g = 1
  · refine ⟨0, fun Z hZ => ?_⟩
    rw [hg]
    simpa using (YeChenExp.Aut.one_apply (hPQ.2.2.1 hZ))
  obtain ⟨t, ht⟩ := hdata.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg
  have hsigned : ∃ u, SignedReturnLimit param U r A u (g : LAut.Aut A) := by
    rcases ht with ht | ht
    · exact ⟨t, Or.inl ht⟩
    · exact ⟨-t, Or.inr (Or.inr (by simpa only [neg_neg] using ht))⟩
  obtain ⟨u, hu⟩ := hsigned
  obtain ⟨huT, huG⟩ := YeChenExp.returnAutomorphism_spec.mp hu
  have huT' : u ∈ (T : Set (SignedTime U)) := hT.symm ▸ huT
  let τ : T := ⟨u, huT'⟩
  refine ⟨β τ, fun Z hZ => ?_⟩
  have h := haction τ hZ
  change Q (LAut.toPlaneMap (returnAutomorphism param U r A u) (P Z)) =
    Z + (β τ : ℂ) * Complex.I at h
  rw [huG] at h
  have hmem := YeChenExp.Aut.mapsTo (g : LAut.Aut A) (hPQ.2.2.1 hZ)
  rw [← h, hPQ.2.2.2.2.2 hmem]

/-- On the natural index set the parabolic setup uses the identity
enumeration, so its ultrafilter agrees with the return-component filter. -/
theorem parabolic_lift_setup_of_annulus
    {param : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {d p q : ℕ → ℕ} {v : ℂ} {P Q : ℂ → ℂ}
    {a b α γ X : ℝ} {W V : Set ℂ}
    {center : ℕ → ℂ} {φ ψ : ℕ → ℂ → ℂ}
    (hdata : ParabolicLiftData U param μ r (fun n Z => (r n : ℂ) * P Z) p q d v P Q)
    (hann : LiftAnnulusData U.1 param μ r (Ioi 0) (fun n Z => (r n : ℂ) * P Z)
      p q a b α γ X 1 W V center φ ψ) :
    ParabolicLiftSetup U.1 param μ r (fun n Z => (r n : ℂ) * P Z)
      p q d v P Q a b α γ X W V center φ ψ := by
  refine ⟨hann, Equiv.refl ℕ, U, ?_, ?_⟩
  · exact U.1.map_id
  · exact hdata

/-- The normalized disk furnished by the kernel theorem omits zero in its
closure, and the positive rescaling transports this to the original disk. -/
theorem fixed_band_disk_closure_omits_zero
    {param : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {d p q : ℕ → ℕ} {v : ℂ} {a b X : ℝ} {P Q : ℂ → ℂ} {V W : ℕ → Set ℂ}
    (hdata : LComponentData.LComponentData param μ U r d v)
    (hchart : D12Complex.BiholomorphicPair (returnStrip (Ioi 0))
      (returnComponent param U r d v) P Q)
    (hX : 0 < X) :
    let f := Exp.f param
    let chart := fun n Z => (r n : ℂ) * P Z
    let Φ := fun n => annulusPhi f (chart n) (V n) (W n) (p n) (q n) a b
    ReturnData U.1 f (Ioi 0) chart p q a b →
    IsSectionAnnulus U Φ chart f p q a b (Ioi 0) X 1 →
    ∀ᶠ n in freeFilter U, (0 : ℂ) ∉ closure (annulusInnerDisk (Φ n) X) := by
  intro f chart Φ hret hann
  have hzero := (inner_disk_kernel hdata.1.1.1 hdata.2.1 hdata.2.2.2.1
    hdata.2.2.2.2.1 ⟨Q, hchart⟩ hret hX hann).1
  filter_upwards [hzero] with n hn
  let e := Homeomorph.mulLeft₀ (r n : ℂ) (Complex.ofReal_ne_zero.mpr (hdata.2.1.1 n).ne')
  intro hmem
  apply hn
  change (0 : ℂ) ∈ closure (e ⁻¹' annulusInnerDisk (Φ n) X)
  rw [← e.preimage_closure]
  change e 0 ∈ closure (annulusInnerDisk (Φ n) X)
  simpa [e, Homeomorph.coe_mulLeft₀] using hmem

private theorem lifted_stretch_congr_disk
    {U : FreeUltrafilter} {param : ℂ} {D D' : ℕ → Set ℂ}
    {φ ψ : ℕ → ℂ → ℂ} {H : ℕ → ℝ} {x z : ℕ → ℂ} {s T : ℕ → ℕ}
    (heq : D =ᶠ[freeFilter U] D')
    (h : LiftedStretch U.1 param D φ ψ H x z s T) :
    LiftedStretch U.1 param D' φ ψ H x z s T := by
  obtain ⟨hδ, hpos, J, hJ, hN⟩ := h
  refine ⟨hδ, hpos, J, hJ, fun N hNpos => ?_⟩
  obtain ⟨hdiff, F, hevent, hJac⟩ := hN N hNpos
  refine ⟨hdiff, F, ?_, hJac⟩
  filter_upwards [heq, hevent] with n hn hFn
  simpa only [← hn] using hFn

/-- A varying first-entry sequence satisfies the full stretch conclusion
on the band annulus whenever the lift setup represents its same marked
disk. The depth estimate is used on the entire inner-edge disk. -/
theorem qualifying_visits_lift_on_same_disk
    (hlift : parabolic_lifted_stretch_type)
    {U : FreeUltrafilter} {param : ℂ} {μ : ℂ → ℂ} {Γ E N : Set ℂ}
    {r : ℕ → ℝ} {chart : ℕ → ℂ → ℂ} {p q d s k : ℕ → ℕ} {mark w : ℂ}
    {P Q : ℂ → ℂ} {a b α γ X η Δ : ℝ} {W V : Set ℂ}
    {center x : ℕ → ℂ} {φ ψ : ℕ → ℂ → ℂ} {D Dplus : ℕ → Set ℂ}
    (hsetup : ParabolicLiftSetup U.1 param μ r chart p q d mark
      P Q a b α γ X W V center φ ψ)
    (hΓ : CPuzzleDef.PuzzleBoundary param Γ)
    (hE : LiftLebesgueSet μ E) (hη : η < ‖w‖)
    (hab : Irrational (a / b)) (hΔ : 0 < Δ)
    (hsame : ∀ᶠ n in freeFilter U,
      liftDisk (Exp.f param) (chart n) W V (p n) (q n) a b X = D n)
    (hentries : ∀ᶠ n in freeFilter U, ∀ y j, QualifyingVisit param E N (r n) w η y j →
      ∃ i ≤ j, ((Exp.f param)^[i]) y ∈ Dplus n ∧
        IsFirstLiftEntry param (D n) (r n) (‖w‖ - η) y i (((Exp.f param)^[i]) y))
    (hvisit : ∀ᶠ n in freeFilter U, QualifyingVisit param E N (r n) w η (x n) (k n) ∧
      IsFirstLiftEntry param (D n) (r n) (‖w‖ - η) (x n) (s n) (((Exp.f param)^[s n]) (x n))) :
    let z := fun n => ((Exp.f param)^[s n]) (x n)
    let H := fun n => returnHeight (p n) (q n) a b
    (∀ ε > (0 : ℝ), ∀ᶠ n in freeFilter U, ∀ y ∈ Dplus n,
      ENNReal.ofReal (Δ - ε) ≤ depth (D n) (φ n) (H n) y) →
    ∃ κ : ℝ≥0∞, ENNReal.ofReal Δ ≤ κ ∧
      LiftDepthLimit U.1 D φ H z a b κ ∧
      LiftedStretch U.1 param D φ ψ H x z s (fun n => returnTime (p n) (q n)) := by
  intro z H hdepth
  let D' n := liftDisk (Exp.f param) (chart n) W V (p n) (q n) a b X
  have heq : D' =ᶠ[freeFilter U] D := hsame
  have hz : ∀ᶠ n in freeFilter U, z n ∈ Dplus n := by
    filter_upwards [hvisit, hentries] with n ⟨hv, hs⟩ hn
    obtain ⟨t, _, htplus, ht⟩ := hn (x n) (k n) hv
    have hst : s n = t := by
      apply le_antisymm
      · exact le_of_not_gt (fun h => (hs.2.2 t h).1 ht.2.1)
      · exact le_of_not_gt (fun h => (ht.2.2 (s n) h).1 hs.2.1)
    simpa only [z, hst] using htplus
  have hfirst : FirstLiftEntryData U.1 param μ E D' r (‖w‖ - η) x z s := by
    refine ⟨hE, sub_pos.mpr hη, ?_⟩
    filter_upwards [hvisit, heq] with n ⟨hv, hs⟩ he
    exact ⟨hv.1, he ▸ hs⟩
  obtain ⟨κ, hκ, hlim⟩ := first_entry_depth_limit hΔ hab hz hdepth
  obtain ⟨hκpos, hconv, hirr⟩ := hlim
  have hconv' : Tendsto (fun n => depth (D' n) (φ n) (H n) (z n)) (freeFilter U) (𝓝 κ) :=
    hconv.congr' (heq.symm.mono fun n hn => by rw [hn])
  exact ⟨κ, hκ, ⟨hκpos, hconv, hirr⟩, lifted_stretch_congr_disk heq
    (hlift hsetup hΓ hfirst ⟨hκpos, hconv', hirr⟩)⟩


open Specs.YeChenExp.CAnnulus (AnnulusChartOn)
open private annulusPhi_half_open annulusPhi_at_base
  projectedReturnData eventual_rect_transitions projected_annulus_agrees from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation
open private sliceInterpolation annulusSliceHeight_pos annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open private sliceHeight_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private eq_of_circle_eq from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
open private compact_in_rectangle rectangle_compact from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes

/-- The cylinder coverage controls the chosen transition: if the straight
slice first reaches the prescribed error, its cylinder coordinate gives a
strictly smaller error there. -/
private theorem section_transition_bounded
    {f χ : ℂ → ℂ} {U V : Set ℂ} {p q j : ℕ} {a b α γ x δ s t mark : ℝ}
    (hxs : s ≤ x - δ) (hxt : x + δ ≤ t)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hj : j < returnSliceCount p q) (hx : x ∈ Icc α γ)
    (hd : 0 < δ) (hH : max a b + 3 * δ < returnHeight p q a b)
    (hΦ : Topology.IsEmbedding
      (annulusCylinderMap (annulusPhi f χ U V p q a b) α γ))
    (hc : AnnulusChartOn (annulusPhi f χ U V p q a b) id
      (annulusIterateChart f χ p q j) (annulusBaseHeight p q a b j)
      α γ 1 mark s t (max a b + δ) (δ / 3)) :
    ‖annulusTransition f χ U V p q j x -
      ((x : ℂ) + (annulusSliceHeight p q a b j : ℂ) * Complex.I)‖ ≤ δ := by
  let h := annulusSliceHeight p q a b j
  let B := annulusBaseHeight p q a b j
  let Z := annulusSliceCoordinate f χ U V p q a b j x
  let Δ := annulusTransition f χ U V p q j x - ((x : ℂ) + (h : ℂ) * Complex.I)
  change ‖Δ‖ ≤ δ
  by_contra! hlarge
  have hnorm : 0 < ‖Δ‖ := hd.trans hlarge
  have hh : 0 < h := annulusSliceHeight_pos ha hb _
  have hhmax : h ≤ max a b := (sliceHeight_bounds p q a b j).2
  let v := (δ / ‖Δ‖) * h
  have hv : v ∈ Ico 0 h :=
    ⟨mul_nonneg (div_nonneg hd.le hnorm.le) hh.le,
      mul_lt_of_lt_one_left hh ((div_lt_one hnorm).mpr hlarge)⟩
  have herr : Z v - ((x : ℂ) + (v : ℂ) * Complex.I) = (v / h) • Δ := by
    change (annulusSliceCoordinate f χ U V p q a b j x v) - _ = _
    rw [sliceInterpolation]
    change (x : ℂ) + (v / h) • (annulusTransition f χ U V p q j x - (x : ℂ)) - _ = _
    dsimp only [Δ]
    rw [smul_sub, smul_sub, smul_add, show (v / h : ℝ) • ((h : ℂ) * Complex.I) =
      (v : ℂ) * Complex.I by
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hh.ne']]
    abel
  have herror : ‖Z v - ((x : ℂ) + (v : ℂ) * Complex.I)‖ = δ := by
    rw [herr, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hv.1 hh.le)]
    dsimp only [v]
    rw [mul_div_cancel_right₀ _ hh.ne', div_mul_cancel₀ _ hnorm.ne']
  have hre : |(Z v).re - x| ≤ δ := by
    simpa [← herror] using Complex.abs_re_le_norm (Z v - ((x : ℂ) + (v : ℂ) * Complex.I))
  have him : |(Z v).im - v| ≤ δ := by
    simpa [← herror] using Complex.abs_im_le_norm (Z v - ((x : ℂ) + (v : ℂ) * Complex.I))
  have hz : Z v ∈ returnRectangle s t (-(max a b + δ)) (max a b + δ) := by
    obtain ⟨hl, hr⟩ := abs_le.mp hre
    obtain ⟨hl', hr'⟩ := abs_le.mp him
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hv.1], by linarith [hv.2, hhmax]⟩⟩
  obtain ⟨X, Y, hX, hxr, hyi, he⟩ := hc.1 (Z v) hz
  have hvΦ := annulusPhi_half_open (f := f) (χ := χ) (U := U) (V := V) (x := x)
    hp hq ha hb hj hv
  have heq := hΦ.injective (a₁ := (⟨X, Ioo_subset_Icc_self hX⟩, ↑(B + Y)))
    (a₂ := (⟨x, hx⟩, ↑(B + v))) (he.trans hvΦ.symm)
  have hXX : X = x := congrArg (fun t : Icc α γ × AddCircle (returnHeight p q a b) => t.1.val) heq
  have hYv : Y = v := by
    have hcoe : (↑(B + Y) : AddCircle (returnHeight p q a b)) = ↑(B + v) :=
      congrArg Prod.snd heq
    have habs : |(B + Y) - (B + v)| < returnHeight p q a b := by
      rw [show B + Y - (B + v) = (Y - (Z v).im) + ((Z v).im - v) by ring]
      exact (abs_add_le _ _).trans_lt (by linarith [le_max_left a b] )
    exact add_left_cancel (eq_of_circle_eq hcoe habs)
  have hsum := Complex.norm_le_abs_re_add_abs_im (Z v - ((x : ℂ) + (v : ℂ) * Complex.I))
  rw [herror] at hsum
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
    neg_zero, add_zero, zero_add] at hsum
  rw [hXX, abs_sub_comm] at hxr
  rw [hYv, abs_sub_comm] at hyi
  linarith


/-- When the interpolation stays in the controlled chart, the endpoint
identity follows by taking the limit from inside the slice. -/
private theorem controlled_slice_endpoint
    {f χ ρ : ℂ → ℂ} {R U V : Set ℂ} {p q j : ℕ} {a b α γ x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hj : j < returnSliceCount p q) (hx : x ∈ Icc α γ)
    (hf : Continuous f) (hχ : Continuous (χ ∘ ρ))
    (hR : Convex ℝ R) (hfix : EqOn ρ id R) (hxR : (x : ℂ) ∈ R)
    (hTR : annulusTransition f χ U V p q j x ∈ R)
    (hΦ : Continuous (annulusCylinderMap (annulusPhi f χ U V p q a b) α γ)) :
    annulusIterateChart f χ p q j (annulusTransition f χ U V p q j x) =
      annulusIterateChart f χ p q ((j : ℤ) + 1) x := by
  let h := annulusSliceHeight p q a b j
  let B := annulusBaseHeight p q a b j
  let Φ := annulusPhi f χ U V p q a b
  let Z := annulusSliceCoordinate f χ U V p q a b j x
  let P := fun v : ℝ => Φ x (↑(B + v) : AddCircle (returnHeight p q a b))
  let Q := fun v : ℝ => annulusIterateChart f (χ ∘ ρ) p q j (Z v)
  have hh : 0 < h := annulusSliceHeight_pos ha hb _
  let u : ℝ → Icc α γ × AddCircle (returnHeight p q a b) := fun v => (⟨x, hx⟩, ↑(B + v))
  have hu : Continuous u := continuous_const.prodMk
    ((AddCircle.continuous_mk' _).comp (continuous_const.add continuous_id))
  have hP : Continuous P := hΦ.comp hu
  have hZ : Continuous Z := by
    have he : Z = fun v : ℝ => (x : ℂ) + (v / h) •
        (annulusTransition f χ U V p q j x - (x : ℂ)) :=
      funext (sliceInterpolation x)
    rw [he]
    fun_prop
  have hQ : Continuous Q := ((hf.iterate _).comp hχ).comp hZ
  have hZR (v : ℝ) (hv : v ∈ Icc 0 h) : Z v ∈ R := by
    dsimp only [Z]
    rw [sliceInterpolation]
    exact hR.add_smul_sub_mem hxR hTR
      ⟨div_nonneg hv.1 hh.le, (div_le_one hh).mpr hv.2⟩
  have : (𝓝[Ico 0 h] h).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hh.ne]
    exact ⟨hh.le, le_rfl⟩
  have heq : P =ᶠ[𝓝[Ico 0 h] h] Q := by
    filter_upwards [self_mem_nhdsWithin] with v (hv : v ∈ Ico 0 h)
    have he := annulusPhi_half_open (f := f) (χ := χ) (U := U) (V := V) (x := x)
      hp hq ha hb hj hv
    change P v = (f^[annulusTime p q j]) (χ (Z v)) at he
    change P v = (f^[annulusTime p q j]) (χ (ρ (Z v)))
    rwa [hfix (hZR v ⟨hv.1, hv.2.le⟩)]
  have hend : P h = Q h := tendsto_nhds_unique hP.continuousAt.continuousWithinAt
    (hQ.continuousAt.continuousWithinAt.tendsto.congr' heq.symm)
  have hs : annulusBaseHeight p q a b ((j : ℤ) + 1) = B + h := by
    have := annulusBaseHeight_succ p q a b j
    change _ - B = h at this
    linarith
  have hp' : P h = annulusIterateChart f χ p q ((j : ℤ) + 1) x := by
    change Φ x (↑(B + h) : AddCircle (returnHeight p q a b)) = _
    rw [← hs, ← Nat.cast_succ]
    exact annulusPhi_at_base hp hq ha hb (Nat.succ_le_of_lt hj)
  have hz : Z h = annulusTransition f χ U V p q j x := by
    dsimp only [Z]
    rw [sliceInterpolation, div_self hh.ne', one_smul, add_sub_cancel]
  change P h = (f^[annulusTime p q j]) (χ (ρ (Z h))) at hend
  rw [hz, hfix hTR, hp'] at hend
  exact hend.symm

open private height_cells_finite from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams

/-- The sections determined by rectangle coverage agree with the genuine
local transitions on every fixed interval. -/
private theorem covered_annulus_agrees
    {U : FreeUltrafilter} {f : ℂ → ℂ} {χ : ℕ → ℂ → ℂ} {p q : ℕ → ℕ}
    {V W R : ℕ → Set ℂ} {ρ : ℕ → ℂ → ℂ} {a b mark α γ : ℝ}
    (h : ReturnData U.1 f (Ioi 0) χ p q a b)
    (hmark : 0 < mark) (hJ : IsAnnulusInterval (Ioi 0) α γ)
    (hcov : IsSectionAnnulus U
      (fun i => annulusPhi f (χ i) (V i) (W i) (p i) (q i) a b)
      χ f p q a b (Ioi 0) mark 1)
    (hR : ∀ i, Convex ℝ (R i) ∧ EqOn (ρ i) id (R i))
    (hex : ∀ K : Set ℂ, IsCompact K → K ⊆ returnStrip (Ioi 0) →
      ∀ᶠ i in freeFilter U, K ⊆ interior (R i))
    (hcont : ∀ᶠ i in freeFilter U, Continuous (χ i ∘ ρ i) ∧
      ∀ u ≤ returnTime (p i) (q i), InjOn ((f^[u]) ∘ χ i) (R i)) :
    ∀ᶠ i in freeFilter U, EqOn (annulusPhi f (χ i) (V i) (W i) (p i) (q i) a b)
      (annulusPhi f (χ i) (R i) (R i) (p i) (q i) a b) (Icc α γ) := by
  have ⟨hf, _, hI, hne, hord, ha, hb, hpos, hcharts, hp, hq, _⟩ := h
  have hα : 0 < α := hJ.2 ⟨le_rfl, hJ.1⟩
  let δ := α / 4
  let s := α - δ
  let t := γ + δ
  let A := min (α / 2) (mark / 2)
  let G := max t mark + 1
  let M := max a b + δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hM : 0 < M := by dsimp [M]; linarith [le_max_left a b]
  have hAs : A < s := by dsimp [A, s, δ]; linarith [min_le_left (α / 2) (mark / 2)]
  have hst : s ≤ t := by dsimp [s, t]; linarith [hJ.1]
  have htG : t < G := by dsimp [G]; linarith [le_max_left t mark]
  have hAG : IsAnnulusInterval (Ioi 0) A G := by
    refine ⟨hAs.le.trans (hst.trans htG.le), fun x hx => ?_⟩
    exact (lt_min (half_pos hα) (half_pos hmark)).trans_le hx.1
  have hmarkAG : mark ∈ Ioo A G := by
    constructor <;> dsimp [A, G] <;> linarith [min_le_right (α / 2) (mark / 2), le_max_right t mark]
  let K := returnRectangle s t (-M) M
  have hKs : K ⊆ returnStrip (Ioi 0) := fun _ hz =>
    (hAG.2 ⟨le_rfl, hAG.1⟩).trans (hAs.trans_le hz.1.1)
  have hH := returnHeight_tendsto U.1 p q a b ha hb
    (returnSliceCount_tendsto U.1 f (Ioi 0) χ p q a b hI hne hord ha hb hpos hcharts hp hq)
  obtain ⟨hnest, hchart⟩ := hcov.2 A G hAG hmarkAG
  have hT := eventual_rect_transitions h hJ hex (hcont.mono fun _ hi => hi.2) 1 zero_lt_one
  filter_upwards [hpos, hnest, hchart s t hAs hst htG M hM (δ / 3) (by positivity),
    hH.eventually (eventually_gt_atTop (max a b + 3 * δ)),
    hex K (rectangle_compact ..) hKs, hcont, hT]
    with i hi hn hc hHi hKi hci hti x hx
  have hxAG : x ∈ Icc A G :=
    ⟨hAs.le.trans (by dsimp [s]; linarith [hx.1]), (show x ≤ t by dsimp [t]; linarith [hx.2]).trans htG.le⟩
  have hxs : s ≤ x - δ := sub_le_sub_right hx.1 _
  have hxt : x + δ ≤ t := add_le_add_left hx.2 _
  have hxK : (x : ℂ) ∈ K := by
    change x ∈ Icc s t ∧ (0 : ℝ) ∈ Icc (-M) M
    exact ⟨⟨by linarith, by linarith⟩, ⟨neg_nonpos.mpr hM.le, hM.le⟩⟩
  funext θ
  obtain ⟨_, hcell⟩ := height_cells_finite hi.1 hi.2 ha hb
  obtain ⟨j, v, hj, hv, rfl⟩ := hcell θ
  have hbnd := section_transition_bounded hxs hxt hi.1 hi.2 ha hb hj hxAG hδ hHi hn.1 (hc j)
  let T := annulusTransition f (χ i) (V i) (W i) (p i) (q i) j x
  let ℓ := annulusSliceHeight (p i) (q i) a b j
  have hTK : T ∈ K := by
    have hr := (Complex.abs_re_le_norm (T - ((x : ℂ) + (ℓ : ℂ) * Complex.I))).trans hbnd
    have hm := (Complex.abs_im_le_norm (T - ((x : ℂ) + (ℓ : ℂ) * Complex.I))).trans hbnd
    have hr' : |T.re - x| ≤ δ := by simpa using hr
    have hm' : |T.im - ℓ| ≤ δ := by simpa using hm
    obtain ⟨h₁, h₂⟩ := abs_le.mp hr'
    obtain ⟨h₃, h₄⟩ := abs_le.mp hm'
    exact ⟨⟨by linarith, by linarith⟩,
      ⟨by
         have hℓ : 0 < ℓ := annulusSliceHeight_pos ha hb _
         dsimp [M]
         linarith [le_max_left a b],
       by dsimp [M]; linarith [(sliceHeight_bounds (p i) (q i) a b j).2]⟩⟩
  have hTR := interior_subset (hKi hTK)
  have hseam := controlled_slice_endpoint hi.1 hi.2 ha hb hj hxAG hf.continuous hci.1
    (hR i).1 (hR i).2 (interior_subset (hKi hxK)) hTR hn.1.continuous
  obtain ⟨_, htR, htEq, _⟩ := hti x hx j
  have htime : annulusTime (p i) (q i) j ≤ returnTime (p i) (q i) :=
    (annulusTime_lt (Nat.add_pos_left hi.1 _) (j : ℤ)).le
  have hEq := hci.2 _ htime hTR (interior_subset htR) (hseam.trans htEq.symm)
  rw [annulusPhi_half_open hi.1 hi.2 ha hb hj hv, annulusPhi_half_open hi.1 hi.2 ha hb hj hv]
  dsimp only [T] at hEq
  simp only [annulusSliceMap, CAnnulusDef.annulusSliceMap, sliceInterpolation, hEq]


open private section_sides period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

/-- Depth and the centered coordinate can be computed on the projected
chart. Projection forces all its continuous annulus branches to agree with
the controlled local branches, which also describe the avoided band. -/
private theorem band_depth_coordinates
    {U : FreeUltrafilter} {f : ℂ → ℂ} {χ : ℕ → ℂ → ℂ} {p q : ℕ → ℕ}
    {V W : ℕ → Set ℂ} {a b X Xplus : ℝ}
    (h : ReturnData U.1 f (Ioi 0) χ p q a b)
    (hX : 0 < X) (hplus : X < Xplus)
    (hann : IsSectionAnnulus U
      (fun i => annulusPhi f (χ i) (V i) (W i) (p i) (q i) a b)
      χ f p q a b (Ioi 0) X 1) :
    let Φ i := annulusPhi f (χ i) (V i) (W i) (p i) (q i) a b
    let D y i := annulusInnerDisk (Φ i) y
    ∃ (c : ℕ → ℂ) (φ ψ : ℕ → ℂ → ℂ),
      (∀ᶠ i in freeFilter U,
        IsAnnulusRiemannCoordinate (D X i) (c i) (φ i) (ψ i) ∧
        (f^[returnGCD (p i) (q i)]) (c i) = c i ∧
        ∀ z ∈ D X i, (f^[p i]) z = z → z = c i) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ i in freeFilter U, ∀ z ∈ D Xplus i,
        ENNReal.ofReal (Xplus - X - ε) ≤
          depth (D X i) (φ i) (returnHeight (p i) (q i) a b) z := by
  intro Φ D
  obtain ⟨R, ρ, hρ, hrect, hcont, hproject⟩ := projectedReturnData h
  obtain ⟨V', W', σ, c, hσ, hn', hc', hdepth⟩ := annulusDepthRotations hproject hX
  let Φ' i := annulusPhi f (χ i ∘ ρ i) (V' i) (W' i) (p i) (q i) a b
  let D' y i := annulusInnerDisk (Φ' i) y
  have ⟨hf, _, _, _, _, ha, hb, hpos, _, _, _, _⟩ := h
  have hagree (α γ : ℝ) (hJ : IsAnnulusInterval (Ioi 0) α γ) :
      ∀ᶠ i in freeFilter U, EqOn (Φ' i) (Φ i) (Icc α γ) := by
    have hBand := covered_annulus_agrees h hX hJ hann
      (fun i => ⟨(hρ i).1, (hρ i).2.2.1⟩) hrect hcont
    have hT := eventual_rect_transitions h hJ hrect (hcont.mono fun _ hi => hi.2) 1 zero_lt_one
    filter_upwards [hpos, hBand, hn' α γ hJ, hcont, hT] with i hi hbi hni hci hti
    intro x hx
    exact (projected_annulus_agrees hi.1 hi.2 ha hb (hρ i).1 (hρ i).2.1
      (hρ i).2.2.1 (hρ i).2.2.2 hci.2 hf.continuous hci.1 hni.1.continuous
      (fun y hy j => ⟨(hti y hy j).1, (hti y hy j).2.1, (hti y hy j).2.2.1⟩)
      x hx).trans (hbi hx).symm
  let α := X / 2
  let γ := Xplus + 1
  have hα : 0 < α := half_pos hX
  have hXγ : X < γ := hplus.trans (by dsimp [γ]; linarith)
  have hαX : α < X := by dsimp [α]; linarith
  have hJ : IsAnnulusInterval (Ioi 0) α γ :=
    ⟨hαX.le.trans hXγ.le, fun _ hz => hα.trans_le hz.1⟩
  have hXJ : X ∈ Ioo α γ := ⟨hαX, hXγ⟩
  have hYJ : Xplus ∈ Icc α γ := ⟨hαX.le.trans hplus.le, by dsimp [γ]; linarith⟩
  have hDisk : ∀ᶠ i in freeFilter U, EqOn (fun y => D' y i) (fun y => D y i) (Icc α γ) :=
    (hagree α γ hJ).mono fun i hi y hy => congrArg (fun g : AddCircle
      (returnHeight (p i) (q i) a b) → ℂ => annulusInnerDisk (fun _ => g) y) (hi hy)
  have hσ1 : σ = 1 := by
    rcases hσ with hσ1 | hσn
    · exact hσ1
    exfalso
    obtain ⟨i, hi, hd, hnb, hnd⟩ :=
      (hpos.and (hDisk.and ((hann.2 α γ hJ hXJ).1.and (hn' α γ hJ)))).exists
    have hsignB := (hnb.2.2.2 α ⟨le_rfl, hJ.1⟩ γ ⟨hJ.1, le_rfl⟩ hJ.1).1
    have hsignD := (hnd.2.2.2 α ⟨le_rfl, hJ.1⟩ γ ⟨hJ.1, le_rfl⟩ hJ.1).1
    have hbsub := hsignB.2 X (Ioo_subset_Icc_self hXJ) Xplus hYJ (by simp; linarith)
    have hdsub := hsignD.2 Xplus hYJ X (Ioo_subset_Icc_self hXJ) (by rw [hσn]; linarith)
    change closure (D' X i) ⊆ D' Xplus i at hdsub
    have hdx : D' X i = D X i := hd (Ioo_subset_Icc_self hXJ)
    have hdy : D' Xplus i = D Xplus i := hd hYJ
    rw [hdx, hdy] at hdsub
    have hsub : closure (D X i) ⊆ D X i := hdsub.trans (subset_closure.trans hbsub)
    obtain ⟨loop, hloop⟩ := hnb.2.1 X (Ioo_subset_Icc_self hXJ)
    obtain ⟨htrace, _, hside⟩ := section_sides (period_positive hi.1 hi.2 ha hb) hloop
    have hz : Φ i X 0 ∈ frontier (D X i) := by
      rw [hside.frontier_inside, htrace]
      exact mem_range_self _
    exact (disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hside.open_inside))
      hz (hsub (frontier_subset_closure hz))
  have hray : ∀ r : ℝ, 0 ≤ r → X + σ * r ∈ Ioi 0 := by
    intro r hr
    rw [hσ1, one_mul]
    exact add_pos_of_pos_of_nonneg hX hr
  obtain ⟨_, _, ⟨ψ, φ, hpair⟩, hsec⟩ := hdepth hray
  have hcenter := hc' X hX (by simp)
  refine ⟨c, φ, ψ, ?_, ?_⟩
  · filter_upwards [hDisk, hpair, hcenter] with i hd ⟨hp, hzero⟩ hc
    have he : D' X i = D X i := hd (Ioo_subset_Icc_self hXJ)
    rw [← he]
    exact ⟨⟨hc.1, ⟨hp.2.1, hp.1, hp.2.2.2.1, hp.2.2.1, hp.2.2.2.2.2, hp.2.2.2.2.1⟩,
      hzero⟩, hc.2.2.1, hc.2.2.2⟩
  · intro ε hε
    have hdiff : 0 < σ * (Xplus - X) := by rw [hσ1, one_mul]; exact sub_pos.mpr hplus
    filter_upwards [hDisk, (hsec ψ φ hpair).2.1 Xplus (hX.trans hplus) hdiff ε hε]
      with i hd hs z hz
    have h0 : D' X i = D X i := hd (Ioo_subset_Icc_self hXJ)
    have h1 : D' Xplus i = D Xplus i := hd hYJ
    have hxplus : z ∈ D' Xplus i := h1.symm ▸ hz
    have hz' : ENNReal.ofReal (σ * (Xplus - X) - ε) ≤
        depth (D' X i) (φ i) (returnHeight (p i) (q i) a b) z := hs.2.1 z hxplus
    rwa [h0, hσ1, one_mul] at hz'


open private transitions_for_rect annulusNestingOn_congr_sections from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRotation

private theorem fixed_lift_branches
    {U : FreeUltrafilter} {f : ℂ → ℂ} {χ : ℕ → ℂ → ℂ} {p q : ℕ → ℕ}
    {V W : ℕ → Set ℂ} {a b X α γ : ℝ}
    (h : ReturnData U.1 f (Ioi 0) χ p q a b)
    (hJ : IsAnnulusInterval (Ioi 0) α γ) (hX : X ∈ Ioo α γ)
    (hann : IsSectionAnnulus U
      (fun i => annulusPhi f (χ i) (V i) (W i) (p i) (q i) a b)
      χ f p q a b (Ioi 0) X 1) :
    let K := Complex.ofReal '' Icc α γ
    ∃ S : Set ℂ, S ⊆ returnStrip (Ioi 0) ∧
      TendstoUniformlyOn (fun i => returnMap f (χ i) S (p i))
        (fun z => z + (a : ℂ) * Complex.I) (freeFilter U) K ∧
      TendstoUniformlyOn (fun i => annulusBackwardReturn f (χ i) S S (q i))
        (fun z => z + (b : ℂ) * Complex.I) (freeFilter U) K ∧
      ∀ᶠ i in freeFilter U,
        Base.UnivalentOn S (χ i) ∧ K ⊆ returnMapDomain f (χ i) S (p i) ∧
        K ⊆ returnMap f (χ i) S (q i) '' (S ∩ returnMapDomain f (χ i) S (q i)) ∧
        EqOn (annulusPhi f (χ i) (V i) (W i) (p i) (q i) a b)
          (annulusPhi f (χ i) S S (p i) (q i) a b) (Icc α γ) := by
  intro K
  have ⟨hf, _, hi, _, hord, ha, hb, hpos, hcharts, hp, hq, _⟩ := h
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKi : K ⊆ returnStrip (Ioi 0) := by rintro _ ⟨x, hx, rfl⟩; exact hJ.2 hx
  obtain ⟨J, A, B, _, hKJ, _, hbranch, hconv, _⟩ := annulusReturnBranches h K hK hKi
  let P i := returnMap f (χ i) (A i) (p i)
  let Q i := annulusBackwardReturn f (χ i) (A i) (B i) (q i)
  let vert (d : ℝ) (z : ℂ) := z + (d : ℂ) * Complex.I
  let L := K ∪ (vert a '' K ∪ vert b '' K)
  have hv (d : ℝ) : Continuous (vert d) := continuous_id.add continuous_const
  have hL : IsCompact L := hK.union ((hK.image (hv a)).union (hK.image (hv b)))
  have hvi (d : ℝ) : vert d '' K ⊆ returnStrip (Ioi 0) := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [vert, returnStrip, CReturnDef.returnStrip] using hKi hz
  have hLi : L ⊆ returnStrip (Ioi 0) := union_subset hKi (union_subset (hvi a) (hvi b))
  obtain ⟨s, t, u, v, hSi, hLS⟩ := compact_in_rectangle hi hord hL hLi
  let S := interior (returnRectangle s t u v)
  have hSi' : S ⊆ returnStrip (Ioi 0) := interior_subset.trans hSi
  obtain ⟨δ, hδ, hthick⟩ := hL.exists_thickening_subset_open isOpen_interior hLS
  obtain ⟨R, ρ, hρ, hrect, hcont, _⟩ := projectedReturnData h
  have hBand := covered_annulus_agrees h (hJ.2 (Ioo_subset_Icc_self hX)) hJ hann
    (fun i => ⟨(hρ i).1, (hρ i).2.2.1⟩) hrect hcont
  have hT := eventual_rect_transitions h hJ hrect (hcont.mono fun _ hi => hi.2) 1 zero_lt_one
  have hpconv : TendstoUniformlyOn P (vert a) (freeFilter U) K := by
    change TendstoUniformlyOn P (vert a) U.1.toFilter K
    simpa [P, vert, returnMap] using ((hconv 0).1 hK hKJ).2
  have hqconv : TendstoUniformlyOn Q (vert b) (freeFilter U) K := by
    change TendstoUniformlyOn Q (vert b) U.1.toFilter K
    simpa [Q, vert, annulusBackwardReturn] using ((hconv 0).2 hK hKJ).2
  have hmono : K ⊆ S := fun _ hz => hLS (Or.inl hz)
  have hfixed : ∀ᶠ i in freeFilter U,
      Base.UnivalentOn S (χ i) ∧ K ⊆ returnMapDomain f (χ i) S (p i) ∧
      K ⊆ returnMap f (χ i) S (q i) '' (S ∩ returnMapDomain f (χ i) S (q i)) ∧
      EqOn (returnMap f (χ i) S (p i)) (P i) K ∧
      EqOn (annulusBackwardReturn f (χ i) S S (q i)) (Q i) K := by
    filter_upwards [returnIterates_univalent U.1 f (Ioi 0) χ p q a b hf hi hord hcharts hp hq
      1 zero_lt_one s t u v hSi, hbranch,
      Metric.tendstoUniformlyOn_iff.mp hpconv δ hδ,
      Metric.tendstoUniformlyOn_iff.mp hqconv δ hδ] with i ⟨N, hSN, hNi⟩ hbi hpi hqi
    have hχN : Base.UnivalentOn N (χ i) := by simpa using hNi 0 (by simp)
    have hsub : S ⊆ N := interior_subset.trans hSN
    have hχ : Base.UnivalentOn S (χ i) :=
      ⟨⟨isOpen_interior, fun _ hz => hχN.1.2 _ (hsub hz)⟩, hχN.2.mono hsub⟩
    have hqinj : InjOn ((f^[q i]) ∘ χ i) S :=
      (hNi (q i) (by simp [CReturnDef.returnTime])).2.mono hsub
    have hdata : ∀ z ∈ K, returnMap f (χ i) S (p i) z = P i z ∧
        annulusBackwardReturn f (χ i) S S (q i) z = Q i z ∧
        z ∈ returnMapDomain f (χ i) S (p i) ∧
        z ∈ returnMap f (χ i) S (q i) '' (S ∩ returnMapDomain f (χ i) S (q i)) := by
      intro z hz
      have hP : P i z ∈ S := hthick (Metric.mem_thickening_iff.mpr
        ⟨_, Or.inr (Or.inl ⟨_, hz, rfl⟩), (dist_comm _ _).trans_lt (hpi z hz)⟩)
      have hQ : Q i z ∈ S := hthick (Metric.mem_thickening_iff.mpr
        ⟨_, Or.inr (Or.inr ⟨_, hz, rfl⟩), (dist_comm _ _).trans_lt (hqi z hz)⟩)
      have hdom := hbi.2.2.2.2.1 (hKJ hz)
      have hmem : z ∈ returnMap f (χ i) (A i) (q i) '' (B i ∩ returnMapDomain f (χ i) (A i) (q i)) := by
        obtain ⟨y, hy, he⟩ := hbi.2.2.2.2.2.1 (hKJ hz)
        exact ⟨y, ⟨hy, hbi.2.2.1 hy⟩, he⟩
      exact transitions_for_rect hχ.2 hqinj (hmono hz) hP hQ
        (returnMap_spec hdom).2 (annulusBackwardReturn_spec hmem).2
    exact ⟨hχ, fun z hz => (hdata z hz).2.2.1, fun z hz => (hdata z hz).2.2.2,
      fun z hz => (hdata z hz).1, fun z hz => (hdata z hz).2.1⟩
  refine ⟨S, hSi', hpconv.congr (hfixed.mono fun _ hi => hi.2.2.2.1.symm),
    hqconv.congr (hfixed.mono fun _ hi => hi.2.2.2.2.symm), ?_⟩
  filter_upwards [hpos, hfixed, hBand, hT, hcont,
    hrect (returnRectangle s t u v) (rectangle_compact ..) hSi]
    with i hpi ⟨hχ, hpd, hqd, _, _⟩ hbi hti hci hbox
  refine ⟨hχ, hpd, hqd, fun x hx => (hbi hx).trans ?_⟩
  funext θ
  obtain ⟨_, hcell⟩ := height_cells_finite hpi.1 hpi.2 ha hb
  obtain ⟨j, y, hj, hy, rfl⟩ := hcell θ
  have hxK : (x : ℂ) ∈ K := ⟨x, hx, rfl⟩
  have hst := annulusTransition_identity hpi.1 hpi.2 (hpd hxK) (hqd hxK) j
  have hstS : annulusTransition f (χ i) S S (p i) (q i) j (x : ℂ) ∈ S := by
    unfold annulusTransition CAnnulusDef.annulusTransition
    split
    · exact (returnMap_spec (hpd hxK)).1
    · exact (annulusBackwardReturn_spec (hqd hxK)).1.1
  obtain ⟨_, htr, hte, _⟩ := hti x hx j
  have htime : annulusTime (p i) (q i) j ≤ returnTime (p i) (q i) :=
    (annulusTime_lt (Nat.add_pos_left hpi.1 _) (j : ℤ)).le
  have he := hci.2 _ htime (interior_subset htr) (interior_subset (hbox (interior_subset hstS)))
    (hte.trans hst.symm)
  rw [annulusPhi_half_open hpi.1 hpi.2 ha hb hj hy, annulusPhi_half_open hpi.1 hpi.2 ha hb hj hy]
  simp only [annulusSliceMap, CAnnulusDef.annulusSliceMap, sliceInterpolation, he]


theorem fixed_disk_first_entry_lift_conditional
    (hbasis : L201.return_time_basis_type)
    (hoverlap : L203.return_chart_overlap_type)
    (hlift : L213.parabolic_lifted_stretch_type)
    (hband : LBandAvoid.band_avoidance_type) :
    fixed_disk_first_entry_lift_type := by
  intro param μ U r d v Γ E hdata hΓ hE A I S T hT P Q β hPQ hinj hnd haction
    Z₀ Xminus X Xplus hminus hX hplus hZ₀ hgap w f chart
  obtain ⟨basis, p, q, V, W, η, N, hp, hq, hpEq, hqEq, ha, hb, hirr, hcomp,
    hratio, hann, hη, hηw, hNo, hwN, hNc, hNin, hN, hentries⟩ :=
    fixed_disk_visit_geometry (E := E) hbasis hband hdata T hT P Q β hPQ hinj hnd haction
      Z₀ Xminus X Xplus hminus hX hplus hZ₀ hgap
  let a := β (basis 0)
  let b := -β (basis 1)
  let Φ n := annulusPhi f (chart n) (V n) (W n) (p n) (q n) a b
  let D y n := annulusInnerDisk (Φ n) y
  have hret : ReturnData U.1 f (Ioi 0) chart p q a b :=
    hoverlap hdata T hT I P Q β (Or.inr rfl) hPQ hinj hnd haction basis p q hp hq hpEq hqEq
      ha (neg_pos.mp hb) hcomp
  have hXpos : 0 < X := hminus.trans hX
  have hzero := fixed_band_disk_closure_omits_zero hdata hPQ hXpos hret hann
  obtain ⟨center, φ, ψ, hcenter, hdepth⟩ := band_depth_coordinates hret hXpos hplus hann
  let α := X / 2
  let γ := X + 1
  have hXJ : X ∈ Ioo α γ := by
    dsimp [α, γ]
    constructor <;> linarith
  have hJ : IsAnnulusInterval (Ioi 0) α γ :=
    ⟨hXJ.1.le.trans hXJ.2.le, fun _ h => (half_pos hXpos).trans_le h.1⟩
  obtain ⟨B, hB, hpconv, hqconv, hbranches⟩ := fixed_lift_branches hret hJ hXJ hann
  let Φ' n := annulusPhi f (chart n) B B (p n) (q n) a b
  have hdisk : ∀ᶠ n in freeFilter U,
      liftDisk f (chart n) B B (p n) (q n) a b X = D X n := by
    filter_upwards [hbranches] with n hn
    have he : Φ n X = Φ' n X := hn.2.2.2 (Ioo_subset_Icc_self hXJ)
    change annulusInnerDisk (Φ' n) X = annulusInnerDisk (Φ n) X
    simp only [annulusInnerDisk, CAnnulusDef.annulusInnerDisk,
      CAnnulusDef.annulusCrossSection, he]
  have hlData := parabolic_lift_data_of_signed_action hdata T hT P Q β hPQ haction hratio
  have hlAnn : LiftAnnulusData U.1 param μ r (Ioi 0) chart p q a b α γ X 1 B B center φ ψ := by
    refine ⟨hdata.1.1, Eventually.of_forall hdata.2.1.1, hdata.2.1.2, hret, hJ,
      hXJ.1.trans hXJ.2, Ioo_subset_Icc_self hXJ, ?_, subset_rfl, hB, hpconv, hqconv, ?_⟩
    · intro m
      refine ⟨max m 0 + 1, ?_, ?_⟩
      · change 0 < max m 0 + 1
        positivity
      · rw [one_mul]
        linarith [le_max_left m 0]
    · filter_upwards [hbranches, hdisk, (hann.2 α γ hJ hXJ).1, hzero, hcenter]
        with n ⟨hχ, hpd, hqd, he⟩ hd hn hz hc
      have hn' := annulusNestingOn_congr_sections he hn
      refine ⟨hχ, hpd, hqd, hn'.1, (hn'.2.2.2 α ⟨le_rfl, hJ.1⟩ γ ⟨hJ.1, le_rfl⟩ hJ.1).1, ?_⟩
      change 0 ∉ closure (liftDisk f (chart n) B B (p n) (q n) a b X) ∧
        IsAnnulusRiemannCoordinate (liftDisk f (chart n) B B (p n) (q n) a b X)
          (center n) (φ n) (ψ n) ∧
        (f^[returnGCD (p n) (q n)]) (center n) = center n ∧
        (∀ z ∈ liftDisk f (chart n) B B (p n) (q n) a b X,
          (f^[p n]) z = z → z = center n)
      rw [hd]
      exact ⟨hz, hc⟩
  have hsetup := parabolic_lift_setup_of_annulus hlData hlAnn
  refine ⟨basis, p, q, V, W, center, φ, ψ, η, N, hp, hq, hpEq, hqEq, ha, hb, hirr,
    hratio, hret, hann, hη, hηw, hNo, hwN, hNc, hNin, ?_, hdepth, ?_⟩
  · filter_upwards [hN, hzero, hcenter, hentries] with n hNn hzn hcn hen
    exact ⟨hNn, hzn, hcn.1, hcn.2.1, hcn.2.2, hen⟩
  · intro x k s hvisit
    exact qualifying_visits_lift_on_same_disk hlift hsetup hΓ hE hηw hirr (sub_pos.mpr hplus)
      hdisk (hentries.mono fun _ hn x k hx => (hn x k hx).2) hvisit hdepth

end YeChenExp

theorem _root_.«YeChenExp».«fixed_disk_first_entry_lift» : _root_.«Specs».«YeChenExp».«LFixedLift».«fixed_disk_first_entry_lift_type» :=
  @_root_.«YeChenExp».«fixed_disk_first_entry_lift_conditional» (@_root_.«YeChenExp».«return_time_basis») (@_root_.«YeChenExp».«return_chart_overlap») (@_root_.«YeChenExp».«parabolic_lifted_stretch») (@_root_.«YeChenExp».«band_avoidance»)
