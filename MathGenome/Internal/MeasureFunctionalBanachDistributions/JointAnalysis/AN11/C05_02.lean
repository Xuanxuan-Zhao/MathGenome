import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C05_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.RellichLebesgue
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CriticalBumps
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Batteries.Tactic.OpenPrivate
open MeasureTheory TopologicalSpace P102.U4 Filter Set
open P102.Fractional (geometryCoordinates IsBoundedLipschitzOpen)
open P102.Sobolev.Rellich
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace JointAnalysis.AN11
open private Higher.transferHolder from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_08
open private Higher.linesContinuous from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.HigherContinuous
open private Rellich.agree from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.RellichLebesgue
open private partialTest from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CriticalBumps
open Expected (ClosureJet HolderCompact HolderConverges)
namespace DerivativeCompactness
variable {d m k n : ℕ} {𝕜 : Type} [RCLike 𝕜] {β γ M : ℝ}

private lemma extract {S : Set (Space d)} [CompactSpace S]
    (v : ℕ → Space d → 𝕜) (hc : ∀ j, Continuous (v j))
    (hb : 0 < β) (hbg : β < γ) (hm : 0 ≤ M)
    (hs : ∀ j x, ‖v j x‖ ≤ M)
    (hh : ∀ j x y, ‖v j x - v j y‖ ≤ M * ‖x-y‖ ^ γ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : Space d → 𝕜,
      ContinuousOn g S ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ B * ‖x-y‖ ^ β) ∧
      HolderConverges S β (v ∘ σ) g := by
  classical
  let V : ℕ → S →ᵇ 𝕜 := fun j =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => v j x, (hc j).comp continuous_subtype_val⟩
  obtain ⟨σ,f,hσ,ht,_,⟨B,hB,hf⟩,he⟩ := compact_holder_sequence V
    (hb.trans hbg) hb.le hbg hm (fun j x => hs j x)
    (fun j x y => by rw [Subtype.dist_eq, dist_eq_norm]; exact hh j x y)
  let g : Space d → 𝕜 := fun x => if h : x ∈ S then f ⟨x,h⟩ else 0
  have eg (x : S) : g x = f x := by simp [g,x.property]
  refine ⟨σ,hσ,g,continuousOn_iff_continuous_domRestrict.mpr
    (f.continuous.congr fun x => (eg x).symm),⟨B,hB,?_⟩,?_,?_⟩
  · intro x hx y hy
    rw [eg ⟨x,hx⟩,eg ⟨y,hy⟩]
    simpa only [Subtype.dist_eq,dist_eq_norm] using hf ⟨x,hx⟩ ⟨y,hy⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with j hj
    intro x hx
    rw [eg ⟨x,hx⟩,dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := V (σ j)) (g := f)
      (⟨x,hx⟩ : S)).trans_lt hj
  · intro ε hε
    filter_upwards [he ε hε] with j hj
    intro x hx y hy
    rw [eg ⟨x,hx⟩,eg ⟨y,hy⟩]
    have h := hj ⟨x,hx⟩ ⟨y,hy⟩
    rw [Subtype.dist_eq,dist_eq_norm] at h
    exact h

private lemma common {ι : Type} [Fintype ι] (P : ι → (ℕ → ℕ) → Prop)
    (step : ∀ a σ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ P a (σ ∘ τ))
    (keep : ∀ a σ τ, StrictMono τ → P a σ → P a (σ ∘ τ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ a, P a σ := by
  classical
  suffices ∀ s : Finset ι, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ a ∈ s, P a σ by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨σ,hσ,h⟩ := ih
    obtain ⟨τ,hτ,ha⟩ := step a σ
    refine ⟨σ ∘ τ,hσ.comp hτ,fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact ha
    exact keep b σ τ hτ (h b hb)

private lemma limitPartial {Ω : Opens (Space d)} {u v : ℕ → Space d → 𝕜}
    {f g : Space d → 𝕜} (i : Fin d) (z : ACL.Transverse i) (t : ℝ)
    (ht : ACL.line i z t ∈ Ω)
    (hu : TendstoUniformlyOn u f atTop (closure (Ω : Set _)))
    (hv : TendstoUniformlyOn v g atTop (closure (Ω : Set _)))
    (hd : ∀ j s, HasDerivAt (fun r => u j (ACL.line i z r)) (v j (ACL.line i z s)) s) :
    HasDerivAt (fun r => f (ACL.line i z r)) (g (ACL.line i z t)) t := by
  have hc : Continuous (ACL.line i z) :=
    (Higher.linesContinuous i).comp (continuous_const.prodMk continuous_id)
  exact hasDerivAt_of_tendstoUniformlyOn (Ω.isOpen.preimage hc)
    ((hv.mono subset_closure).comp (ACL.line i z))
    (Eventually.of_forall fun j s _ => hd j s)
    (fun s hs => hu.tendsto_at (subset_closure hs)) ht

private lemma lower {f : Space d → 𝕜} (hbg : β < γ) (hm : 0 ≤ M)
    (hs : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x - f y‖ ≤ M * ‖x-y‖ ^ γ) (hb : 0 < β) (x y : Space d) :
    ‖f x - f y‖ ≤ (2*M) * ‖x-y‖ ^ β := by
  rcases le_total ‖x-y‖ 1 with h|h
  · refine (hh x y).trans (mul_le_mul (by linarith)
      (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h hb.le hbg.le)
      (by positivity) (by positivity))
  · have he := Real.one_le_rpow h hb.le
    exact (norm_sub_le _ _).trans (by nlinarith [hs x,hs y])

private lemma oneJet (𝕜 : Type) [RCLike 𝕜] (h : k+d < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Sobolev 𝕜 (⊤ : Opens (Space d)) m 1,
      Expected.BoundedHolderJet w k 1 (C * ‖w‖) := by
  refine ⟨d+1,by positivity,fun w => ?_⟩
  obtain ⟨f,_,hf⟩ := higherOne (by omega : d ≤ m) w
  refine ⟨fun a => multiPartial f a.val,fun a ha => ?_,?_⟩
  · obtain ⟨he,hc,_,hs,hl⟩ := hf a (by omega)
    refine ⟨hc,he,fun x => (hs x).trans (by nlinarith [norm_nonneg w]),fun x y => ?_⟩
    rw [Real.rpow_one]
    exact (hl (by omega) x y).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [norm_nonneg w]) (norm_nonneg _))
  · intro a b i e hb
    have ha : a.val.card ≤ m-d := by
      rw [e,Multiset.card_add,Multiset.card_singleton] at hb
      omega
    exact Higher.classicalPartial w a b i e (hf a ha).2.1 (hf b (by omega)).2.1
      (hf a ha).1 (hf b (by omega)).1

private lemma improved (𝕜 : Type) [RCLike 𝕜] {Ω : Opens (Space (n+1))}
    (hΩ : IsBoundedLipschitzOpen (n := n) Ω) (hk : k < m)
    (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] (hb : 0 < β)
    (hlt : β < min 1 (m - (↑(n+1 : ℕ) : ℝ) / p - k)) :
    ∃ γ C : ℝ, β < γ ∧ 0 ≤ C ∧ ∀ u : Sobolev 𝕜 Ω m p,
      ∃ w, Expected.AgreesOn u w ∧ Expected.BoundedHolderJet w k γ (C * ‖u‖) := by
  have hp : 1 ≤ p := by exact_mod_cast (Fact.out : 1 ≤ (p : ℝ≥0∞))
  rcases hp.eq_or_lt with e|hp
  · subst p
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hlt
    simp only [NNReal.coe_one, div_one] at h2
    have h : k+(n+1) < m := by
      exact_mod_cast (show (k : ℝ) + ↑(n+1 : ℕ) < m by linarith)
    obtain ⟨C,hC,hf⟩ := Higher.transferHolder Ω hΩ (by omega : 1 ≤ m) (oneJet 𝕜 h)
    exact ⟨1,C,h1,hC,hf⟩
  obtain ⟨γ,hg,hg'⟩ := exists_between hlt
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hg'
  obtain ⟨C,hC,hf⟩ := Higher.domainHigherContinuous 𝕜 n Ω hΩ m k hk p hp γ
    (hb.trans hg) h1.le h2.le (fun e => (h1.ne e).elim)
  exact ⟨γ,C,hg,hC,hf⟩

set_option maxHeartbeats 900000 in
private lemma positive (𝕜 : Type) [RCLike 𝕜] {Ω : Opens (Space (n+1))}
    (hΩ : IsBoundedLipschitzOpen (n := n) Ω) (hk : k < m)
    (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] (hb : 0 < β)
    (hlt : β < min 1 (m - (↑(n+1 : ℕ) : ℝ) / p - k)) :
    HolderCompact 𝕜 Ω hk p β := by
  classical
  intro u hu
  obtain ⟨γ,C,hg,hC,H⟩ := improved 𝕜 hΩ hk p hb hlt
  obtain ⟨R,hR,hr⟩ := hu.exists_pos_norm_le
  let M := C * R
  have hm : 0 ≤ M := mul_nonneg hC hR.le
  have hle (j) : C * ‖u j‖ ≤ M := mul_le_mul_of_nonneg_left (hr _ (mem_range_self j)) hC
  let S := closure (Ω : Set (Space (n+1)))
  let : CompactSpace S := isCompact_iff_compactSpace.mp
    (bounded_domain (geometryCoordinates n) Ω hΩ).isCompact_closure
  choose w hw hj using fun j => H (u j)
  unfold Expected.BoundedHolderJet at hj
  choose F hF hD using hj
  let L : SobolevIndex (n+1) k → SobolevIndex (n+1) m :=
    fun a => ⟨a.val,a.property.trans hk.le⟩
  let f := fun j a => F j (L a)
  have hc (j a) : Continuous (f j a) := (hF j (L a) a.property).1
  have hs (j a x) : ‖f j a x‖ ≤ M := ((hF j (L a) a.property).2.2.1 x).trans (hle j)
  have hh (j a x y) : ‖f j a x - f j a y‖ ≤ M * ‖x-y‖ ^ γ :=
    ((hF j (L a) a.property).2.2.2 x y).trans
      (mul_le_mul_of_nonneg_right (hle j) (Real.rpow_nonneg (norm_nonneg _) _))
  let P := fun (a : SobolevIndex (n+1) k) (σ : ℕ → ℕ) =>
    ∃ g : Space (n+1) → 𝕜, ContinuousOn g S ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ B * ‖x-y‖ ^ β) ∧
      HolderConverges S β (fun j => f (σ j) a) g
  have step (a σ) : ∃ τ : ℕ → ℕ, StrictMono τ ∧ P a (σ ∘ τ) :=
    extract (S := S) (fun j => f (σ j) a) (fun j => hc _ _) hb hg hm
      (fun j => hs _ _) (fun j => hh _ _)
  have keep (a σ τ) (hτ : StrictMono τ) (h : P a σ) : P a (σ ∘ τ) := by
    obtain ⟨g,hc',hb',ht,he⟩ := h
    exact ⟨g,hc',hb',ht.seq_tendstoUniformlyOn τ hτ.tendsto_atTop,
      fun ε hε => hτ.tendsto_atTop.eventually (he ε hε)⟩
  obtain ⟨σ,hσ,h⟩ := common P step keep
  unfold P at h
  choose g hgc hgb ht using h
  refine ⟨f,σ,g,fun j => ⟨⟨fun a => ⟨(hc j a).continuousOn,2*M,by positivity,
    fun x _ y _ => lower hg hm (hs j a) (hh j a) hb x y⟩,?_⟩,?_⟩,
    hσ,⟨fun a => ⟨hgc a,hgb a⟩,?_⟩,ht⟩
  · exact fun a b i e z t _ => hD j (L a) (L b) i e b.property z t
  · exact fun a => (hw j (L a)).trans (ae_restrict_of_ae (hF j (L a) a.property).2.1)
  · intro a b i e z t hx
    exact limitPartial i z t hx (ht a).1 (ht b).1
      (fun j => hD (σ j) (L a) (L b) i e b.property z)

end DerivativeCompactness

set_option maxHeartbeats 1200000 in
theorem rellichDerivatives : Expected.RellichDerivatives := by
  refine ⟨rellichLebesgue,?_⟩
  intro 𝕜 _ n Ω hΩ m k hk p _
  refine ⟨fun _ => DerivativeCompactness.positive 𝕜 hΩ hk p,?_⟩
  intro hne
  obtain ⟨_,_,_,f,u,α,_,_,_,_,_,_,_,_,_,hd,⟨C,hC⟩,ha,hq,hβ⟩ :=
    criticalBumps (Nat.succ_pos n) 𝕜 Ω hne m k hk p ENNReal.coe_ne_top
  let a : SobolevIndex (n+1) k := ⟨α,ha.le⟩
  let μ := volume.restrict (Ω : Set (Space (n+1)))
  have hu : Bornology.IsBounded (range u) := by
    apply isBounded_iff_forall_norm_le.mpr
    exact ⟨C,by rintro _ ⟨j,rfl⟩; exact hC j⟩
  constructor
  · intro q _ he
    rintro ⟨J,hJ,hcc⟩
    obtain ⟨⟨c,hc,hn⟩,hz⟩ := hq q Fact.out ENNReal.coe_ne_top (by simpa using he)
    obtain ⟨v,_,σ,hσ,ht⟩ := (hcc _ hu).tendsto_subseq
      (fun j => subset_closure (mem_image_of_mem J (mem_range_self (f := u) j)))
    let D := fun w : Sobolev 𝕜 Ω k q => sobolevDerivative w a
    have hD : Continuous D := (PiLp.continuous_apply _ _ a).comp continuous_subtype_val
    have hlim : Tendsto (fun j => D (J (u (σ j)))) atTop (𝓝 (D v)) :=
      (hD.tendsto v).comp ht
    have hag (j) : (D (J (u j)) : Space (n+1) → 𝕜) =ᵐ[μ] multiPartial (f j) α :=
      (Rellich.agree hk (u j) (J (u j)) (hJ _) a).trans (hd j _)
    have hm : TendstoInMeasure μ (fun j => multiPartial (f (σ j)) α) atTop (D v) :=
      (tendstoInMeasure_of_tendsto_Lp hlim).congr_left (fun j => hag (σ j))
    obtain ⟨τ,hτ,ht'⟩ := hm.exists_seq_tendsto_ae
    have hv : D v = 0 := by
      apply Lp.ext
      refine EventuallyEq.trans ?_ (Lp.coeFn_zero 𝕜 (q : ℝ≥0∞) μ).symm
      filter_upwards [hz,ht'] with x hx hy
      exact tendsto_nhds_unique hy (hx.comp (hσ.comp hτ).tendsto_atTop)
    have hn' (j) : ‖D (J (u (σ j)))‖ = c := by
      rw [Lp.norm_def,eLpNorm_congr_ae (hag _)]
      exact hn _
    have h0 : ‖D v‖ = c := tendsto_nhds_unique hlim.norm
      (tendsto_const_nhds.congr fun j => (hn' j).symm)
    rw [hv,norm_zero] at h0
    exact hc.ne h0
  · intro β he hb h1 H
    obtain ⟨hz,hl⟩ := hβ β (by simpa using he) hb h1
    obtain ⟨F,σ,g,hF,hσ,_,ht⟩ := H u hu
    have hag (j) : EqOn (F j a) (multiPartial (f j) α) (Ω : Set (Space (n+1))) := by
      obtain ⟨ψ,hψ⟩ := partialTest (f j) α
      exact Measure.eqOn_open_of_ae_eq (((hF j).2 a).symm.trans (hd j _)) Ω.isOpen
        (((hF j).1.1 a).1.mono subset_closure) (by rw [← hψ]; exact ψ.continuous.continuousOn)
    have hg (x) (hx : x ∈ Ω) : g a x = 0 := by
      have ht' := (ht a).1.tendsto_at (subset_closure hx)
      exact tendsto_nhds_unique ht'
        (((hz α ha.le).tendsto_at (subset_closure hx)).comp hσ.tendsto_atTop |>.congr
          fun j => (hag (σ j) hx).symm)
    obtain ⟨j,hj⟩ := ((ht a).2 (1/2) (by norm_num)).exists
    obtain ⟨x,hx,y,hy,hne',hlo⟩ := hl (σ j)
    specialize hj x (subset_closure hx) y (subset_closure hy)
    dsimp only at hj
    rw [hag _ hx,hag _ hy,hg x hx,hg y hy,sub_zero,sub_zero] at hj
    have hp := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne') β
    linarith

end JointAnalysis.AN11
