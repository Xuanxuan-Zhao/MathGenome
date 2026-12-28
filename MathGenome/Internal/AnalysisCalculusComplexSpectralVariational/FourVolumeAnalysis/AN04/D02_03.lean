import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D02_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.EvenDescent
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Weierstrass
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.TorusCover
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch23.MeromorphicLittlePicard

open Filter Set D12Complex D12Complex.Surfaces D12Complex.TorusSurface
open D12Complex.LocalQuotientsArithmetic
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.FourVolumeAnalysis.AN04.D02_03
open scoped Topology
namespace FourVolumeAnalysis.AN04.D02_03

private lemma punctured {u : ℂ → ℂ} (hc : Continuous u) (hi : Function.Injective u)
    (z : ℂ) : Tendsto u (𝓝[≠] z) (𝓝[≠] u z) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (hc.tendsto z).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact fun h => hw (hi h)

private lemma fill_symmetry {g : ℂ → ℂ} (hg : Meromorphic g)
    (u : ℂ → ℂ) (hc : Continuous u) (hi : Function.Injective u)
    (he : ∀ z, g (u z) = g z) (z : ℂ) : fill g (u z) = fill g z := by
  have cont (x : ℂ) : ContinuousAt (fill g) x :=
    ((scalarMeromorphic_planeSphereHolomorphic
      (scalarMeromorphicOn_fill univ isOpen_univ g (fun w _ => hg w))).2 x trivial).1
  have ht := punctured hc hi z
  apply tendsto_nhds_unique_of_eventuallyEq ((cont _).tendsto.comp (ht.mono_right nhdsWithin_le_nhds))
    ((cont z).tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [ht.eventually (hg (u z)).eventually_analyticAt,
    (hg z).eventually_analyticAt] with w hw hw'
  rw [Function.comp_apply, fill_of_analyticAt hw, fill_of_analyticAt hw', he]

private lemma pullback {W : ℂ → RiemannSphere} (hw : ScalarMeromorphicOn univ W)
    (hs : Function.Surjective W) {A : RiemannSphere → RiemannSphere} (ha : RationalMap A) :
    ScalarMeromorphicOn univ (A ∘ W) := by
  apply ((plane_scalar_sphere_bridge univ _ ⟨univ_nonempty, isOpen_univ,
    isPreconnected_univ⟩).mp ⟨isOpen_univ, fun z hz =>
      MeromorphicLittlePicard.planeSphereHolomorphicAt_comp
        ((scalarMeromorphic_planeSphereHolomorphic hw).2 z hz)
        ((scalarMeromorphic_sphereHolomorphic ha.1).2 _ trivial)⟩).resolve_right
  intro h
  apply scalarMeromorphicOn_not_identicallyInfty _ _ ha.1.2.1 0 (mem_univ _)
  intro x _
  obtain ⟨z, hz⟩ := hs (sphereFinite x)
  exact (congrArg A hz.symm).trans (h (mem_univ z))

theorem field_generated : field_type := by
  intro a b hab d hd S hS f hf
  obtain ⟨F, fin, inf, sur, desc⟩ := EvenDescent.descent a b hab d hd S hS
  obtain ⟨corr, lift⟩ := TorusCover.correspondence a b d hd S hS
  obtain ⟨_, _, mw, md, an, poles, parity, period, _⟩ :=
    Weierstrass.elliptic_series a b hab
  let W := weierstrassP a b
  let p := projection a b
  have ep : F ∘ p = fill W := by
    funext z
    change F (projection a b z) = fill W z
    by_cases hz : z ∈ lattice a b
    · rw [(inf _).mpr ((Ch22.HalfPeriodValues.projection_zero_iff z).mpr hz)]
      apply Eq.symm
      apply (fill_eq_infty_iff _ _).mpr
      rw [(poles z hz).2.1]
      exact WithTop.coe_lt_coe.mpr (by norm_num : (-2 : ℤ) < 0)
    rw [fin z hz, fill_of_analyticAt (an z hz).1]
  have sp : Function.Surjective p := (quotient_topology a b).1.surjective
  have sw : Function.Surjective (fill W) := ep ▸ sur.comp sp
  have hw := scalarMeromorphicOn_fill univ isOpen_univ W (fun z _ => mw z)
  have ew := fill_symmetry mw (fun z => -z) continuous_neg neg_injective (fun z => (parity z).1)
  have nz (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, deriv W w ≠ 0 := by
    by_cases hz : z ∈ lattice a b
    · apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (md z)).mp
      rw [(poles z hz).2.2]
      simp
    by_cases he : deriv W z = 0
    · obtain ⟨_, _, _, _, _, _, simple, _⟩ := Branching.branching a b hab
      apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (md z)).mp
      rw [simple z hz he]
      simp
    exact ((an z hz).2.continuousAt.eventually_ne he).filter_mono nhdsWithin_le_nhds
  have factor (g : ℂ → ℂ) (mg : Meromorphic g) (pg : Periodic a b g)
      (eg : ∀ z, g (-z) = g z) :
      ∃ G, RationalMap G ∧ G ∘ fill W = fill g := by
    have per : Periodic a b (fill g) := fun z l hl =>
      fill_symmetry mg (· + l) (by fun_prop) (add_left_injective l) (fun x => pg x l hl) z
    obtain ⟨H, ⟨mh, eh⟩, _⟩ := lift _ per
      (scalarMeromorphicOn_fill univ isOpen_univ g (fun z _ => mg z))
    have even : ∀ q, H (-q) = H q := by
      intro q
      obtain ⟨z, rfl⟩ := sp q
      rw [← map_neg]
      exact (congrFun eh (-z)).trans ((fill_symmetry mg _ continuous_neg neg_injective eg z).trans
        (congrFun eh z).symm)
    obtain ⟨G, eq, hG⟩ := desc H mh even
    refine ⟨G, hG, ?_⟩
    rw [← ep]
    rw [eq] at eh
    exact eh
  obtain ⟨pf, mf⟩ := (corr f).mp hf
  let v := scalarFinitePart (f ∘ p)
  let E := fun z => (v z + v (-z)) / 2
  let O := fun z => (v z - v (-z)) / 2 / deriv W z
  have mv (z : ℂ) : MeromorphicAt v z := scalar_meromorphicAt _ _ mf z trivial
  have mn (z : ℂ) : MeromorphicAt (fun w => v (-w)) z :=
    (mv (-z)).comp_analyticAt (g := fun w => -w) (by fun_prop)
  have two (z : ℂ) : MeromorphicAt (fun _ => (2 : ℂ)) z := analyticAt_const.meromorphicAt
  have me : Meromorphic E := fun z => ((mv z).fun_add (mn z)).fun_div (two z)
  have mo : Meromorphic O := fun z =>
    (((mv z).fun_sub (mn z)).fun_div (two z)).fun_div (md z)
  have pv : Periodic a b v := fun z l hl => congrArg finiteCoordinate (pf z l hl)
  have pn (z l : ℂ) (hl : l ∈ lattice a b) : v (-(z+l)) = v (-z) := by
    rw [neg_add]
    exact pv _ _ (neg_mem hl)
  obtain ⟨A, ha, ea⟩ := factor E me (by
    intro z l hl
    simp only [E, pv z l hl, pn z l hl]) (by
    intro z
    simp only [E, neg_neg, add_comm (v (-z))])
  obtain ⟨B, hb, eb⟩ := factor O mo (by
    intro z l hl
    simp only [O, W, pv z l hl, pn z l hl, (period z l hl).2]) (by
    intro z
    simp only [O, W, neg_neg, (parity z).2]
    rw [← neg_sub (v z), neg_div, neg_div_neg_eq])
  refine ⟨A, B, ha, hb, ?_, ?_, ?_⟩
  · intro z
    have hA := finitePart_fill_germ (me z)
    have hB := finitePart_fill_germ (mo z)
    rw [← ea] at hA
    rw [← eb] at hB
    filter_upwards [hA, hB, nz z] with w h k hn
    change v w = scalarFinitePart (A ∘ fill W) w + deriv W w * scalarFinitePart (B ∘ fill W) w
    rw [h, k]
    dsimp only [E, O]
    field_simp
    ring
  · intro C D hc hd' rep
    have parts (z : ℂ) : ∀ᶠ w in 𝓝[≠] z,
        scalarFinitePart (C ∘ fill W) w = E w ∧ scalarFinitePart (D ∘ fill W) w = O w := by
      have ht := punctured (u := fun w => -w) continuous_neg neg_injective z
      filter_upwards [rep z, ht.eventually (rep (-z)), nz z] with w h k hn
      change v w = finiteCoordinate (C (fill W w)) + deriv W w * finiteCoordinate (D (fill W w)) at h
      change v (-w) = finiteCoordinate (C (fill W (-w))) +
        deriv W (-w) * finiteCoordinate (D (fill W (-w))) at k
      rw [ew w, (parity w).2] at k
      dsimp only [E, O, scalarFinitePart, Function.comp_apply]
      rw [h, k]
      constructor
      · ring
      · field_simp
        ring
    constructor
    · apply sw.injective_comp_right
      dsimp only
      rw [ea]
      funext z
      exact (scalar_eq_fill _ _ (pullback hw sw hc) (mem_univ z)).trans
        (fill_congr _ _ z ((parts z).mono fun _ h => h.1))
    · apply sw.injective_comp_right
      dsimp only
      rw [eb]
      funext z
      exact (scalar_eq_fill _ _ (pullback hw sw hd') (mem_univ z)).trans
        (fill_congr _ _ z ((parts z).mono fun _ h => h.2))
  · intro hz
    have hv (z : ℂ) : v z = 0 := by
      simp [v, scalarFinitePart, hz, finiteCoordinate_sphereFinite]
    have zero : fill (fun _ => (0 : ℂ)) = (fun _ => sphereFinite 0) :=
      funext fun _ => fill_of_analyticAt analyticAt_const
    have he : E = (fun _ => 0) := by funext z; simp [E, hv]
    have ho : O = (fun _ => 0) := by funext z; simp [O, hv]
    rw [he, zero] at ea
    rw [ho, zero] at eb
    exact ⟨sw.injective_comp_right ea, sw.injective_comp_right eb⟩

end FourVolumeAnalysis.AN04.D02_03
