import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M123
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTransverseSides
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MFullness
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Jordan
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
import MathGenome.Internal.PointSetTopology.D10Topology.Ch17.BrouwerConvex

open Filter Function Set Metric D12Complex
open scoped Topology

noncomputable section

namespace YeChenExp.M123

open Specs.YeChenExp.MCompactSetup Specs.YeChenExp.Limits
open Specs.YeChenExp.Jordan (JordanBoundarySides)
open Specs.YeChenExp.JordanSides (RegularJordanLoop IsJordanSides)
open Specs.YeChenExp.Geometry (normalizedRiemannPair)
open Specs.YeChenExp.M123

open private image_jordanSides_of_inversePair closure_eq_inside_union_trace
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MFullness

private theorem riemannPair {D : Set ℂ} {x : ℂ}
    (hD : IsOpen D) (hs : IsSimplyConnected D) (hp : D ≠ univ) (hx : x ∈ D) :
    ∃ ψ φ : ℂ → ℂ, BiholomorphicPair unitDisk D ψ φ ∧ ψ 0 = x := by
  have hc := isRiemannComponent_of_domain hD hs hp hx
  obtain ⟨_, hpair, hzero, _⟩ := normalized_riemann_pair hc
  rw [hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx] at hpair
  exact ⟨_, _, hpair, hzero⟩

private theorem diskCoordinate {D L : Set ℂ} {H ψ φ : ℂ → ℂ}
    (hp : BiholomorphicPair unitDisk D ψ φ)
    (hH : HolomorphicOn D H) (hmap : MapsTo H D L) (hLD : L ⊆ D) :
    DifferentiableOn ℂ (φ ∘ H ∘ ψ) unitDisk ∧
    MapsTo (φ ∘ H ∘ ψ) unitDisk (φ '' L) := by
  constructor
  · intro z hz
    have hz' := hp.2.2.1 hz
    exact ((hp.2.1.2 _ (hLD (hmap hz'))).comp z
      ((hH.2 _ hz').comp z (hp.1.2 _ hz))).differentiableWithinAt
  · intro z hz
    exact mem_image_of_mem φ (hmap (hp.2.2.1 hz))

private theorem disk_image_bound {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ unitDisk) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ S ⊆ closedBall 0 r := by
  by_cases hn : S.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hS.exists_isMaxOn hn continuous_norm.continuousOn
    refine ⟨‖z‖, norm_nonneg _, ?_, fun w hw => mem_closedBall_zero_iff.mpr (hmax hw)⟩
    exact mem_ball_zero_iff.mp (hsub hz)
  · exact ⟨0, le_rfl, zero_lt_one, fun z hz => (hn ⟨z, hz⟩).elim⟩

/-- Brouwer gives a fixed point in an invariant closed subdisk. In a chart centered
at that point the compact image gives a uniform Schwarz bound on the radii. -/
private theorem compact_self_map_converges {D L : Set ℂ} {H : ℂ → ℂ} {x : ℂ}
    (hH : HolomorphicOn D H) (hs : IsSimplyConnected D) (hproper : D ≠ univ)
    (hx : x ∈ D) (hL : IsCompact L) (hLD : L ⊆ D) (hmap : MapsTo H D L) :
    ∃ y ∈ D, H y = y ∧ Tendsto (fun n : ℕ => (H^[n]) x) atTop (𝓝 y) := by
  obtain ⟨ψ, φ, hp, _⟩ := riemannPair hH.1 hs hproper hx
  have hcompact (φ : ℂ → ℂ) (hφ : HolomorphicOn D φ) : IsCompact (φ '' L) :=
    hL.image_of_continuousOn fun z hz => (hφ.2 _ (hLD hz)).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hr1, hrb⟩ :=
    disk_image_bound (hcompact φ hp.2.1) (image_subset_iff.mpr (hp.2.2.2.1.mono_left hLD))
  obtain ⟨hd, hm⟩ := diskCoordinate hp hH hmap hLD
  let S := closedBall (0 : ℂ) r
  let F := φ ∘ H ∘ ψ
  have hS : S ⊆ unitDisk := closedBall_subset_ball hr1
  have hFS : MapsTo F S S := (hm.mono_right hrb).mono_left hS
  let G : S → S := fun z => ⟨F z, hFS z.property⟩
  have hG : Continuous G :=
    (continuousOn_iff_continuous_domRestrict.mp (hd.continuousOn.mono hS)).subtype_mk _
  obtain ⟨w, hw⟩ := D10Topology.Ch17.brouwer_finiteDimensional ℂ S
    ⟨0, mem_closedBall_self hr⟩ (isCompact_closedBall _ _) (convex_closedBall _ _) G hG
  have hwD := hp.2.2.1 (hS w.property)
  have hyfix : H (ψ w) = ψ w := by
    have he := congrArg Subtype.val hw
    change φ (H (ψ w)) = (w : ℂ) at he
    rw [← hp.2.2.2.2.2 (hLD (hmap hwD)), he]
  obtain ⟨u, v, huv, hu0⟩ := riemannPair hH.1 hs hproper hwD
  obtain ⟨R, hR, hR1, hRb⟩ :=
    disk_image_bound (hcompact v huv.2.1)
      (image_subset_iff.mpr (huv.2.2.2.1.mono_left hLD))
  obtain ⟨hFd, hFm⟩ := diskCoordinate huv hH hmap hLD
  let Q := v ∘ H ∘ u
  have h0 : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hQ0 : Q 0 = 0 := by
    change v (H (u 0)) = 0
    rw [hu0, hyfix, ← hu0]
    exact huv.2.2.2.2.1 h0
  have hQnorm (z : ℂ) (hz : z ∈ unitDisk) : ‖Q z‖ ≤ R * ‖z‖ := by
    have hmaps : MapsTo Q unitDisk (closedBall (Q 0) R) := by
      rw [hQ0]
      exact hFm.mono_right hRb
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (c := (0 : ℂ)) (R₁ := 1)
      hFd hmaps hz
    change dist (Q z) (Q 0) ≤ R / 1 * dist z 0 at h
    simpa only [hQ0, dist_zero_right, div_one] using h
  have horbit : ∀ n : ℕ, (H^[n]) x ∈ D := fun n => (hmap.mono_right hLD).iterate n hx
  have hbound (n : ℕ) : ‖v ((H^[n]) x)‖ ≤ R ^ n * ‖v x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hQnorm _ (huv.2.2.2.1 (horbit n))
      change ‖v (H (u (v ((H^[n]) x))))‖ ≤ _ at h
      rw [huv.2.2.2.2.2 (horbit n)] at h
      rw [iterate_succ_apply', pow_succ]
      exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left ih hR])
  have hlim : Tendsto (fun n => v ((H^[n]) x)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hR hR1).mul_const ‖v x‖)
      (fun _ => norm_nonneg _) hbound
  refine ⟨ψ w, hwD, hyfix, ?_⟩
  have hc := (huv.1.2 _ h0).continuousAt.tendsto.comp hlim
  have he (n : ℕ) : u (v ((H^[n]) x)) = (H^[n]) x := huv.2.2.2.2.2 (horbit n)
  change Tendsto (fun n => u (v ((H^[n]) x))) atTop (𝓝 (u 0)) at hc
  simpa only [hu0, he] using hc

private theorem nested_closure {C D E C' D' E' : Set ℂ}
    (hs : JordanBoundarySides C D E) (ht : JordanBoundarySides C' D' E')
    (hin : C' ⊆ D) : closure D' ⊆ D := by
  have hcompl : Dᶜ = closure E := by
    have hclE : closure E = E ∪ C := by
      rw [← hs.frontier_outside, frontier, hs.open_outside.interior_eq]
      exact (union_sdiff_cancel subset_closure).symm
    rw [hclE]
    ext z
    constructor
    · intro hz
      by_cases hzC : z ∈ C
      · exact Or.inr hzC
      · have hm : z ∈ D ∪ E := hs.union_eq.symm ▸ hzC
        exact Or.inl (hm.resolve_left hz)
    · rintro (hz | hz) hd
      · exact disjoint_left.mp hs.disjoint hd hz
      · have hm : z ∈ D ∪ E := Or.inl hd
        exact (hs.union_eq ▸ hm) hz
  have hav : closure E ⊆ D' ∪ E' := by
    rw [ht.union_eq, ← hcompl]
    exact compl_subset_compl.mpr hin
  rcases hs.connected_outside.closure.isPreconnected.subset_or_subset
      ht.open_inside ht.open_outside ht.disjoint hav with h | h
  · exact (hs.unbounded_outside (ht.bounded_inside.subset (subset_closure.trans h))).elim
  · intro z hz
    by_contra hzD
    have hzE := h (hcompl ▸ (show z ∈ Dᶜ from hzD))
    rw [closure_eq_inside_union_trace ht] at hz
    rcases hz with hz | hz
    · exact disjoint_left.mp ht.disjoint hz hzE
    · have he : z ∈ D' ∪ E' := Or.inr hzE
      exact (ht.union_eq ▸ he) hz

/-- Fullness makes each successive iterate holomorphic and injective on the closed
interior, allowing its boundary to be used for the next application of fullness. -/
private theorem iterate_inside {U V W C D E : Set ℂ} {h g : ℂ → ℂ} {P : ℕ}
    (hp : BiholomorphicPair U V h g) (hWU : W ⊆ U)
    (γ : RegularJordanLoop) (hC : C = γ.trace) (hs : JordanBoundarySides C D E)
    (hfill : ∀ A B T : Set ℂ, JordanBoundarySides A B T →
      (∃ k ≤ P, A = (h^[k]) '' C) → closure B ⊆ W) :
    ∀ k ≤ P, ∃ B T : Set ℂ, JordanBoundarySides ((h^[k]) '' C) B T ∧
      (h^[k]) '' closure D = closure B ∧ InjOn (h^[k]) (closure D) ∧
      ∀ z ∈ closure D, DifferentiableAt ℂ (h^[k]) z := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨D, E, by simpa using hs, by simp, by simp, fun _ _ => differentiableAt_id⟩
  | succ k ih =>
    intro hk
    obtain ⟨B, T, hkSides, hcl, hinj, hdiff⟩ := ih (Nat.le_of_succ_le hk)
    have hdom := (hfill _ _ _ hkSides ⟨k, Nat.le_of_succ_le hk, rfl⟩).trans hWU
    have hBk : MapsTo (h^[k]) (closure D) (closure B) := by
      rw [← hcl]
      exact fun z hz => mem_image_of_mem _ hz
    have hdiff' (z : ℂ) (hz : z ∈ closure D) : DifferentiableAt ℂ (h^[k + 1]) z := by
      rw [iterate_succ']
      exact (hp.1.2 _ (hdom (hBk hz))).comp z (hdiff z hz)
    have hinj' : InjOn (h^[k + 1]) (closure D) := by
      rw [iterate_succ']
      exact (hp.2.2.2.2.1.injOn.mono hdom).comp hinj hBk
    have hγD : γ.trace ⊆ closure D := by
      rw [← hC, ← hs.frontier_inside]
      exact frontier_subset_closure
    let j : C(Specs.YeChenExp.JordanSides.ParameterCircle, ℂ) :=
      ⟨(h^[k + 1]) ∘ γ.curve,
       (show ContinuousOn (h^[k + 1]) (closure D) from
         fun z hz => (hdiff' z hz).continuousAt.continuousWithinAt).comp_continuous
          γ.curve.continuous (fun t => hγD (mem_range_self t))⟩
    have hj : Injective j := fun x y he =>
      γ.injective (hinj' (hγD (mem_range_self x)) (hγD (mem_range_self y)) he)
    obtain ⟨B', T', hs'⟩ := jordanBoundarySides_exists j hj
    have hrange : range j = (h^[k + 1]) '' C := by
      change range ((h^[k + 1]) ∘ γ.curve) = _
      rw [range_comp, hC]
      rfl
    rw [hrange] at hs'
    obtain ⟨_, hb⟩ := image_jordanSides_of_inversePair hkSides hs' hp hdom
      (by rw [iterate_succ', image_comp])
    exact ⟨B', T', hs', by rw [iterate_succ', image_comp, hcl, hb.image_eq],
      hinj', hdiff'⟩

private theorem inward_return_fixed {U V W : Set ℂ} {h g : ℂ → ℂ}
    {K : Set ℂ} {P : ℕ} (hp : BiholomorphicPair U V h g) (hWU : W ⊆ U)
    (hK : IsClosed K) (hKh : MapsTo h K K)
    (γ : RegularJordanLoop) (D E : Set ℂ) (hs : IsJordanSides γ D E)
    (hsc : SimplyConnectedSpace D) (hne : (D ∩ K).Nonempty)
    (hin : (h^[P]) '' γ.trace ⊆ D)
    (hfill : ∀ A B T : Set ℂ, JordanBoundarySides A B T →
      (∃ k ≤ P, A = (h^[k]) '' γ.trace) → closure B ⊆ W) :
    ∃ y ∈ K, (h^[P]) y = y := by
  have hs' : JordanBoundarySides γ.trace D E :=
    ⟨hs.open_inside, hs.open_outside, hs.connected_inside, hs.connected_outside,
      hs.bounded_inside, hs.unbounded_outside, hs.disjoint, hs.union_eq,
      hs.frontier_inside, hs.frontier_outside⟩
  obtain ⟨B, T, hBT, hcl, _, hdiff⟩ :=
    iterate_inside hp hWU γ rfl hs' hfill P le_rfl
  have hnest := nested_closure hs' hBT hin
  have hmap : MapsTo (h^[P]) D (closure B) := by
    intro z hz
    rw [← hcl]
    exact mem_image_of_mem _ (subset_closure hz)
  have hproper : D ≠ univ := by
    intro he
    obtain ⟨z, hz⟩ := hs.connected_outside.nonempty
    exact disjoint_left.mp hs.disjoint (by rw [he]; trivial) hz
  obtain ⟨x, hxD, hxK⟩ := hne
  obtain ⟨y, _, hy, hlim⟩ := compact_self_map_converges
    ⟨hs.open_inside, fun z hz => hdiff z (subset_closure hz)⟩
    (show IsSimplyConnected D from hsc) hproper hxD
    (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hBT.bounded_inside.closure⟩) hnest hmap
  exact ⟨y, hK.mem_of_tendsto hlim (Eventually.of_forall fun n => ((hKh.iterate P).iterate n) hxK), hy⟩

private theorem inverse_iterate_on_K {c : ℂ} {μ : ℂ → ℂ}
    (d : CompactData c μ) (hback : MapsTo d.g d.K d.K) (p : ℕ) {z : ℂ} (hz : z ∈ d.K) :
    ((Specs.YeChenExp.Exp.f c)^[p]) ((d.g^[p]) z) = z := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [iterate_succ_apply (f := Specs.YeChenExp.Exp.f c), iterate_succ_apply' (f := d.g),
      d.inversePair.2.2.2.2.2
        (MCompactSetup.CompactData.subset_stepDomain d (hback.iterate p hz)).2]
    exact ih

private theorem positive_returns_dependent {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (p q : ℕ → ℤ) (a b : ℂ)
    (hpos : ∀ᶠ n in freeFilter ultra, 0 < p n ∧ 0 < q n)
    (hp : HasAffineLimit d s p 1 a) (hq : HasAffineLimit d s q 1 b)
    (hind : LinearIndependent ℝ ![a, b]) : False := by
  let f := Specs.YeChenExp.Exp.f c
  have hK : d.K.Nonempty := ⟨d.x, d.x_mem_K⟩
  have hstep : IsOpen (stepDomain d) := d.inversePair.1.1.inter d.inversePair.2.1.1
  obtain ⟨ε, hε, hthick⟩ := d.isCompact_K.exists_thickening_subset_open
    hstep (MCompactSetup.CompactData.subset_stepDomain d)
  obtain ⟨δ, hδ, hfill⟩ :=
    MFullness.jordanFillNear d.K d.isCompact_K hK d.connected_compl_K ε hε
  let : (freeFilter ultra).NeBot := ultra.1.neBot
  have he := MTransverseSides.transverse_sides d s p q a b hpos hp hq hind δ hδ
  obtain ⟨n, ⟨hpn, hqn⟩, hn⟩ := (hpos.and he).exists
  let J := max (p n) (q n)
  let P := J.toNat
  have hJ : 0 < J := hpn.trans_le (le_max_left _ _)
  have hJP : (P : ℤ) = J := Int.toNat_of_nonneg hJ.le
  have hP : 0 < P := by omega
  obtain ⟨γ, D, E, hs, hsc, hne, _, _, _, _, hin, hnear⟩ := hn
  change ((signedIterate f d.g J) '' γ.trace ⊆ D ∧ _) ∨
    ((signedIterate f d.g (-J)) '' γ.trace ⊆ D ∧ _) at hin
  have hnear' (h : ℂ → ℂ) (hh : h = d.g ∨ h = f) (k : ℕ) (hk : k ≤ P)
      (z : ℂ) (hz : z ∈ γ.trace) : infDist ((h^[k]) z) d.K < δ := by
    have hkJ : (k : ℤ) ≤ J := by rw [← hJP]; exact_mod_cast hk
    rcases hh with rfl | rfl
    · have hmem : (k : ℤ) ∈ intermediateTimes J := by
        simp [intermediateTimes, min_eq_left hJ.le, max_eq_right hJ.le, hkJ]
      simpa [signedIterate] using (hnear z hz (k : ℤ) (Or.inl hmem)).2
    · have hmem : -(k : ℤ) ∈ intermediateTimes (-J) := by
        simp [intermediateTimes, min_eq_right (neg_nonpos.mpr hJ.le),
          max_eq_left (neg_nonpos.mpr hJ.le), hkJ]
      have hh := (hnear z hz (-(k : ℤ)) (Or.inr hmem)).2
      cases k with
      | zero => simpa [signedIterate] using hh
      | succ k =>
        rw [signedIterate, ite_eq_right (show ¬ 0 ≤ -(↑(k + 1) : ℤ) by omega)] at hh
        simpa only [neg_neg, Int.toNat_natCast] using hh
  have hfill' (h : ℂ → ℂ) (hh : h = d.g ∨ h = f)
      (A B T : Set ℂ) (hsides : JordanBoundarySides A B T)
      (hA : ∃ k ≤ P, A = (h^[k]) '' γ.trace) : closure B ⊆ stepDomain d := by
    obtain ⟨k, hk, rfl⟩ := hA
    apply fun z hz => hthick ((mem_thickening_iff_infDist_lt hK).mpr (hfill _ _ _ hsides ?_ z hz))
    rintro _ ⟨w, hw, rfl⟩
    exact hnear' h hh k hk w hw
  have hgf : BiholomorphicPair (f '' d.U) d.U d.g f :=
    ⟨d.inversePair.2.1, d.inversePair.1, d.inversePair.2.2.2.1,
      d.inversePair.2.2.1, d.inversePair.2.2.2.2.2, d.inversePair.2.2.2.2.1⟩
  have hback : MapsTo d.g d.K d.K :=
    image_subset_iff.mp (MCompactSetup.CompactData.inverse_image_K d).le
  have hfwd : MapsTo f d.K d.K := image_subset_iff.mp d.image_K.le
  have hposEq : signedIterate f d.g J = d.g^[P] := by simp [signedIterate, hJ.le, P]
  have hnegEq : signedIterate f d.g (-J) = f^[P] := by
    rw [signedIterate, ite_eq_right (show ¬ 0 ≤ -J by omega), neg_neg]
  rw [hposEq, hnegEq] at hin
  obtain ⟨y, hyK, hy⟩ : ∃ y ∈ d.K, ((f^[P]) y) = y := by
    rcases hin with ⟨hi, _⟩ | ⟨hi, _⟩
    · obtain ⟨y, hyK, hy⟩ := inward_return_fixed hgf inter_subset_right
        d.isCompact_K.isClosed hback γ D E hs hsc hne hi (hfill' d.g (Or.inl rfl))
      have hperiod := inverse_iterate_on_K d hback P hyK
      rw [hy] at hperiod
      exact ⟨y, hyK, hperiod⟩
    · exact inward_return_fixed d.inversePair inter_subset_left
        d.isCompact_K.isClosed hfwd γ D E hs hsc hne hi (hfill' f (Or.inr rfl))
  exact d.no_periodic P y hyK ⟨hP, hy⟩

theorem translation_vectors_collinear : translation_vectors_collinear_type := by
  intro c μ ultra d s j k a b hj hk hind
  have ha : a ≠ 0 := by
    simpa using hind.ne_zero (0 : Fin 2)
  have hb : b ≠ 0 := by
    simpa using hind.ne_zero (1 : Fin 2)
  obtain ⟨p, a', hp, hpa, hsigna⟩ := MTransverseCurve.positive_translation d s j a hj ha
  obtain ⟨q, b', hq, hqb, hsignb⟩ := MTransverseCurve.positive_translation d s k b hk hb
  apply positive_returns_dependent d s p q a' b' (hp.and hq) hpa hqb
  rcases hsigna with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hsignb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simpa

end YeChenExp.M123
