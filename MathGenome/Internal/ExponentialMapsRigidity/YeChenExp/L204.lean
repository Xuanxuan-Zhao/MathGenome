import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L204
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInnerKernel
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LDistanceMaximum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus

noncomputable section

open Set Filter Function D12Complex Topology
open scoped ENNReal
open Specs.YeChenExp.L204
open Specs.YeChenExp.CAnnulus (AnnulusChartOn)
open Specs.YeChenExp.CAnnulusDef Specs.YeChenExp.CReturnDef
open Specs.YeChenExp.CNesting (AnnulusNestingOn)
open Specs.YeChenExp.LInnerKernel
open Specs.YeChenExp.JordanSides (IsJordanSides RegularJordanLoop)

namespace YeChenExp

open private inward_open inward_convex strip_holomorphic_image rectangle_bounds
  inside_simplyConnected hyperbolic_distance_in_disk_coordinates from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInnerKernel
open private section_sides period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private disk_cover_at disk_norm_lt_one from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private theorem hyperbolic_of_open_simplyConnected {D : Set ℂ}
    (ho : IsOpen D) (hs : IsSimplyConnected D) (hp : D ≠ univ) :
    ∀ z ∈ D, IsHyperbolicComponent D z := by
  intro z hz
  have hcomp := hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hz
  have h := normalized_riemann_pair (isRiemannComponent_of_domain ho hs hp hz)
  have hpair : BiholomorphicPair unitDisk D
      (normalizedRiemannPair D z).1 (normalizedRiemannPair D z).2 :=
    (congrArg (fun G => BiholomorphicPair unitDisk G
      (normalizedRiemannPair D z).1 (normalizedRiemannPair D z).2) hcomp).mp h.2.1
  have hcov := disk_cover_at (plane_cover_of_pair hpair) (hpair.2.2.2.1 hz)
  rw [hpair.2.2.2.2.2 hz] at hcov
  exact ⟨ho, _, hcomp ▸ hcov⟩

private theorem hyperbolic_distance_of_pair {D E : Set ℂ} {f g : ℂ → ℂ}
    (hpair : BiholomorphicPair D E f g)
    (hD : ∀ z ∈ D, IsHyperbolicComponent D z)
    (hE : ∀ z ∈ E, IsHyperbolicComponent E z) {u v : ℂ} (hu : u ∈ D) (hv : v ∈ D) :
    hyperbolicDistance E (f u) (f v) = hyperbolicDistance D u v := by
  refine le_antisymm (hyperbolicDistance_contract hpair.1 hpair.2.2.1 hD hE) ?_
  simpa only [hpair.2.2.2.2.1 hu, hpair.2.2.2.2.1 hv] using
    (hyperbolicDistance_contract hpair.2.1 hpair.2.2.2.1 hE hD (x := f u) (y := f v))

private theorem jordan_inside_ne_univ {c : RegularJordanLoop} {D E : Set ℂ}
    (h : IsJordanSides c D E) : D ≠ univ := by
  intro he
  obtain ⟨z, hz⟩ := h.connected_outside.nonempty
  exact disjoint_left.mp h.disjoint (he ▸ mem_univ z) hz

private theorem mapsTo_closed_inside_of_frontier {c c' : RegularJordanLoop}
    {D E D' E' : Set ℂ} (hs : IsJordanSides c D E) (hs' : IsJordanSides c' D' E')
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hbd : MapsTo g (frontier D) D') :
    MapsTo g (closure D) D' := by
  have hcl : closure D = D ∪ frontier D := by rw [frontier, hs.open_inside.interior_eq]; exact
    (union_sdiff_cancel (subset_closure : D ⊆ closure D)).symm
  have hcpt := hs.bounded_inside.isCompact_closure.image hg.continuous
  have hfront : (frontier D).Nonempty := by
    rw [hs.frontier_inside]
    exact range_nonempty _
  rcases (hg.differentiableOn.analyticOnNhd hs.open_inside).is_constant_or_isOpen hs.connected_inside.isPreconnected with hc | ho
  · obtain ⟨w, hw⟩ := hc
    have he : closure D ⊆ {z | g z = w} :=
      closure_minimal (fun z hz => hw z hz) (isClosed_eq hg.continuous continuous_const)
    obtain ⟨z, hz⟩ := hfront
    exact fun u hu => (he hu).trans (he (frontier_subset_closure hz)).symm ▸ hbd hz
  have hopen : IsOpen (g '' D) := ho D subset_rfl hs.open_inside
  -- On the exterior, the images of the open and closed source disks agree.
  have hcov : E' ⊆ (g '' D) ∪ (g '' closure D)ᶜ := by
    intro z hz
    by_cases hm : z ∈ g '' closure D
    · obtain ⟨w, hw, rfl⟩ := hm
      rw [hcl] at hw
      rcases hw with hw | hw
      · exact Or.inl (mem_image_of_mem g hw)
      · exact (disjoint_left.mp hs'.disjoint (hbd hw) hz).elim
    · exact Or.inr hm
  have hdisj : Disjoint (g '' D) (g '' closure D)ᶜ :=
    disjoint_left.mpr fun _ hz hn => hn (image_mono subset_closure hz)
  have hext : E' ⊆ (g '' closure D)ᶜ :=
    (hs'.connected_outside.isPreconnected.subset_or_subset hopen hcpt.isClosed.isOpen_compl
      hdisj hcov).resolve_left (fun h => hs'.unbounded_outside (hcpt.isBounded.subset
        (h.trans (image_mono subset_closure))))
  intro z hz
  rw [hcl] at hz
  rcases hz with hz | hz
  · by_contra hbad
    by_cases ht : g z ∈ c'.trace
    · have hclos : g z ∈ closure E' :=
        frontier_subset_closure (hs'.frontier_outside.symm ▸ ht)
      obtain ⟨w, hw, hwE⟩ := mem_closure_iff.mp hclos _ hopen (mem_image_of_mem g hz)
      exact hext hwE (image_mono subset_closure hw)
    · have hh : g z ∈ D' ∪ E' := hs'.union_eq.symm ▸ (show g z ∈ c'.traceᶜ from ht)
      exact hext (hh.resolve_left hbad) (mem_image_of_mem g (subset_closure hz))
  · exact hbd hz


open private diskRadialPotential diskRadialPotential_deriv diskRadialPotential_eq halfPlane_ball_signed from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private theorem hyperbolic_bound_on_compact {D K : Set ℂ}
    (ho : IsOpen D) (hs : IsSimplyConnected D) (hp : D ≠ univ)
    (hK : IsCompact K) (hKD : K ⊆ D) (hne : K.Nonempty) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u ∈ K, ∀ v ∈ K, hyperbolicDistance D u v ≤ C := by
  obtain ⟨z, hz⟩ := hne
  have hcomp := hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn (hKD hz)
  have h := normalized_riemann_pair (isRiemannComponent_of_domain ho hs hp (hKD hz))
  let ψ := (normalizedRiemannPair D z).1
  let φ := (normalizedRiemannPair D z).2
  have hp : BiholomorphicPair unitDisk D ψ φ := hcomp ▸ h.2.1
  have hφ : ContinuousOn φ K := fun u hu => (hp.2.1.2 u (hKD hu)).continuousAt.continuousWithinAt
  let ρ : ℂ × ℂ → ℝ := fun w => ‖DiskPhi (φ w.1) (φ w.2)‖
  have hρ {w : ℂ × ℂ} (hw : w ∈ K ×ˢ K) : ρ w < 1 :=
    disk_norm_lt_one ((DiskAutomorphisms.phi_biholomorphicPair _ (hp.2.2.2.1 (hKD hw.1))).2.2.1
      (hp.2.2.2.1 (hKD hw.2)))
  have hcρ : ContinuousOn ρ (K ×ˢ K) := by
    have h₁ : ContinuousOn (fun w : ℂ × ℂ => φ w.1) (K ×ˢ K) :=
      hφ.comp continuous_fst.continuousOn fun _ hw => hw.1
    have h₂ : ContinuousOn (fun w : ℂ × ℂ => φ w.2) (K ×ˢ K) :=
      hφ.comp continuous_snd.continuousOn fun _ hw => hw.2
    apply ContinuousOn.norm
    apply (h₂.sub h₁).div (continuousOn_const.sub (h₁.star.mul h₂))
    intro w hw e
    change 1 - star (φ w.1) * φ w.2 = 0 at e
    have he := congrArg norm (sub_eq_zero.mp e)
    rw [norm_one, norm_mul, norm_star] at he
    have h₁' := disk_norm_lt_one (hp.2.2.2.1 (hKD hw.1))
    have h₂' := disk_norm_lt_one (hp.2.2.2.1 (hKD hw.2))
    have hlt : ‖φ w.1‖ * ‖φ w.2‖ < 1 * 1 :=
      mul_lt_mul'' h₁' h₂' (norm_nonneg _) (norm_nonneg _)
    linarith
  have hρI {w : ℂ × ℂ} (hw : w ∈ K ×ˢ K) : ρ w ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (norm_nonneg _), hρ hw⟩
  have hc : ContinuousOn (fun w => diskRadialPotential (ρ w)) (K ×ˢ K) := by
    intro w hw
    exact (diskRadialPotential_deriv (hρI hw)).continuousAt.comp_continuousWithinAt (hcρ w hw)
  obtain ⟨w, _, hw⟩ := (hK.prod hK).exists_isMaxOn (show (K ×ˢ K).Nonempty from ⟨(z,z), hz,hz⟩) hc
  refine ⟨ENNReal.ofReal (diskRadialPotential (ρ w)), ENNReal.ofReal_lt_top, ?_⟩
  intro u hu v hv
  rw [hyperbolic_distance_in_disk_coordinates hs hp (hKD hu) (hKD hv)]
  change Specs.YeChenExp.Geometry.hyperbolicDistance unitDisk (φ u) (φ v) ≤ _
  rw [hyperbolicDistance_unitDisk (hp.2.2.2.1 (hKD hu)) (hp.2.2.2.1 (hKD hv))]
  apply ENNReal.ofReal_le_ofReal
  have hm := hw (show (u,v) ∈ K ×ˢ K from ⟨hu,hv⟩)
  change diskRadialPotential (ρ (u,v)) ≤ diskRadialPotential (ρ w) at hm
  rw [diskRadialPotential_eq (hρI (show (u,v) ∈ K ×ˢ K from ⟨hu,hv⟩))] at hm
  exact hm

private theorem inward_point_above {I : Set ℝ} (hI : IsOpen I) {σ y : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hy : y ∈ I) :
    ∃ z ∈ I, σ * y < σ * z := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI y hy
  refine ⟨y + σ * (δ / 2), hball (Metric.mem_ball.mpr ?_), ?_⟩
  · rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
    have h : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [h, one_mul, abs_of_pos (half_pos hδ)]
    linarith
  · rcases hσ with rfl | rfl <;> linarith

private theorem unbounded_inward_of_distance_bound {I : Set ℝ} {x x₁ σ a : ℝ} {C : ℝ≥0∞}
    (ho : IsOpen I) (hord : OrdConnected I) (hσ : σ = 1 ∨ σ = -1)
    (hx₁ : x₁ ∈ I) (hxx : 0 < σ * (x₁ - x)) (ha : 0 < a) (hC : C < ⊤)
    (hbound : ∀ Z ∈ inwardStrip I x₁ σ,
      hyperbolicDistance (inwardStrip I x σ) Z (Z + (a : ℂ) * Complex.I) ≤ C) :
    ∀ M : ℝ, ∃ y ∈ I, M < σ * y := by
  by_contra! h
  obtain ⟨M, hM⟩ := h
  let J := (fun y => σ * y) '' I
  have hB : BddAbove J := ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact hM y hy⟩
  let L := sSup J
  have hLt (y : ℝ) (hy : y ∈ I) : σ * y < L := by
    obtain ⟨w, hw, hwy⟩ := inward_point_above ho hσ hy
    exact hwy.trans_le (le_csSup hB (mem_image_of_mem _ hw))
  -- In a half-plane a ball of this fixed radius has Euclidean radius
  -- equal to the boundary distance of its hyperbolic center times sinh s.
  let s := C.toReal + 1
  have hs : 0 < s := by dsimp [s]; positivity
  have hsinh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hcut : max (σ * x₁) (L - a / Real.sinh s) < L :=
    max_lt (hLt x₁ hx₁) (sub_lt_self _ (div_pos ha hsinh))
  obtain ⟨_, ⟨y, hy, rfl⟩, hclose⟩ := exists_lt_of_lt_csSup
    (show J.Nonempty from ⟨_, mem_image_of_mem _ hx₁⟩) hcut
  have hxy : σ * x₁ < σ * y := (le_max_left ..).trans_lt hclose
  have hδ : (L - σ * y) * Real.sinh s < a := by
    apply (lt_div_iff₀ hsinh).mp
    linarith [((le_max_right (σ * x₁) (L - a / Real.sinh s)).trans_lt hclose)]
  let Z : ℂ := ⟨y, 0⟩
  let W := Z + (a : ℂ) * Complex.I
  let S := inwardStrip I x σ
  let endpt := σ * L
  let H := inwardStrip univ endpt (-σ)
  have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsh : S ⊆ H := by
    intro u hu
    refine ⟨mem_univ _, ?_⟩
    have hh := hLt u.re hu.1
    dsimp [endpt]
    nlinarith [congrArg (fun t : ℝ => t * L) hσsq]
  have hZ₁ : Z ∈ inwardStrip I x₁ σ := ⟨hy, by change 0 < σ * (y - x₁); linarith⟩
  have hZ : Z ∈ S := ⟨hy, by change 0 < σ * (y - x); nlinarith⟩
  have hzH : Z ∈ H := hsh hZ
  have hsc {T : Set ℂ} (ht : Convex ℝ T) (hz : Z ∈ T) : IsSimplyConnected T := by
    let _ := ht.contractibleSpace (nonempty_of_mem hz)
    exact (inferInstance : SimplyConnectedSpace T)
  have hproper : H ≠ univ := by
    intro he
    have hh : (⟨endpt, 0⟩ : ℂ) ∈ H := he ▸ mem_univ _
    have : 0 < -σ * (endpt - endpt) := hh.2
    simp at this
  have hHypH := hyperbolic_of_open_simplyConnected (inward_open isOpen_univ endpt (-σ))
    (hsc (inward_convex ordConnected_univ endpt (-σ)) hzH) hproper
  have hHypS := hyperbolic_of_open_simplyConnected (inward_open ho x σ)
    (hsc (inward_convex hord x σ) hZ) (fun he => hproper (univ_subset_iff.mp (he ▸ hsh)))
  have hcon : hyperbolicDistance H Z W ≤ hyperbolicDistance S Z W :=
    hyperbolicDistance_contract ⟨inward_open ho x σ, fun _ _ => differentiableAt_id⟩ hsh hHypS hHypH
  have hlt : hyperbolicDistance H Z W < ENNReal.ofReal s := by
    apply (hcon.trans (hbound Z hZ₁)).trans_lt
    rw [← ENNReal.ofReal_toReal hC.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hs).mpr (by dsimp [s]; linarith)
  have hH : {w : ℂ | 0 < (w.re - endpt) / (Z.re - endpt)} = H := by
    ext w
    have hyL := hLt y hy
    change (0 < (w.re - σ * L) / (y - σ * L)) ↔
      w.re ∈ (univ : Set ℝ) ∧ 0 < -σ * (w.re - σ * L)
    simp only [mem_univ, true_and]
    rcases hσ with hσ | hσ
    · rw [hσ, one_mul, lt_div_iff_of_neg (by simpa [hσ] using sub_neg.mpr hyL),
        zero_mul, neg_mul, one_mul, neg_pos]
    · simp only [hσ, neg_mul, one_mul, neg_neg] at hyL ⊢
      rw [lt_div_iff₀ (by linarith : 0 < y - (-L)), zero_mul]
  have hne : Z.re ≠ endpt := by
    intro h
    exact (ne_of_gt hzH.2) (by rw [h, sub_self, mul_zero])
  have hm : W ∈ hyperbolicBall H Z (ENNReal.ofReal s) := hlt
  rw [← hH, halfPlane_ball_signed endpt Z hs.le hne, Metric.mem_ball, dist_eq_norm] at hm
  have him : (W - (⟨endpt + (Z.re - endpt) * Real.cosh s, Z.im⟩ : ℂ)).im = a := by
    simp [W]
  have hnorm := Complex.abs_im_le_norm (W - (⟨endpt + (Z.re - endpt) * Real.cosh s, Z.im⟩ : ℂ))
  rw [him, abs_of_pos ha] at hnorm
  have habs : |Z.re - endpt| = L - σ * y := by
    have hyL := hLt y hy
    rcases hσ with hσ | hσ
    · simp only [hσ, one_mul] at hyL
      simp only [Z, endpt, hσ, one_mul, abs_of_neg (sub_neg.mpr hyL)]
      ring
    · simp only [hσ, neg_mul, one_mul] at hyL
      simp only [Z, endpt, hσ, neg_mul, one_mul, abs_of_pos (show 0 < y - (-L) by linarith)]
      ring
  rw [habs] at hm
  exact (not_lt_of_ge hnorm) (hm.trans hδ)


open private rectangle_compact rectangle_convex from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private rectangle_interior_mem annulus_preimage from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
open private sliceHeight_bounds height_cells from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem section_displacement {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {p q : ℕ → ℕ} {I : Set ℝ} {P : ℂ → ℂ}
    {a b x x₁ σ : ℝ} {V W : ℕ → Set ℂ}
    (hP : HolomorphicOn (returnStrip I) P)
    (hData : ReturnData U.1 (YeChenExp.f c) I (fun n Z => (r n : ℂ) * P Z) p q a b)
    (hx : x ∈ I) (hx₁ : x₁ ∈ I) (hxx : 0 < σ * (x₁ - x))
    (hAnn : IsSectionAnnulus U
      (fun n => annulusPhi (YeChenExp.f c) (fun Z => (r n : ℂ) * P Z) (V n) (W n) (p n) (q n) a b)
      (fun n Z => (r n : ℂ) * P Z) (YeChenExp.f c) p q a b I x σ) :
    let D := fun y n => annulusInnerDisk
      (annulusPhi (YeChenExp.f c) (fun Z => (r n : ℂ) * P Z) (V n) (W n) (p n) (q n) a b) y
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ n in freeFilter U, ∀ z ∈ closure (D x₁ n),
        z ∈ D x n ∧ ((YeChenExp.f c)^[p n]) z ∈ D x n ∧
          hyperbolicDistance (D x n) z (((YeChenExp.f c)^[p n]) z) ≤ C := by
  dsimp only
  let f := YeChenExp.f c
  let chart := fun n Z => (r n : ℂ) * P Z
  let Φ := fun n => annulusPhi f (chart n) (V n) (W n) (p n) (q n) a b
  let D := fun y n => annulusInnerDisk (Φ n) y
  have hσ := hAnn.1
  obtain ⟨hf, _, hI, hne, hord, ha, hb, hpos, hcharts, hp, hq, _⟩ := hData
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hI x₁ hx₁
  let m := σ * (x₁ - x)
  let δ := min 1 (min (η / 2) (m / 2))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (half_pos hη) (half_pos hxx))
  have hδη : δ ≤ η / 2 := (min_le_right ..).trans (min_le_left ..)
  have hδm : δ ≤ m / 2 := (min_le_right ..).trans (min_le_right ..)
  have hδ₁ : δ ≤ 1 := min_le_left ..
  let e := δ / 8
  have he : 0 < e := by positivity
  let M := max a b
  have hM : 0 < M := ha.trans_le (le_max_left ..)
  let R := M + a + 3
  have hR : 0 < R := by dsimp [R]; positivity
  let K := returnRectangle (x₁-δ) (x₁+δ) (-R) R
  let K' := returnRectangle (x₁-δ/2) (x₁+δ/2) (-R+1) (R-1)
  let Ω := interior K
  have hKK : K' ⊆ Ω := fun _ hz => rectangle_interior_mem
    ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hK'ne : K'.Nonempty := ⟨⟨x₁, 0⟩, ⟨
    ⟨by linarith, by linarith⟩, ⟨by dsimp [R]; linarith, by dsimp [R]; linarith⟩⟩⟩
  have hKS : K ⊆ returnStrip I := by
    intro z hz
    exact hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;>
      linarith [hz.1.1, hz.1.2]))
  have hmargin : ∀ z ∈ K, m / 2 ≤ σ * (z.re - x) := by
    intro z hz
    rcases hσ with h | h
    · simp only [m, h, one_mul] at hδm ⊢
      linarith [hz.1.1]
    · simp only [m, h, neg_mul, one_mul] at hδm ⊢
      linarith [hz.1.2]
  have heMargin : e ≤ m / 2 := by dsimp [e]; linarith
  obtain ⟨α, γ, s, t, R', hInt, hxInt, has, hst, htg, hR', hKR⟩ :=
    rectangle_bounds hI hord (rectangle_compact (x₁-δ) (x₁+δ) (-R) R) hKS hx
  have hα : α < x₁-δ := has.trans_le
    (hKR (show (⟨x₁-δ, 0⟩ : ℂ) ∈ K from
      ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, hR.le⟩⟩)).1.1
  have hγ : x₁+δ < γ := (hKR
    (show (⟨x₁+δ, 0⟩ : ℂ) ∈ K from ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, hR.le⟩⟩)).1.2.trans_lt htg
  have hxC := Ioo_subset_Icc_self hxInt
  have hx₁C : x₁ ∈ Icc α γ := ⟨by linarith, by linarith⟩
  obtain ⟨hNest, hChart⟩ := hAnn.2 α γ hInt hxInt
  have hUni := returnIterates_univalent U.1 f I chart p q a b hf hI hord hcharts hp hq
    1 zero_lt_one (x₁-δ) (x₁+δ) (-R) R hKS
  have hHeight := returnHeight_tendsto U.1 p q a b ha hb
    (returnSliceCount_tendsto U.1 f I chart p q a b hI hne hord ha hb hpos hcharts hp hq)
  have hHeight' : ∀ᶠ n in freeFilter U, δ + 2*e < returnHeight (p n) (q n) a b :=
    (tendsto_atTop.1 hHeight (δ + 2*e + 1)).mono (fun _ h => by linarith)
  obtain ⟨_, _, _, _, _, _, _, hpDom, hpLim⟩ :=
    hp (rectangle_compact (x₁-δ) (x₁+δ) (-R) R) hKS
  have hpClose : ∀ᶠ n in freeFilter U, ∀ Z ∈ K, ∃ Z' : ℂ,
      chart n Z' = (f^[p n]) (chart n Z) ∧ ‖Z' - (Z + (a : ℂ) * Complex.I)‖ < e := by
    filter_upwards [hpDom, Metric.tendstoUniformlyOn_iff.mp hpLim e he] with n hn hc
    exact fun z hz => ⟨_, (returnMap_spec (hn hz)).2, by
      simpa only [dist_eq_norm, norm_sub_rev] using hc z hz⟩
  have hΩOpen : IsOpen Ω := isOpen_interior
  have hΩSC : IsSimplyConnected Ω := by
    let _ := ((rectangle_convex (x₁-δ) (x₁+δ) (-R) R).interior).contractibleSpace
      (hK'ne.mono hKK)
    exact (inferInstance : SimplyConnectedSpace Ω)
  have hΩProp : Ω ≠ univ := by
    intro heq
    have hz : (⟨x₁+δ+1, 0⟩ : ℂ) ∈ Ω := heq ▸ mem_univ _
    have hh := (interior_subset hz : (⟨x₁+δ+1, 0⟩ : ℂ) ∈ K).1.2
    change x₁+δ+1 ≤ x₁+δ at hh
    linarith
  obtain ⟨C, hC, hc⟩ := hyperbolic_bound_on_compact hΩOpen hΩSC hΩProp
    (rectangle_compact (x₁-δ/2) (x₁+δ/2) (-R+1) (R-1)) hKK hK'ne
  refine ⟨C, hC, ?_⟩
  filter_upwards [hpos, hUni, hHeight', hpClose, hNest,
    hChart s t has hst htg R' hR' e he] with n hn hun hH hpc hnest hchart
  obtain ⟨N, hKN, hun⟩ := hun
  obtain ⟨loop, hl⟩ := hnest.2.1 x hxC
  obtain ⟨loop₁, hl₁⟩ := hnest.2.1 x₁ hx₁C
  obtain ⟨hH₀, hcell⟩ := height_cells hn.1 hn.2 ha hb
  obtain ⟨_, E, hside⟩ := section_sides hH₀ hl
  obtain ⟨htrace₁, E₁, hside₁⟩ := section_sides hH₀ hl₁
  have hinc : closure (D x₁ n) ⊆ D x n :=
    (hnest.2.2.2 α ⟨le_rfl, hInt.1⟩ γ ⟨hInt.1, le_rfl⟩ hInt.1).1.2
      x hxC x₁ hx₁C hxx
  have htarget : ∀ w ∈ D x n, IsHyperbolicComponent (D x n) w :=
    hyperbolic_of_open_simplyConnected hside.open_inside (inside_simplyConnected hH₀ hl).2
      (fun h => (jordan_inside_ne_univ hside) h)
  have hboundary : ∀ z ∈ frontier (D x₁ n),
      (f^[p n]) z ∈ D x n ∧ hyperbolicDistance (D x n) z ((f^[p n]) z) ≤ C := by
    intro z hz
    rw [hside₁.frontier_inside, htrace₁] at hz
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨j, v, hv, rfl⟩ := hcell y
    let Ξ := annulusIterateChart f (chart n) (p n) (q n) j
    have hvM : v ≤ M := hv.2.le.trans (sliceHeight_bounds (p n) (q n) a b j).2
    have hQK : returnRectangle (x₁-δ) (x₁+δ) (v-δ) (v+δ) ⊆ K := by
      intro z hz
      exact ⟨hz.1, ⟨by dsimp [R]; linarith [hv.1, hz.2.1],
        by dsimp [R]; linarith [hz.2.2]⟩⟩
    have htime : ((annulusTime (p n) (q n) j : ℕ) : ℝ) ≤
        1 * (returnTime (p n) (q n) : ℝ) := by
      simpa only [one_mul] using
        (show (annulusTime (p n) (q n) j : ℝ) ≤ (returnTime (p n) (q n) : ℝ) by
          exact_mod_cast (annulusTime_lt (Nat.add_pos_left hn.1 _) j).le)
    -- Recover the boundary mark in a slice chart, then use the same chart
    -- for its forward image. Both parameters remain in the fixed compact rectangle.
    obtain ⟨Z, hZ, hZx, hZv, hZeq⟩ := annulus_preimage he (by dsimp [e]; linarith) hH
      hα hγ (by simpa only [id_eq] using hnest.1)
      ⟨N, hQK.trans hKN, hun _ htime⟩
      (fun z hz => (hchart j).1 z (hKR (hQK hz)))
    change Ξ Z = _ at hZeq
    obtain ⟨Z', hZ'eq, hZ'⟩ := hpc Z (hQK hZ)
    have hre := (Complex.abs_re_le_norm _).trans_lt hZ'
    have him := (Complex.abs_im_le_norm _).trans_lt hZ'
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, mul_one, add_zero] at hre him
    have hZK' : Z ∈ K' := by
      have hx := abs_lt.mp hZx
      have hy := abs_lt.mp hZv
      exact ⟨⟨by dsimp [e] at hx; linarith, by dsimp [e] at hx; linarith⟩,
        ⟨by dsimp [R, e] at *; linarith [hv.1], by dsimp [R, e] at *; linarith⟩⟩
    have hZ'K' : Z' ∈ K' := by
      have hx := abs_lt.mp hZx
      have hy := abs_lt.mp hZv
      have hx' := abs_lt.mp hre
      have hy' := abs_lt.mp him
      exact ⟨⟨by dsimp [e] at *; linarith, by dsimp [e] at *; linarith⟩,
        ⟨by dsimp [R, e] at *; linarith [hv.1], by dsimp [R, e] at *; linarith⟩⟩
    have hΥ : MapsTo Ξ Ω (D x n) := by
      intro z hz
      have hzK : z ∈ K := interior_subset hz
      obtain ⟨z', hz', heq⟩ :=
        (hchart j).2.2 z (hKR hzK) (heMargin.trans (hmargin z hzK))
      change z' = Ξ z at heq
      exact heq ▸ hz'
    have hhol : HolomorphicOn Ω Ξ := ⟨hΩOpen, fun z hz =>
      (hf.iterate _ _).comp z ((differentiableAt_const (c := (r n : ℂ))).mul (hP.2 z (hKS (interior_subset hz))))⟩
    have heq : Ξ Z' = (f^[p n]) (Ξ Z) := by
      change (f^[annulusTime (p n) (q n) j]) (chart n Z') =
        (f^[p n]) ((f^[annulusTime (p n) (q n) j]) (chart n Z))
      rw [hZ'eq, ← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]
    rw [← hZeq, ← heq]
    exact ⟨hΥ (hKK hZ'K'), (hyperbolicDistance_contract hhol hΥ
      (hyperbolic_of_open_simplyConnected hΩOpen hΩSC hΩProp) htarget).trans (hc Z hZK' Z' hZ'K')⟩
  have hmap := mapsTo_closed_inside_of_frontier hside₁ hside (hf.iterate (p n))
    (fun z hz => (hboundary z hz).1)
  intro z hz
  exact ⟨hinc hz, hmap hz, hyperbolicDistance_boundary_maximum hside₁.bounded_inside
    hside.open_inside (inside_simplyConnected hH₀ hl).2 (jordan_inside_ne_univ hside)
    ⟨hside₁.open_inside, fun _ _ => differentiableAt_id⟩
    ⟨hside₁.open_inside, fun w _ => hf.iterate (p n) w⟩
    continuous_id.continuousOn (hf.iterate (p n)).continuous.continuousOn hinc hmap
    (fun w hw => (hboundary w hw).2) z hz⟩


open private inward_of_coordinates from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCoverage
open private zero_section_chart from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInnerKernel

private theorem point_in_smaller_disk {U : FreeUltrafilter}
    {r : ℕ → ℝ} {f P : ℂ → ℂ} {p q : ℕ → ℕ} {I : Set ℝ}
    {a b x x₁ σ : ℝ} {V W : ℕ → Set ℂ}
    (hData : ReturnData U.1 f I (fun n Z => (r n : ℂ) * P Z) p q a b)
    (hx : x ∈ I) (hx₁ : x₁ ∈ I)
    (hAnn : IsSectionAnnulus U
      (fun n => annulusPhi f (fun Z => (r n : ℂ) * P Z) (V n) (W n) (p n) (q n) a b)
      (fun n Z => (r n : ℂ) * P Z) f p q a b I x σ)
    {Z : ℂ} (hZ : Z ∈ inwardStrip I x₁ σ) :
    ∀ᶠ n in freeFilter U, (r n : ℂ) * P Z ∈ annulusInnerDisk
      (annulusPhi f (fun z => (r n : ℂ) * P z) (V n) (W n) (p n) (q n) a b) x₁ := by
  obtain ⟨_, _, hI, _, hord, ha, hb, hpos, _⟩ := hData
  let K : Set ℂ := {Z, ⟨x₁, 0⟩}
  have hKS : K ⊆ returnStrip I := by
    rintro _ (rfl | hz)
    · exact hZ.1
    · rw [mem_singleton_iff.mp hz]
      exact hx₁
  obtain ⟨α, γ, s, t, R, hInt, hxInt, has, hst, htg, hR, hK⟩ :=
    rectangle_bounds hI hord (isCompact_singleton.insert Z) hKS hx
  have hx₁K := (hK (mem_insert_of_mem _ (mem_singleton _))).1
  have hx₁C : x₁ ∈ Icc α γ := ⟨has.le.trans hx₁K.1, hx₁K.2.trans htg.le⟩
  let e := σ * (Z.re - x₁) / 2
  have he : 0 < e := half_pos hZ.2
  obtain ⟨hNest, hChart⟩ := hAnn.2 α γ hInt hxInt
  filter_upwards [hpos, hNest, hChart s t has hst htg R hR e he] with n hn hnest hchart
  obtain ⟨X, Y, hX, hXe, _, hEq⟩ := (hchart 0).1 Z (hK (mem_insert _ _))
  rw [zero_section_chart] at hEq
  rw [← hEq]
  have hsign : 0 < σ * (X - x₁) := by
    have hh := abs_lt.mp hXe
    rcases hAnn.1 with hs | hs
    · simp only [e, hs, one_mul] at hh ⊢
      linarith [hh.1, hh.2]
    · simp only [e, hs, neg_mul, one_mul] at hh ⊢
      linarith [hh.1, hh.2]
  exact inward_of_coordinates (period_positive hn.1 hn.2 ha hb)
    (hnest.2.1 X (Ioo_subset_Icc_self hX))
    (hnest.2.2.2 α ⟨le_rfl, hInt.1⟩ γ ⟨hInt.1, le_rfl⟩ hInt.1).1
    hx₁C (Ioo_subset_Icc_self hX) hsign

private theorem tendsto_rescaled_p {c : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {p : ℕ → ℕ} {I : Set ℝ} {P : ℂ → ℂ} {a : ℝ}
    (hr : ∀ n, 0 < r n) (hP : HolomorphicOn (returnStrip I) P)
    (hp : ReturnConverges (freeFilter U) (returnStrip I) (YeChenExp.f c)
      (fun n Z => (r n : ℂ) * P Z) p a)
    {Z : ℂ} (hZ : Z ∈ returnStrip I) :
    Tendsto (fun n => rescaledIterate c r p n (P Z)) (freeFilter U)
      (𝓝 (P (Z + (a : ℂ) * Complex.I))) := by
  obtain ⟨_, _, _, _, hRS, _, hS, hdom, hconv⟩ :=
    hp isCompact_singleton (singleton_subset_iff.mpr hZ)
  have hlim := hconv.tendsto_at (mem_singleton Z)
  have hcomp := ((hP.2 _ (hRS (interior_subset (hS (mem_singleton Z))))).continuousAt.tendsto).comp hlim
  apply hcomp.congr'
  filter_upwards [hdom] with n hn
  have h := (returnMap_spec (hn (mem_singleton Z))).2
  change (r n : ℂ) * P _ = _ at h
  change P _ = ((YeChenExp.f c)^[p n]) ((r n : ℂ) * P Z) / (r n : ℂ)
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (hr n).ne')).mpr
  rw [mul_comm]
  exact h

private theorem scaled_disk_distance {r : ℝ} (hr : 0 < r) {D : Set ℂ}
    (ho : IsOpen D) (hs : IsSimplyConnected D) (hp : D ≠ univ)
    {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) :
    hyperbolicDistance ((fun u : ℂ => (r : ℂ) * u) ⁻¹' D) (z / r) (w / r) =
      hyperbolicDistance D z w := by
  let E := (fun u : ℂ => (r : ℂ) * u) ⁻¹' D
  have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let e : ℂ ≃ₜ ℂ := Homeomorph.smul (Units.mk0 (r : ℂ) hr₀)
  have hmul (u : ℂ) : (r : ℂ) * (u / (r : ℂ)) = u := by
    exact mul_div_cancel₀ _ hr₀
  have hb : BiholomorphicPair D E (fun u : ℂ => u / (r : ℂ)) (fun u : ℂ => (r : ℂ) * u) := by
    refine ⟨⟨ho, fun _ _ => differentiableAt_id.div_const _⟩,
      ⟨ho.preimage (continuous_const.mul continuous_id), fun _ _ => (differentiableAt_const (c := (r : ℂ))).mul differentiableAt_id⟩,
      fun u hu => ?_, fun u hu => hu, fun u _ => hmul u, fun u _ => ?_⟩
    · change (r : ℂ) * (u / (r : ℂ)) ∈ D
      rwa [hmul]
    · change (r : ℂ) * u / r = u
      rw [mul_comm, mul_div_cancel_right₀ _ hr₀]
  have hEs : IsSimplyConnected E := e.isSimplyConnected_preimage.mpr hs
  have hEp : E ≠ univ := by
    intro he
    apply hp
    apply univ_subset_iff.mp
    intro u _
    have hh : u / (r : ℂ) ∈ E := he ▸ mem_univ _
    change (r : ℂ) * (u / (r : ℂ)) ∈ D at hh
    rwa [hmul] at hh
  exact hyperbolic_distance_of_pair hb (hyperbolic_of_open_simplyConnected ho hs hp)
    (hyperbolic_of_open_simplyConnected hb.2.1.1 hEs hEp) hz hw

theorem inward_annulus_kernel : inward_annulus_kernel_type := by
  intro c U r d p q I P a b x σ v V W f A chart Φ D G hc hr hd hv hP hData hx hAnn
  let _ : (Specs.YeChenExp.Limits.freeFilter U).NeBot := U.1.neBot
  obtain ⟨_, _, hkernel⟩ := inner_disk_kernel hc hr hd hv hP hData hx hAnn
  have hP' := hP
  obtain ⟨Q, hPair⟩ := hP'
  have hI := hData.2.2.1
  have hord := hData.2.2.2.2.1
  have hσ := hAnn.1
  have ha := hData.2.2.2.2.2.1
  have hb := hData.2.2.2.2.2.2.1
  have hpos := hData.2.2.2.2.2.2.2.1
  have hp := hData.2.2.2.2.2.2.2.2.2.1
  let S := inwardStrip I x σ
  have hGpair := strip_holomorphic_image hPair (inward_open hI x σ)
    (show S ⊆ returnStrip I from fun _ hz => hz.1)
  obtain ⟨α, γ, _, _, _, hInt, hxInt, _, _, _, _, _⟩ :=
    rectangle_bounds hI hord (isCompact_empty (X := ℂ)) (empty_subset _) hx
  have hD : ∀ᶠ n in freeFilter U,
      IsOpen (D x n) ∧ IsSimplyConnected (D x n) ∧ D x n ≠ univ := by
    filter_upwards [hpos, (hAnn.2 α γ hInt hxInt).1] with n hn hnest
    obtain ⟨loop, hloop⟩ := hnest.2.1 x (Ioo_subset_Icc_self hxInt)
    have hH := period_positive hn.1 hn.2 ha hb
    obtain ⟨_, _, hs⟩ := section_sides hH hloop
    exact ⟨hs.open_inside, (inside_simplyConnected hH hloop).2, jordan_inside_ne_univ hs⟩
  have hBounds : ∀ x₁ ∈ I, 0 < σ * (x₁ - x) →
      ∃ C : ℝ≥0∞, C < ⊤ ∧
        (∀ᶠ n in freeFilter U, ∀ z ∈ closure (D x₁ n),
          z ∈ D x n ∧ (f^[p n]) z ∈ D x n ∧ hyperbolicDistance (D x n) z ((f^[p n]) z) ≤ C) ∧
        ∀ Z ∈ inwardStrip I x₁ σ, hyperbolicDistance S Z (Z + (a : ℂ) * Complex.I) ≤ C := by
    intro x₁ hx₁ hxx
    obtain ⟨C, hC, hbound⟩ := section_displacement hPair.1 hData hx hx₁ hxx hAnn
    refine ⟨C, hC, hbound, ?_⟩
    intro Z hZ
    let W := Z + (a : ℂ) * Complex.I
    have hZx : Z ∈ S := ⟨hZ.1, by
      have hh := hZ.2
      change 0 < σ * (Z.re - x₁) at hh
      change 0 < σ * (Z.re - x)
      nlinarith⟩
    have hWre : W.re = Z.re := by simp [W]
    have hWx : W ∈ S := by
      refine ⟨?_, ?_⟩
      · change W.re ∈ I
        rw [hWre]
        exact hZx.1
      · rw [hWre]
        exact hZx.2
    have hPZ : P Z ∈ G := mem_image_of_mem _ hZx
    have hPW : P W ∈ G := mem_image_of_mem _ hWx
    obtain ⟨_, _, _, _, hdist⟩ :=
      inner_disk_riemann_limit hc hr hd hv hP hData hx hAnn (P Z) hPZ
    have hres := tendsto_rescaled_p hr.1 hPair.1 hp hZ.1
    have hlim := hdist hPZ hPW tendsto_const_nhds hres
    have hmem := point_in_smaller_disk hData hx hx₁ hAnn hZ
    have hle : ∀ᶠ n in freeFilter U, hyperbolicDistance (rescaledDisk r (D x) n)
        (P Z) (rescaledIterate c r p n (P Z)) ≤ C := by
      filter_upwards [hD, hmem, hbound] with n hn₀ hn hb
      obtain ⟨hz, hw, hd⟩ := hb _ (subset_closure hn)
      have hh := scaled_disk_distance (hr.1 n) hn₀.1 hn₀.2.1 hn₀.2.2 hz hw
      have he : (r n : ℂ) * P Z / (r n : ℂ) = P Z := by
        rw [mul_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hr.1 n).ne')]
      rw [he] at hh
      exact hh.trans_le hd
    have hdistG := le_of_tendsto hlim hle
    have hs : IsSimplyConnected S := by
      let _ := (inward_convex hord x σ).contractibleSpace (nonempty_of_mem hZx)
      exact (inferInstance : SimplyConnectedSpace S)
    let _ : SimplyConnectedSpace S := hs
    have hsG : IsSimplyConnected G := (Aut.homeomorphOfPair hGpair).symm.toHomotopyEquiv.simplyConnectedSpace
    have hprop : S ≠ univ := by
      intro he
      have hm : (⟨x, 0⟩ : ℂ) ∈ S := he ▸ mem_univ _
      have : 0 < σ * (x - x) := hm.2
      simp at this
    have hGprop : G ≠ univ := by
      intro he
      have h0 : (0 : ℂ) ∈ G := he ▸ mem_univ _
      exact returnComponent_omits_zero hc hr hd hv (image_subset_iff.mpr
        (hPair.2.2.1.mono_left (fun _ hz => hz.1)) h0)
    change hyperbolicDistance G (P Z) (P W) ≤ C at hdistG
    rwa [hyperbolic_distance_of_pair hGpair
      (hyperbolic_of_open_simplyConnected hGpair.1.1 hs hprop)
      (hyperbolic_of_open_simplyConnected hGpair.2.1.1 hsG hGprop) hZx hWx] at hdistG
  have hUnbounded : ∀ M : ℝ, ∃ y ∈ I, M < σ * y := by
    obtain ⟨x₁, hx₁, hxlt⟩ := inward_point_above hI hσ hx
    have hxx : 0 < σ * (x₁ - x) := by linarith
    obtain ⟨C, hC, _, hlim⟩ := hBounds x₁ hx₁ hxx
    exact unbounded_inward_of_distance_bound hI hord hσ hx₁ hxx ha hC hlim
  refine ⟨hkernel, hBounds, hUnbounded, ?_⟩
  intro he
  rcases hσ with h | h
  · exact h
  · obtain ⟨y, hy, hlt⟩ := hUnbounded 0
    rw [he] at hy
    have hy' : 0 < y := hy
    linarith [show 0 < -y by simpa [h] using hlt]


open private intervalExhaustion diagonalChoice annulusNestingOn_mono from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

/-- Select branches on expanding compact intervals for a fixed section. -/
theorem section_annulus_exists {U : FreeUltrafilter} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ℕ → ℂ → ℂ} {p q : ℕ → ℕ} {a b x : ℝ}
    (hData : ReturnData U.1 f I chart p q a b) (hx : x ∈ I) :
    ∃ (V W : ℕ → Set ℂ) (σ : ℝ), IsSectionAnnulus U
      (fun n => annulusPhi f (chart n) (V n) (W n) (p n) (q n) a b)
      chart f p q a b I x σ := by
  classical
  have ⟨_, _, hI, hne, hord, _⟩ := hData
  obtain ⟨lo, hi, hInt, hcover⟩ := intervalExhaustion hI hne hord
  have hwide (k : ℕ) : ∃ α γ : ℝ, IsAnnulusInterval I α γ ∧ x ∈ Ioo α γ ∧
      α < lo k ∧ hi k < γ := by
    obtain ⟨α, γ, s, t, R, hInt', hx', hs, _, ht, _, hK⟩ :=
      rectangle_bounds hI hord (rectangle_compact (lo k) (hi k) (-1) 1)
        (fun _ hz => (hInt k).2 hz.1) hx
    have hlo := (hK (show (⟨lo k, 0⟩ : ℂ) ∈ returnRectangle (lo k) (hi k) (-1) 1 from
      ⟨⟨le_rfl, (hInt k).1⟩, by norm_num⟩)).1.1
    have hhi := (hK (show (⟨hi k, 0⟩ : ℂ) ∈ returnRectangle (lo k) (hi k) (-1) 1 from
      ⟨⟨(hInt k).1, le_rfl⟩, by norm_num⟩)).1.2
    exact ⟨α, γ, hInt', hx', hs.trans_le hlo, hhi.trans_lt ht⟩
  choose α γ hinterval hxI hl hg using hwide
  choose V W sign hsign hnest hchart _ _ using fun k => annulus hData (hinterval k)
  let Φ k n := annulusPhi f (chart n) (V k n) (W k n) (p n) (q n) a b
  let Ξ n j := annulusIterateChart f (chart n) (p n) (q n) j
  let B n j := annulusBaseHeight (p n) (q n) a b j
  let good (k n : ℕ) :=
    AnnulusNestingOn (Φ k n) id (α k) (γ k) (sign k) ∧
    ∀ j : ℤ, AnnulusChartOn (Φ k n) id (Ξ n j) (B n j)
      (α k) (γ k) (sign k) x (lo k) (hi k) (k + 1 : ℝ) ((k + 1 : ℝ)⁻¹)
  have hgood (k : ℕ) : ∀ᶠ n in freeFilter U, good k n := by
    have hk : 0 < (k : ℝ) + 1 := by positivity
    filter_upwards [hnest k 1 zero_lt_one,
      hchart k (α k) (γ k) subset_rfl x (hxI k) 1 zero_lt_one (lo k) (hi k)
        (hl k) (hInt k).1 (hg k) ((k : ℝ) + 1) hk _ (inv_pos.mpr hk)] with n hn hh
    have h0 : ((0 : ℕ) : ℝ) ≤ 1 * (returnTime (p n) (q n) : ℝ) := by
      simpa only [Nat.cast_zero, one_mul] using Nat.cast_nonneg (α := ℝ) (returnTime (p n) (q n))
    refine ⟨?_, fun j => ?_⟩
    · simpa only [iterate_zero] using hn 0 h0
    · simpa only [iterate_zero, id_eq] using hh 0 h0 j
  -- At index n use the branches from the largest successful test level at most n.
  obtain ⟨level, hlevel, hgood'⟩ :=
    diagonalChoice (show Tendsto id (freeFilter U) atTop from tendsto_id'.mpr U.2) hgood
  obtain ⟨σ, hσ, hσeq⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ n in freeFilter U, sign (level n) = σ := by
    rcases U.1.eventually_or.mp (Eventually.of_forall (fun n => hsign (level n))) with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  refine ⟨fun n => V (level n) n, fun n => W (level n) n, σ, hσ, ?_⟩
  intro A G hAG hxAG
  obtain ⟨k, hk⟩ := hcover hAG
  have hN : ∀ᶠ n in freeFilter U, AnnulusNestingOn (Φ (level n) n) id A G σ := by
    filter_upwards [hgood', hσeq, tendsto_atTop.mp hlevel k] with n hn hs hl'
    have hsub := (hk (level n) hl').trans
      (Icc_subset_Icc (hl (level n)).le (hg (level n)).le)
    rw [← hs]
    exact annulusNestingOn_mono hn.1 hsub
  refine ⟨hN, ?_⟩
  intro s t hs hst ht R hR ε hε
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (max R ((min ε (min (s-A) (G-t)))⁻¹))
  let e := min ε (min (s-A) (G-t))
  have he : 0 < e := lt_min hε (lt_min (sub_pos.mpr hs) (sub_pos.mpr ht))
  filter_upwards [hgood', hσeq, tendsto_atTop.mp hlevel k, tendsto_atTop.mp hlevel k₁]
    with n hn hsign' hnK hnR
  intro j
  let ℓ := level n
  have hh₁ : (k₁ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hnR
  have hRℓ : R ≤ (ℓ : ℝ) + 1 := by linarith [le_max_left R e⁻¹]
  have heℓ : ((ℓ : ℝ) + 1)⁻¹ ≤ e := by
    have hh : e⁻¹ ≤ (ℓ : ℝ) + 1 := by linarith [le_max_right R e⁻¹]
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr he) hh
  have heε : ((ℓ : ℝ) + 1)⁻¹ ≤ ε := heℓ.trans (min_le_left ..)
  have hbox : returnRectangle s t (-R) R ⊆
      returnRectangle (lo ℓ) (hi ℓ) (-(ℓ + 1 : ℝ)) (ℓ + 1 : ℝ) := by
    intro z hz
    have hz' : z.re ∈ Icc A G :=
      ⟨hs.le.trans hz.1.1, hz.1.2.trans ht.le⟩
    exact ⟨hk ℓ hnK hz', ⟨(neg_le_neg hRℓ).trans hz.2.1, hz.2.2.trans hRℓ⟩⟩
  have hY : Icc (-R) R ⊆ Icc (-(ℓ + 1 : ℝ)) (ℓ + 1 : ℝ) :=
    Icc_subset_Icc (neg_le_neg hRℓ) hRℓ
  obtain ⟨hcoord, ⟨g, hgc, hgraph, ⟨N, u, v, br, hcv, hp⟩, heq⟩, hIn⟩ := hn.2 j
  refine ⟨?_, ⟨g, hgc.mono hY, ?_, ?_, fun z hz => heq z (hbox hz)⟩, ?_⟩
  · intro z hz
    obtain ⟨X, Y, _, hX, hY, hxy⟩ := hcoord z (hbox hz)
    have hXL := (abs_lt.mp hX).1
    have hXR := (abs_lt.mp hX).2
    have hA := heℓ.trans ((min_le_right ε _).trans (min_le_left (s-A) (G-t)))
    have hG := heℓ.trans ((min_le_right ε _).trans (min_le_right (s-A) (G-t)))
    exact ⟨X, Y, ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      hX.trans_le heε, hY.trans_le heε, hxy⟩
  · intro y hy
    have hh := hgraph y (hY hy)
    exact ⟨hh.1.trans_le heε, hh.2⟩
  · refine ⟨N, fun m => max (u m) (-R), fun m => min (v m) R, br, ?_, ?_⟩
    · intro y hy
      obtain ⟨m, hm⟩ := hcv y (hY hy)
      exact ⟨m, ⟨max_le hm.1 hy.1, le_min hm.2 hy.2⟩⟩
    · intro m
      have hshort := Icc_subset_Icc (le_max_left (u m) (-R)) (min_le_left (v m) R)
      exact ⟨Icc_subset_Icc (le_max_right ..) (min_le_right ..), (hp m).2.1.mono hshort,
        fun y hy => ⟨((hp m).2.2 y (hshort hy)).1, ((hp m).2.2 y (hshort hy)).2.trans_le heε⟩⟩
  · intro z hz hm
    exact hIn z (hbox hz) (heε.trans (hsign' ▸ hm))

end YeChenExp
