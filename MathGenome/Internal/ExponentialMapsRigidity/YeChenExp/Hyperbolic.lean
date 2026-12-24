import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Hyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section

open Set Filter Function MeasureTheory D12Complex
open scoped ENNReal Topology unitInterval ContinuousMap NNReal

namespace YeChenExp

open Specs.YeChenExp.Hyperbolic

open private zero_mem_unitDisk isOpen_unitDisk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private plane_cover_mapsTo plane_cover_holomorphic from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws

private theorem holomorphic_contDiffOn_real {U : Set ℂ} {f : ℂ → ℂ}
    (hf : HolomorphicOn U f) : ContDiffOn ℝ 1 f U := by
  have hd : DifferentiableOn ℂ f U := fun z hz => (hf.2 z hz).differentiableWithinAt
  exact (hd.contDiffOn hf.1 : ContDiffOn ℂ 1 f U).restrict_scalars ℝ

private theorem path_extend_mem {U : Set ℂ} {x y : ℂ} {γ : Path x y}
    (hγ : range γ ⊆ U) (t : ℝ) : γ.extend t ∈ U :=
  hγ (γ.extend_range ▸ mem_range_self t)

private theorem path_map_extend {x y : ℂ} {γ : Path x y} {f : ℂ → ℂ}
    (hc : ContinuousOn f (range γ)) :
    (γ.map' hc).extend = f ∘ γ.extend := rfl

private theorem piecewiseC1_map {U : Set ℂ} {x y : ℂ} {γ : Path x y} {f : ℂ → ℂ}
    (hf : HolomorphicOn U f) (hs : PiecewiseC1 γ) (hγ : range γ ⊆ U)
    (hc : ContinuousOn f (range γ)) : PiecewiseC1 (γ.map' hc) := by
  obtain ⟨n, t, ht, h0, h1, hs⟩ := hs
  refine ⟨n, t, ht, h0, h1, fun i => ?_⟩
  rw [path_map_extend hc]
  exact (holomorphic_contDiffOn_real hf).comp (hs i) fun v _ => path_extend_mem hγ v

private theorem partition_exists_mem_Ioo {n : ℕ} {t : Fin (n + 1) → ℝ}
    {s : ℝ} (hs₀ : t 0 ≤ s) (hs₁ : s < t (Fin.last n)) (hex : s ∉ range t) :
    ∃ i : Fin n, s ∈ Ioo (t i.castSucc) (t i.succ) := by
  classical
  let P (k : ℕ) := ∃ j : Fin (n + 1), j.val = k ∧ s < t j
  have hP : ∃ k, P k := ⟨n, Fin.last n, rfl, hs₁⟩
  obtain ⟨j, hj, hjs⟩ := Nat.find_spec hP
  have hj₀ : j.val ≠ 0 := by
    intro he
    have : j = 0 := Fin.ext he
    subst j
    exact (not_lt_of_ge hs₀) hjs
  let i : Fin n := ⟨j.val - 1, by omega⟩
  have hi : i.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
  have hleft : ¬ s < t i.castSucc := by
    intro hlt
    apply Nat.find_min hP (m := j.val - 1) (by omega)
    exact ⟨i.castSucc, rfl, hlt⟩
  exact ⟨i, lt_of_le_of_ne (le_of_not_gt hleft) (fun h => hex ⟨i.castSucc, h⟩), hi ▸ hjs⟩

private theorem piecewiseC1_ae_differentiable {x y : ℂ} {γ : Path x y}
    (hγ : PiecewiseC1 γ) :
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), DifferentiableAt ℝ γ.extend t := by
  obtain ⟨n, ts, _, h0, h1, hs⟩ := hγ
  have hn : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ∉ range ts :=
    (finite_range ts).countable.ae_notMem _
  filter_upwards [ae_restrict_mem measurableSet_Icc, hn] with t ht hnt
  have ht₁ : t < ts (Fin.last n) := by
    rw [h1]
    exact lt_of_le_of_ne ht.2 (fun he => hnt ⟨Fin.last n, h1.trans he.symm⟩)
  obtain ⟨i, hi⟩ := partition_exists_mem_Ioo (h0 ▸ ht.1) ht₁ hnt
  apply ((hs i).differentiableOn (by norm_num) t (Ioo_subset_Icc_self hi)).differentiableAt
  exact Filter.mem_of_superset (Ioo_mem_nhds hi.1 hi.2) Ioo_subset_Icc_self

private theorem path_map_speed {U : Set ℂ} {x y : ℂ} {γ : Path x y} {f : ℂ → ℂ}
    (hf : HolomorphicOn U f) (hγ : range γ ⊆ U) (hc : ContinuousOn f (range γ))
    {t : ℝ} (ht : DifferentiableAt ℝ γ.extend t) :
    ‖deriv (γ.map' hc).extend t‖ = ‖deriv f (γ.extend t)‖ * ‖deriv γ.extend t‖ := by
  have hd := (hf.2 _ (path_extend_mem hγ t)).hasDerivAt
  have hcomp := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t ht.hasDerivAt
  rw [path_map_extend hc, hcomp.deriv]
  simp [mul_comm]

private theorem mapsTo_connectedComponentIn {U V : Set ℂ} {f : ℂ → ℂ}
    (hc : ContinuousOn f U) (hm : MapsTo f U V) {z : ℂ} (hz : z ∈ U) :
    MapsTo f (connectedComponentIn U z) (connectedComponentIn V (f z)) := by
  have hs := connectedComponentIn_subset U z
  have hi := isPreconnected_connectedComponentIn.image f (hc.mono hs)
  exact fun w hw => hi.subset_connectedComponentIn
    ⟨z, mem_connectedComponentIn hz, rfl⟩ (image_subset_iff.mpr (hm.mono_left hs))
    ⟨w, hw, rfl⟩

theorem hyperbolicLength_contract : hyperbolicLength_contract_type := by
  intro U V f x y γ hf hm hU hV hp hγ hc
  refine ⟨piecewiseC1_map hf hp hγ hc, ?_⟩
  apply lintegral_mono_ae
  filter_upwards [piecewiseC1_ae_differentiable hp] with t ht
  have hz : γ.extend t ∈ U := path_extend_mem hγ t
  have hfC : ContinuousOn f U := fun w hw => (hf.2 w hw).continuousAt.continuousWithinAt
  have hd := hyperbolicDensity_contract (hU _ hz) (hV _ (hm hz))
    ⟨hf.1.connectedComponentIn, fun w hw => hf.2 w (connectedComponentIn_subset U _ hw)⟩
    (mapsTo_connectedComponentIn hfC hm hz)
  have hspeed := path_map_speed hf hγ hc ht
  rw [path_map_extend hc] at hspeed
  rw [path_map_extend hc, Function.comp_apply, hspeed, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

theorem hyperbolicDistance_contract : hyperbolicDistance_contract_type := by
  intro U V f x y hf hm hU hV
  change hyperbolicDistance V (f x) (f y) ≤
    ⨅ η : {η : Path x y // PiecewiseC1 η ∧ range η ⊆ U}, hyperbolicLength U η.val
  apply le_iInf
  rintro ⟨γ, hp, hγ⟩
  have hc : ContinuousOn f (range γ) := fun w hw =>
    (hf.2 w (hγ hw)).continuousAt.continuousWithinAt
  obtain ⟨hp', hle⟩ := hyperbolicLength_contract hf hm hU hV hp hγ hc
  have hγ' : range (γ.map' hc) ⊆ V := by
    rintro _ ⟨t, rfl⟩
    exact hm (hγ (mem_range_self t))
  have hdist : hyperbolicDistance V (f x) (f y) ≤ hyperbolicLength V (γ.map' hc) :=
    iInf_le (fun η : {η : Path (f x) (f y) // PiecewiseC1 η ∧ range η ⊆ V} =>
      hyperbolicLength V η.val) ⟨γ.map' hc, hp', hγ'⟩
  exact hdist.trans hle

theorem hyperbolicLength_cover : hyperbolicLength_cover_type := by
  intro U V p x y γ hp hUc hVc hU hs hγ hc
  have hf := plane_cover_holomorphic hp
  refine ⟨piecewiseC1_map hf hs hγ hc, ?_⟩
  apply lintegral_congr_ae
  filter_upwards [piecewiseC1_ae_differentiable hs] with t ht
  have hz : γ.extend t ∈ U := path_extend_mem hγ t
  have hzp := plane_cover_mapsTo hp hz
  have hcover : PlaneHolomorphicCover (connectedComponentIn U (γ.extend t))
      (connectedComponentIn V (p (γ.extend t))) p := by
    rwa [hUc.2.connectedComponentIn hz, hVc.2.connectedComponentIn hzp]
  have hd := hyperbolicDensity_pullback_cover hp.1 (hU _ hz) hcover
  have hspeed := path_map_speed hf hγ hc ht
  rw [path_map_extend hc] at hspeed
  rw [path_map_extend hc, Function.comp_apply, hspeed, ← mul_assoc, hd]

private theorem piecewiseC1_of_cover_lift {U V : Set ℂ} {p : ℂ → ℂ}
    {e w x y : ℂ} {γ : Path x y} {Γ : Path e w}
    (hp : PlaneHolomorphicCover U V p) (hΓ : range Γ ⊆ U)
    (he : ∀ t, p (Γ t) = γ t) (hs : PiecewiseC1 γ) : PiecewiseC1 Γ := by
  obtain ⟨n, ts, ht, h0, h1, hs⟩ := hs
  refine ⟨n, ts, ht, h0, h1, fun i => contDiffOn_of_locally_contDiffOn ?_⟩
  intro t _
  obtain ⟨W, Z, g, htW, hW, _, _, hpW, _, hl, _, hg⟩ :=
    hp.2.2.2 (Γ.extend t) (path_extend_mem hΓ t)
  have hext (s : ℝ) : p (Γ.extend s) = γ.extend s := he (projIcc 0 1 zero_le_one s)
  refine ⟨Γ.extend ⁻¹' W, hW.preimage Γ.continuous_extend, htW, ?_⟩
  have hmaps : MapsTo γ.extend (Icc (ts i.castSucc) (ts i.succ) ∩ Γ.extend ⁻¹' W) Z :=
    fun s hs => hext s ▸ hpW hs.2
  have hcont := holomorphic_contDiffOn_real ((Cover.plane_holomorphic_iff Z g).mp hg)
  exact (hcont.comp ((hs i).mono inter_subset_left) hmaps).congr fun s hs => by
    change Γ.extend s = g (γ.extend s)
    rw [← hext]
    exact (hl hs.2).symm

theorem hyperbolicPath_lift : hyperbolicPath_lift_type := by
  intro U V p e x y γ hp hUc hVc hU heU he hs hγ
  obtain ⟨hm, _, htop⟩ := hp.2.2.1
  let G : C(I, V) := ⟨fun t => ⟨γ t, hγ (mem_range_self t)⟩,
    γ.continuous.subtype_mk _⟩
  have heG : hm.restrict p U V ⟨e, heU⟩ = G 0 := Subtype.ext (by simpa [G] using he)
  obtain ⟨L, ⟨hL₀, hL⟩, huniq⟩ := Cover.path_lifting htop G ⟨e, heU⟩ heG
  let Γ : Path e (L 1 : ℂ) := {
    toFun := fun t => (L t : ℂ)
    continuous_toFun := continuous_subtype_val.comp L.continuous
    source' := congrArg Subtype.val hL₀
    target' := rfl }
  have hΓ : range Γ ⊆ U := by
    rintro _ ⟨t, rfl⟩
    exact (L t).property
  have hproj (t : I) : p (Γ t) = γ t :=
    congrArg Subtype.val (congrFun hL t)
  have hΓs := piecewiseC1_of_cover_lift hp hΓ hproj hs
  have hc : ContinuousOn p (range Γ) := fun w hw =>
    ((plane_cover_holomorphic hp).2 w (hΓ hw)).continuousAt.continuousWithinAt
  have hlen := (hyperbolicLength_cover hp hUc hVc hU hΓs hΓ hc).2
  have hend : p (L 1 : ℂ) = y := by simpa using hproj 1
  have hpath : (Γ.map' hc).cast he.symm hend.symm = γ := by
    ext t
    exact hproj t
  have hlenge : hyperbolicLength U Γ = hyperbolicLength V γ := by
    change Specs.YeChenExp.Geometry.hyperbolicLength U Γ =
      Specs.YeChenExp.Geometry.hyperbolicLength V γ
    rw [← hlen, ← hpath]
    change (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal
      (hyperbolicDensity V ((Γ.map' hc).extend t) * ‖deriv (Γ.map' hc).extend t‖)) = _
    rfl
  refine ⟨(L 1 : ℂ), Γ, hΓ, hproj, hΓs, hlenge, ?_⟩
  intro w' Γ' hΓ' hproj' t
  let L' : C(I, U) := ⟨fun s => ⟨Γ' s, hΓ' (mem_range_self s)⟩,
    Γ'.continuous.subtype_mk _⟩
  have hL' : L' = L := huniq L' ⟨Subtype.ext Γ'.source, funext fun s =>
    Subtype.ext (hproj' s)⟩
  exact congrArg (fun M : C(I, U) => (M t : ℂ)) hL'

private theorem disk_connected : IsConnected 𝔻 :=
  (convex_ball (0 : ℂ) 1).isConnected ⟨0, zero_mem_unitDisk⟩

open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private pair_symm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem disk_phi_pair {a : ℂ} (ha : a ∈ 𝔻) :
    BiholomorphicPair 𝔻 𝔻 (DiskPhi a) (DiskPhiInv a) :=
  D12Complex.DiskAutomorphisms.phi_biholomorphicPair a ha

private theorem disk_cover_at {V : Set ℂ} {p : ℂ → ℂ}
    (hp : PlaneHolomorphicCover 𝔻 V p) {a : ℂ} (ha : a ∈ 𝔻) :
    PointedDiskCover planeCharts V (p a) (p ∘ DiskPhiInv a) :=
  ⟨Cover.holomorphic_cover_comp Cover.plane_atlas Cover.plane_atlas Cover.plane_atlas
    (plane_cover_of_pair (pair_symm (disk_phi_pair ha))) hp, by simp [DiskPhiInv]⟩

private theorem unitDisk_hyperbolic (a : ℂ) (ha : a ∈ 𝔻) : IsHyperbolicComponent 𝔻 a := by
  use isOpen_unitDisk, DiskPhiInv a
  rw [disk_connected.2.connectedComponentIn ha]
  exact ⟨plane_cover_of_pair (pair_symm (disk_phi_pair ha)), by simp [DiskPhiInv]⟩

private theorem distance_le_length {U : Set ℂ} {x y : ℂ} {γ : Path x y}
    (hs : PiecewiseC1 γ) (hγ : range γ ⊆ U) :
    hyperbolicDistance U x y ≤ hyperbolicLength U γ :=
  iInf_le (fun η : {η : Path x y // PiecewiseC1 η ∧ range η ⊆ U} =>
    hyperbolicLength U η.val) ⟨γ, hs, hγ⟩

private theorem distance_lt_iff {U : Set ℂ} {x y : ℂ} {r : ℝ≥0∞} :
    hyperbolicDistance U x y < r ↔
      ∃ γ : Path x y, PiecewiseC1 γ ∧ range γ ⊆ U ∧ hyperbolicLength U γ < r := by
  change (⨅ η : {η : Path x y // PiecewiseC1 η ∧ range η ⊆ U},
    hyperbolicLength U η.val) < r ↔ _
  rw [iInf_lt_iff]
  exact ⟨fun ⟨⟨γ, hs, hγ⟩, h⟩ => ⟨γ, hs, hγ, h⟩,
    fun ⟨γ, hs, hγ, h⟩ => ⟨⟨γ, hs, hγ⟩, h⟩⟩

private theorem path_range_subset_component {U : Set ℂ} {x y : ℂ} {γ : Path x y}
    (hγ : range γ ⊆ U) : range γ ⊆ connectedComponentIn U x :=
  (isPreconnected_range γ.continuous).subset_connectedComponentIn
    ⟨0, γ.source⟩ hγ

private theorem density_eq_component {U : Set ℂ} {x z : ℂ}
    (hU : IsOpen U) (hz : z ∈ connectedComponentIn U x) :
    hyperbolicDensity (connectedComponentIn U x) z = hyperbolicDensity U z := by
  have hcomp := connectedComponentIn_eq hz
  have hins := isPreconnected_connectedComponentIn.connectedComponentIn hz
  classical
  by_cases h : ∃ p, PointedDiskCover planeCharts (connectedComponentIn U z) z p
  · obtain ⟨p, hp⟩ := h
    have hpc : PointedDiskCover planeCharts
        (connectedComponentIn (connectedComponentIn U x) z) z p := by
      rwa [hins, hcomp]
    exact (hyperbolicDensity_eq_of_pointed_cover hU.connectedComponentIn hpc).trans
      (hyperbolicDensity_eq_of_pointed_cover hU hp).symm
  · have hn₁ : ¬ ∃ p, IsOpen U ∧
          PointedDiskCover planeCharts (connectedComponentIn U z) z p :=
      fun ⟨p, _, hp⟩ => h ⟨p, hp⟩
    have hn₂ : ¬ ∃ p, IsOpen (connectedComponentIn U x) ∧
          PointedDiskCover planeCharts (connectedComponentIn (connectedComponentIn U x) z) z p :=
      fun ⟨p, _, hp⟩ => h ⟨p, by rwa [hins, hcomp] at hp⟩
    change Specs.YeChenExp.Geometry.hyperbolicDensity _ _ =
      Specs.YeChenExp.Geometry.hyperbolicDensity _ _
    unfold Specs.YeChenExp.Geometry.hyperbolicDensity Specs.YeChenExp.Geometry.coveringRadius
      Specs.YeChenExp.Geometry.pointedDiskCover
    rw [dite_eq_right hn₁, dite_eq_right hn₂]

private theorem path_length_eq_component {U : Set ℂ} {x y : ℂ} {γ : Path x y}
    (hU : IsOpen U) (hγ : range γ ⊆ U) :
    hyperbolicLength (connectedComponentIn U x) γ = hyperbolicLength U γ := by
  apply lintegral_congr
  intro t
  rw [show Specs.YeChenExp.Geometry.hyperbolicDensity (connectedComponentIn U x)
      (γ.extend t) = Specs.YeChenExp.Geometry.hyperbolicDensity U (γ.extend t) from
    density_eq_component hU (path_extend_mem (path_range_subset_component hγ) t)]

private theorem path_cast_piecewiseC1 {x y x' y' : ℂ} (γ : Path x y)
    (hx : x' = x) (hy : y' = y) (hs : PiecewiseC1 γ) : PiecewiseC1 (γ.cast hx hy) := by
  subst x' y'
  simpa using hs

theorem hyperbolicBall_image : hyperbolicBall_image_type := by
  intro U p x hU hp r
  let V := connectedComponentIn U x
  have hp' : PlaneHolomorphicCover 𝔻 V p := hp.1
  have hxV : x ∈ V := hp.2 ▸ plane_cover_mapsTo hp' zero_mem_unitDisk
  have hVc : IsConnected V := ⟨⟨x, hxV⟩, isPreconnected_connectedComponentIn⟩
  ext y
  change hyperbolicDistance U x y < r ↔ y ∈ p '' {z | hyperbolicDistance 𝔻 0 z < r}
  constructor
  · intro hy
    obtain ⟨γ, hs, hγ, hlen⟩ := distance_lt_iff.mp hy
    obtain ⟨w, Γ, hΓ, he, hΓs, hl, _⟩ :=
      hyperbolicPath_lift γ hp' disk_connected hVc unitDisk_hyperbolic
        zero_mem_unitDisk hp.2 hs (path_range_subset_component hγ)
    refine ⟨w, distance_lt_iff.mpr ⟨Γ, hΓs, hΓ, ?_⟩, ?_⟩
    · exact (hl.trans (path_length_eq_component hU hγ)).trans_lt hlen
    · simpa only [Path.target] using he 1
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨Γ, hs, hΓ, hlen⟩ := distance_lt_iff.mp hw
    have hc : ContinuousOn p (range Γ) := fun z hz =>
      ((plane_cover_holomorphic hp').2 z (hΓ hz)).continuousAt.continuousWithinAt
    obtain ⟨hs', hlen'⟩ :=
      hyperbolicLength_cover hp' disk_connected hVc unitDisk_hyperbolic hs hΓ hc
    let γ := (Γ.map' hc).cast hp.2.symm rfl
    have hγ : range γ ⊆ U := by
      rintro _ ⟨t, rfl⟩
      exact connectedComponentIn_subset U x (plane_cover_mapsTo hp' (hΓ (mem_range_self t)))
    refine distance_lt_iff.mpr ⟨γ, path_cast_piecewiseC1 _ _ _ hs', hγ, ?_⟩
    rw [← path_length_eq_component hU hγ]
    change hyperbolicLength V (Γ.map' hc) < r
    exact hlen'.trans_lt hlen

private theorem halfPlane_affine_pair {h b d : ℝ} (hd : d ≠ 0) :
    BiholomorphicPair D12Complex.upperHalfPlane {w : ℂ | 0 < (w.re - h) / d}
      (fun w => (⟨h, b⟩ : ℂ) - d * Complex.I * w)
      (fun w => (w - (⟨h, b⟩ : ℂ)) * Complex.I / d) := by
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  refine ⟨⟨isOpen_lt continuous_const Complex.continuous_im, fun w _ => by fun_prop⟩,
    ⟨isOpen_lt continuous_const (by fun_prop), fun w _ => by fun_prop⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw
    change 0 < w.im at hw
    change 0 < (((⟨h, b⟩ : ℂ) - d * Complex.I * w).re - h) / d
    have hre : ((⟨h, b⟩ : ℂ) - d * Complex.I * w).re - h = d * w.im := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre, mul_div_cancel_left₀ _ hd]
    exact hw
  · intro w hw
    change 0 < (w.re - h) / d at hw
    change 0 < (((w - (⟨h, b⟩ : ℂ)) * Complex.I) / d).im
    simpa [Complex.div_ofReal_im, Complex.mul_im, Complex.sub_re] using hw
  · intro w _
    change ((⟨h, b⟩ : ℂ) - d * Complex.I * w - ⟨h, b⟩) * Complex.I / d = w
    apply (div_eq_iff hdC).mpr
    linear_combination (- (d : ℂ) * w) * Complex.I_mul_I
  · intro w _
    change (⟨h, b⟩ : ℂ) - d * Complex.I * ((w - ⟨h, b⟩) * Complex.I / d) = w
    calc
      _ = (⟨h, b⟩ : ℂ) - (w - ⟨h, b⟩) * (Complex.I * Complex.I) := by
        field_simp
      _ = w := by rw [Complex.I_mul_I]; ring


private theorem cayleyInverse_hasDerivAt_zero :
    HasDerivAt cayleyInverse (2 * Complex.I) 0 := by
  have hnum : HasDerivAt (fun w : ℂ => Complex.I * (1 + w)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_add 1).const_mul Complex.I
  have hden : HasDerivAt (fun w : ℂ => 1 - w) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
  convert hnum.div hden (by simp) using 1 <;> first | rfl | ring

private theorem signed_halfPlane_disk_cover (h : ℝ) (z : ℂ) (hz : z.re ≠ h) :
    PointedDiskCover planeCharts
      (connectedComponentIn {w : ℂ | 0 < (w.re - h) / (z.re - h)} z) z
      (fun w => (⟨h, z.im⟩ : ℂ) - ((z.re - h : ℝ) : ℂ) * Complex.I * cayleyInverse w) := by
  let d := z.re - h
  let H : Set ℂ := {w | 0 < (w.re - h) / d}
  let F : ℂ → ℂ := fun w => (⟨h, z.im⟩ : ℂ) - d * Complex.I * w
  have hd : d ≠ 0 := sub_ne_zero.mpr hz
  have hA := halfPlane_affine_pair (h := h) (b := z.im) hd
  have hC : BiholomorphicPair (Metric.ball (0 : ℂ) 1) D12Complex.upperHalfPlane cayleyInverse cayley := by
    simpa only [D12Complex.HalfplaneAutomorphisms.unitDisk_eq_ball] using
      pair_symm D12Complex.ElementaryMaps.cayley_biholomorphicPair
  have hP := D12Complex.HalfplaneAutomorphisms.pair_comp hC hA
  have hH : IsOpen H := hA.2.1.1
  have hzc : z ∈ H := by change 0 < d / d; rw [div_self hd]; norm_num
  have himage : (F ∘ cayleyInverse) '' 𝔻 = H :=
    subset_antisymm (image_subset_iff.mpr hP.2.2.1) fun w hw =>
      ⟨_, hP.2.2.2.1 hw, hP.2.2.2.2.2 hw⟩
  have hHc : IsConnected H := himage ▸ disk_connected.image _ (fun w hw =>
    (hP.1.2 w hw).continuousAt.continuousWithinAt)
  have hz0 : (F ∘ cayleyInverse) 0 = z := by
    have hi : cayleyInverse 0 = Complex.I := by simp [cayleyInverse]
    rw [Function.comp_apply, hi]
    apply Complex.ext
    · simp [F, mul_assoc, Complex.I_mul_I, d]
    · simp [F, mul_assoc, Complex.I_mul_I]
  change PointedDiskCover planeCharts (connectedComponentIn H z) z (F ∘ cayleyInverse)
  rw [hHc.2.connectedComponentIn hzc]
  exact ⟨plane_cover_of_pair hP, hz0⟩

private theorem halfPlane_density_signed (h : ℝ) (z : ℂ) (hz : z.re ≠ h) :
    hyperbolicDensity {w : ℂ | 0 < (w.re - h) / (z.re - h)} z =
      1 / |z.re - h| := by
  let d := z.re - h
  let H : Set ℂ := {w | 0 < (w.re - h) / d}
  let F : ℂ → ℂ := fun w => (⟨h, z.im⟩ : ℂ) - d * Complex.I * w
  have hd : d ≠ 0 := sub_ne_zero.mpr hz
  have hH : IsOpen H := isOpen_lt continuous_const (by fun_prop)
  have hp : PointedDiskCover planeCharts (connectedComponentIn H z) z (F ∘ cayleyInverse) :=
    signed_halfPlane_disk_cover h z hz
  have hFd : HasDerivAt F (-(d : ℂ) * Complex.I) (cayleyInverse 0) := by
    simpa [F, neg_mul, sub_eq_add_neg, mul_assoc] using
      (((hasDerivAt_id (cayleyInverse 0)).const_mul (-(d : ℂ) * Complex.I)).const_add
        (⟨h, z.im⟩ : ℂ))
  have hPnorm : ‖deriv (F ∘ cayleyInverse) 0‖ = 2 * |d| := by
    rw [(hFd.comp 0 cayleyInverse_hasDerivAt_zero).deriv]
    simp [mul_comm]
  change hyperbolicDensity H z = 1 / |d|
  have hh := hyperbolicDensity_eq_of_pointed_cover hH hp
  rw [hPnorm] at hh
  exact hh.trans (by field_simp)

theorem hyperbolicDensity_halfPlane : hyperbolicDensity_halfPlane_type := by
  intro h
  constructor
  · intro z hz
    have he : {w : ℂ | 0 < (w.re - h) / (z.re - h)} = {w : ℂ | w.re < h} := by
      ext w
      change 0 < (w.re - h) / (z.re - h) ↔ w.re < h
      rw [lt_div_iff_of_neg (sub_neg.mpr hz), zero_mul, sub_lt_zero]
    simpa only [he, abs_of_neg (sub_neg.mpr hz), neg_sub] using
      halfPlane_density_signed h z hz.ne
  · intro z hz
    have he : {w : ℂ | 0 < (w.re - h) / (z.re - h)} = {w : ℂ | h < w.re} := by
      ext w
      change 0 < (w.re - h) / (z.re - h) ↔ h < w.re
      rw [lt_div_iff₀ (sub_pos.mpr hz), zero_mul, sub_pos]
    simpa only [he, abs_of_pos (sub_pos.mpr hz)] using halfPlane_density_signed h z hz.ne'

private theorem leftHalfPlane_hyperbolic (h : ℝ) {z : ℂ} (hz : z.re < h) :
    IsHyperbolicComponent {w : ℂ | w.re < h} z := by
  let V : Set ℂ := {w | w.re < h}
  have ho : IsOpen V := isOpen_lt Complex.continuous_re continuous_const
  have hconv : Convex ℝ V := convex_halfSpace_lt Complex.reLm.isLinear h
  let : ContractibleSpace V := hconv.contractibleSpace ⟨z, hz⟩
  have hne : V ≠ univ := by
    intro he
    have hm : (h : ℂ) ∈ V := he.symm ▸ mem_univ _
    simp [V] at hm
  have hr := isRiemannComponent_of_domain ho (inferInstance : SimplyConnectedSpace V) hne hz
  obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair hr
  exact ⟨ho, _, plane_cover_of_pair hp, h0⟩

theorem hyperbolicDensity_puncturedDisk : hyperbolicDensity_puncturedDisk_type := by
  intro R z hz hzR
  let V : Set ℂ := {w | 0 < ‖w‖ ∧ ‖w‖ < R}
  let H : Set ℂ := {w | w.re < Real.log R}
  have hR : 0 < R := hz.trans hzR
  have hoV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hoH : IsOpen H := isOpen_lt Complex.continuous_re continuous_const
  have he : Complex.exp ⁻¹' V = H := by
    ext w
    change (0 < ‖w.exp‖ ∧ ‖w.exp‖ < R) ↔ w.re < Real.log R
    rw [Complex.norm_exp, ← Real.exp_log hR, Real.exp_lt_exp]
    simp [Real.exp_pos]
  have hh (w : ℂ) (hw : w ∈ V) : w.log ∈ H := by
    change w.log.re < Real.log R
    rw [Complex.log_re]
    exact Real.strictMonoOn_log hw.1 hR hw.2
  have hzH := hh z ⟨hz, hzR⟩
  have hm : MapsTo Complex.exp H V := by
    rw [← he]
    exact fun _ hw => hw
  have hsurj : Function.Surjective (hm.restrict Complex.exp H V) := by
    intro w
    exact ⟨⟨w.val.log, hh _ w.property⟩,
      Subtype.ext (Complex.exp_log (norm_pos_iff.mp w.property.1))⟩
  have htop : IsCoveringMap (hm.restrict Complex.exp H V) := by
    subst H
    let M : IsCoveringMapOn Complex.exp V :=
      Complex.isCoveringMapOn_exp.mono (fun w hw => by simpa using norm_pos_iff.mp hw.1)
    obtain he' := M.isCoveringMap_restrictPreimage
    revert hm hsurj hoH hzH hh
    rw [← he]
    intros
    exact he'
  have hp : PlaneHolomorphicCover H V Complex.exp :=
    Cover.plane_cover_of_noncritical hoV
      ⟨⟨hoH, fun w _ => Complex.differentiable_exp w⟩,
        fun w _ => by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero w⟩ hm hsurj htop
  have hHc : IsConnected H := (convex_halfSpace_lt Complex.reLm.isLinear _).isConnected
    ⟨z.log, hzH⟩
  have hVc : IsConnected V := by
    have himage : Complex.exp '' H = V :=
      subset_antisymm (image_subset_iff.mpr hm) fun w hw => by
        obtain ⟨u, hu⟩ := hsurj ⟨w, hw⟩
        exact ⟨u.val, u.property, congrArg Subtype.val hu⟩
    exact himage ▸ hHc.image _ Complex.continuous_exp.continuousOn
  have hzexp : z.log.exp = z := Complex.exp_log (norm_pos_iff.mp hz)
  have hpc : PlaneHolomorphicCover (connectedComponentIn H z.log)
      (connectedComponentIn V z.log.exp) Complex.exp := by
    rw [hHc.2.connectedComponentIn hzH, hVc.2.connectedComponentIn (hm hzH)]
    exact hp
  have hd := hyperbolicDensity_pullback_cover hoV (leftHalfPlane_hyperbolic _ hzH) hpc
  rw [Complex.deriv_exp, hzexp] at hd
  have hHρ := (hyperbolicDensity_halfPlane (Real.log R)).1 z.log hzH
  have hl : Real.log R - z.log.re = Real.log (R / ‖z‖) := by
    rw [Complex.log_re, Real.log_div hR.ne' hz.ne']
  change hyperbolicDensity V z = _
  change hyperbolicDensity V z * ‖z‖ =
    Specs.YeChenExp.Geometry.hyperbolicDensity {w : ℂ | w.re < Real.log R} z.log at hd
  rw [hHρ, hl] at hd
  exact ((eq_div_iff hz.ne').mpr hd).trans (by rw [div_div, mul_comm])

private theorem density_disk {z : ℂ} (hz : z ∈ 𝔻) :
    hyperbolicDensity 𝔻 z = 2 / (1 - ‖z‖ ^ 2) := by
  have hι : BiholomorphicPair 𝔻 𝔻 id id :=
    ⟨⟨isOpen_unitDisk, fun _ _ => differentiableAt_id⟩,
      ⟨isOpen_unitDisk, fun _ _ => differentiableAt_id⟩,
      mapsTo_id _, mapsTo_id _, leftInvOn_id _, leftInvOn_id _⟩
  have hi : PlaneHolomorphicCover 𝔻 (connectedComponentIn 𝔻 z) id := by
    rw [disk_connected.2.connectedComponentIn hz]
    exact plane_cover_of_pair hι
  have hd := hyperbolicDensity_pullback_disk isOpen_unitDisk hi hz (unitDisk_hyperbolic z hz)
  simpa using hd

private def diskRadialPotential (s : ℝ) : ℝ := Real.log (1 + s) - Real.log (1 - s)

private theorem diskRadialPotential_deriv {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt diskRadialPotential (2 / (1 - s ^ 2)) s := by
  have hplus : 0 < 1 + s := by linarith [hs.1]
  have hminus : 0 < 1 - s := by linarith [hs.2]
  have ha := ((hasDerivAt_id s).const_add 1).log hplus.ne'
  have hb := ((hasDerivAt_id s).const_sub 1).log hminus.ne'
  convert ha.sub hb using 1
  · rfl
  · simp only [id_eq]
    have hsq : 1 - s ^ 2 ≠ 0 := by nlinarith [mul_pos hplus hminus]
    field_simp
    ring

private theorem diskRadialPotential_eq {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    diskRadialPotential s = 2 * Real.artanh s := by
  have hplus : 0 < 1 + s := by linarith [hs.1]
  have hminus : 0 < 1 - s := by linarith [hs.2]
  rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self hs), Real.log_div hplus.ne' hminus.ne']
  unfold diskRadialPotential
  ring

@[simp] private theorem diskRadialPotential_zero : diskRadialPotential 0 = 0 := by
  simp [diskRadialPotential]

private theorem one_piece_path {x y : ℂ} {γ : Path x y}
    (hγ : ContDiffOn ℝ 1 γ.extend (Icc (0 : ℝ) 1)) : PiecewiseC1 γ := by
  refine ⟨1, fun i => i.val,  ?_, by norm_num, by norm_num, ?_⟩
  · intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact Nat.cast_lt.mpr hij
  · intro i
    fin_cases i
    norm_num
    exact hγ

private theorem disk_radial_upper {z : ℂ} (hz : z ∈ 𝔻) :
    hyperbolicDistance 𝔻 0 z ≤ ENNReal.ofReal (diskRadialPotential ‖z‖) := by
  let γ := Path.segment (0 : ℂ) z
  have hγ : range γ ⊆ 𝔻 := by
    rw [Path.range_segment]
    exact (convex_ball (0 : ℂ) 1).segment_subset zero_mem_unitDisk hz
  have hr : ‖z‖ < 1 := by simpa [unitDisk, Specs.YeChenExp.Base.unitDisk,
    Specs.YeChenExp.Base.disk] using hz
  have hline : EqOn γ.extend (fun t : ℝ => t • z) (Icc (0 : ℝ) 1) := by
    intro t ht
    simpa [γ, AffineMap.lineMap_apply_module] using Path.eqOn_extend_segment 0 z ht
  have hγs : PiecewiseC1 γ := one_piece_path
    ((show ContDiff ℝ 1 fun t : ℝ => t • z by fun_prop).contDiffOn.congr hline)
  have hwithin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t * ‖z‖ ∈ Ioo (-1 : ℝ) 1 := by
    have hlo : 0 ≤ t * ‖z‖ := mul_nonneg ht.1 (norm_nonneg _)
    have hup := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
    exact ⟨by linarith, by linarith⟩
  let B (t : ℝ) := 2 / (1 - (t * ‖z‖) ^ 2) * ‖z‖
  have hBcont : ContinuousOn B (Icc (0 : ℝ) 1) := by
    unfold B
    refine (continuousOn_const.div (by fun_prop) (fun t ht => ?_)).mul continuousOn_const
    have hh := hwithin t ht
    have hlo := hh.1
    have hup := hh.2
    nlinarith [mul_pos (show 0 < 1 + t * ‖z‖ by linarith)
      (show 0 < 1 - t * ‖z‖ by linarith)]
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun v : ℝ => diskRadialPotential (v * ‖z‖)) (B t) t := by
    change HasDerivAt (diskRadialPotential ∘ fun v : ℝ => v * ‖z‖) (B t) t
    have hi : HasDerivAt (fun v : ℝ => v * ‖z‖) ‖z‖ t := by
      simpa using (hasDerivAt_id t).mul_const ‖z‖
    exact (diskRadialPotential_deriv (hwithin t ht)).comp t hi
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => hD t (Ioo_subset_Icc_self ht))
    (hBcont.intervalIntegrable_of_Icc zero_le_one)
  simp only [one_mul, zero_mul, diskRadialPotential_zero, sub_zero] at hi
  refine (distance_le_length hγs hγ).trans_eq ?_
  change (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal
    (hyperbolicDensity 𝔻 (γ.extend t) * ‖deriv γ.extend t‖)) = _
  rw [← restrict_Ioo_eq_restrict_Icc]
  calc
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (B t) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have he : (γ.extend : ℝ → ℂ) =ᶠ[𝓝 t] fun v : ℝ => v • z :=
        (show ∀ᶠ v in 𝓝 t, v ∈ Icc (0 : ℝ) 1 from Icc_mem_nhds ht.1 ht.2).mono hline
      have hd : deriv γ.extend t = z := by
        rw [he.deriv_eq]
        simpa using (((hasDerivAt_id t).smul_const z).deriv)
      rw [density_disk (path_extend_mem hγ t), hline (Ioo_subset_Icc_self ht), hd,
        norm_smul, Real.norm_of_nonneg ht.1.le]
    _ = ENNReal.ofReal (diskRadialPotential ‖z‖) := by
      rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal,
        ← intervalIntegral.integral_of_le zero_le_one, hi]
      · exact (hBcont.intervalIntegrable_of_Icc zero_le_one).1
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hh := hwithin t ⟨ht.1.le, ht.2⟩
        have hp := mul_pos (show 0 < 1 + t * ‖z‖ by linarith [hh.1])
          (show 0 < 1 - t * ‖z‖ by linarith [hh.2])
        exact mul_nonneg (div_nonneg (by norm_num) (by nlinarith)) (norm_nonneg _)

private theorem partition_displacement_le {n : ℕ} {ts : Fin (n + 1) → ℝ}
    (ht : StrictMono ts) {F : ℝ → ℝ} {B : ℝ → ℝ≥0∞}
    (hF : ∀ i : Fin n, ContDiffOn ℝ 1 F (Icc (ts i.castSucc) (ts i.succ)))
    (hB : ∀ i : Fin n, ∀ t ∈ Ioo (ts i.castSucc) (ts i.succ), ‖deriv F t‖ₑ ≤ B t) :
    ENNReal.ofReal (F (ts (Fin.last n)) - F (ts 0)) ≤ ∫⁻ t in Icc (ts 0) (ts (Fin.last n)), B t := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  have hstep (i : Fin n) :
      ENNReal.ofReal (F (ts i.succ) - F (ts i.castSucc)) ≤
        ∫⁻ t in Ioc (ts i.castSucc) (ts i.succ), B t := by
    have hle : ts i.castSucc ≤ ts i.succ := (ht (Fin.castSucc_lt_succ (i := i))).le
    calc
      _ ≤ ‖F (ts i.succ) - F (ts i.castSucc)‖ₑ := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ ≤ _ := by
        apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (hF i) hle).trans
        rw [← restrict_Ioo_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Ioc]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hB i t ht
  have hprefix (i : Fin (n + 1)) :
      ENNReal.ofReal (F (ts i) - F (ts 0)) ≤ ∫⁻ t in Ioc (ts 0) (ts i), B t := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have ha := ht.monotone (Fin.zero_le i.castSucc)
      have hb := ht.monotone (Fin.castSucc_lt_succ (i := i)).le
      rw [← Ioc_union_Ioc_eq_Ioc ha hb, lintegral_union measurableSet_Ioc
        (Ioc_disjoint_Ioc_of_le le_rfl)]
      calc
        _ = ENNReal.ofReal ((F (ts i.castSucc) - F (ts 0)) +
            (F (ts i.succ) - F (ts i.castSucc))) := by congr 1; ring
        _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add ih (hstep i))
  exact hprefix (Fin.last n)

private theorem diskRadialPotential_contDiffOn :
    ContDiffOn ℝ 1 diskRadialPotential (Ioo (-1 : ℝ) 1) := by
  intro s hs
  have hp : 1 + s ≠ 0 := by linarith [hs.1]
  have hm : 1 - s ≠ 0 := by linarith [hs.2]
  have h₁ := (Real.contDiffAt_log (n := 1)).mpr hp
  have h₂ := (Real.contDiffAt_log (n := 1)).mpr hm
  exact ((h₁.comp s (by fun_prop : ContDiffAt ℝ 1 (fun s : ℝ => 1 + s) s)).sub
    (h₂.comp s (by fun_prop : ContDiffAt ℝ 1 (fun s : ℝ => 1 - s) s))).contDiffWithinAt

private theorem disk_radial_lower {z : ℂ} {γ : Path 0 z} (hγ : range γ ⊆ 𝔻)
    (hs : PiecewiseC1 γ) :
    ENNReal.ofReal (diskRadialPotential ‖z‖) ≤ hyperbolicLength 𝔻 γ := by
  by_cases hz : z = 0
  · simp [hz]
  -- Project onto the radius through z to use a smooth primitive even at zero.
  let c := star z / (‖z‖ : ℂ)
  let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ)
  have hce : ‖c‖ = 1 := by simp [c, norm_ne_zero_iff.mpr hz]
  have hL (w : ℂ) : |L w| ≤ ‖w‖ := by
    change |(c * w).re| ≤ ‖w‖
    simpa [norm_mul, hce] using Complex.abs_re_le_norm (c * w)
  have hLz : L z = ‖z‖ := by
    change (c * z).re = _
    have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hcz : c * z = (‖z‖ : ℂ) := by
      dsimp [c]
      rw [div_mul_eq_mul_div, Complex.conj_mul']
      field_simp
    simp [hcz]
  let F (t : ℝ) := diskRadialPotential (L (γ.extend t))
  have hR (t : ℝ) : ‖γ.extend t‖ < 1 := by
    have ht := path_extend_mem hγ t
    simpa [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk] using ht
  have hP (t : ℝ) : L (γ.extend t) ∈ Ioo (-1 : ℝ) 1 :=
    abs_lt.mp ((hL _).trans_lt (hR t))
  obtain ⟨n, ts, ht, h0, h1, hs⟩ := hs
  have hFp (i : Fin n) : ContDiffOn ℝ 1 F (Icc (ts i.castSucc) (ts i.succ)) :=
    diskRadialPotential_contDiffOn.comp (L.contDiff.contDiffOn.comp (hs i) (mapsTo_univ _ _))
      (fun t _ => hP t)
  let B (t : ℝ) := ENNReal.ofReal (hyperbolicDensity 𝔻 (γ.extend t) * ‖deriv γ.extend t‖)
  have hspeed (i : Fin n) (t : ℝ) (hti : t ∈ Ioo (ts i.castSucc) (ts i.succ)) :
      ‖deriv F t‖ₑ ≤ B t := by
    have hdiff := ((hs i).differentiableOn (by norm_num) t
      (Ioo_subset_Icc_self hti)).differentiableAt (Icc_mem_nhds hti.1 hti.2)
    have hdL := L.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
    have hdF := (diskRadialPotential_deriv (hP t)).comp t hdL
    have he : deriv F t = (2 / (1 - L (γ.extend t) ^ 2)) * L (deriv γ.extend t) := hdF.deriv
    dsimp only [B]
    rw [← ofReal_norm, he, density_disk (path_extend_mem hγ t), norm_mul, Real.norm_eq_abs]
    apply ENNReal.ofReal_le_ofReal
    have hden : 0 < 1 - L (γ.extend t) ^ 2 := by
      nlinarith [mul_pos (show 0 < 1 + L (γ.extend t) by linarith [(hP t).1])
        (show 0 < 1 - L (γ.extend t) by linarith [(hP t).2])]
    have hden' : 0 < 1 - ‖γ.extend t‖ ^ 2 := by
      nlinarith [mul_pos (show 0 < 1 + ‖γ.extend t‖ by positivity)
        (show 0 < 1 - ‖γ.extend t‖ by linarith [hR t])]
    have hsq : L (γ.extend t) ^ 2 ≤ ‖γ.extend t‖ ^ 2 := by
      simpa [Real.norm_eq_abs] using (sq_le_sq.mpr (by simpa using hL (γ.extend t))
        : L (γ.extend t) ^ 2 ≤ ‖γ.extend t‖ ^ 2)
    rw [abs_of_nonneg (div_nonneg (by norm_num) hden.le), Real.norm_eq_abs]
    exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hden' (by linarith))
      (hL _) (abs_nonneg _) (by positivity)
  have h := partition_displacement_le ht hFp hspeed
  rw [h0, h1] at h
  change _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, B t
  simpa [F, γ.extend_zero, γ.extend_one, hLz] using h

theorem hyperbolicDistance_unitDisk : hyperbolicDistance_unitDisk_type := by
  intro a z ha hz
  have hp := disk_phi_pair ha
  have hza := hp.2.2.1 hz
  have ha₀ : DiskPhi a a = 0 := by simp [DiskPhi]
  have hc := hyperbolicDistance_contract hp.1 hp.2.2.1 unitDisk_hyperbolic unitDisk_hyperbolic
    (x := a) (y := z)
  have hd := hyperbolicDistance_contract hp.2.1 hp.2.2.2.1 unitDisk_hyperbolic unitDisk_hyperbolic
    (x := DiskPhi a a) (y := DiskPhi a z)
  rw [hp.2.2.2.2.1 ha, hp.2.2.2.2.1 hz, ha₀] at hd
  rw [ha₀] at hc
  refine (le_antisymm hd hc).trans ?_
  have hnorm : ‖DiskPhi a z‖ < 1 := by
    simpa [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk] using hza
  rw [← diskRadialPotential_eq ⟨by linarith [norm_nonneg (DiskPhi a z)], hnorm⟩]
  apply le_antisymm (disk_radial_upper hza)
  change ENNReal.ofReal _ ≤ ⨅ η : {η : Path 0 (DiskPhi a z) //
    PiecewiseC1 η ∧ range η ⊆ 𝔻}, hyperbolicLength 𝔻 η.val
  exact le_iInf fun ⟨γ, hs, hγ⟩ => disk_radial_lower hγ hs

private theorem distance_lt_top_mem_component {U : Set ℂ} {x y : ℂ}
    (h : hyperbolicDistance U x y < ⊤) : y ∈ connectedComponentIn U x := by
  obtain ⟨γ, _, hγ, _⟩ := distance_lt_iff.mp h
  exact path_range_subset_component hγ ⟨1, γ.target⟩

private theorem tanh_half_mem (r : ℝ) : Real.tanh (r / 2) ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.mp (Real.abs_tanh_lt_one (r / 2))

private theorem disk_distance_zero_value {z : ℂ} (hz : z ∈ 𝔻) :
    hyperbolicDistance 𝔻 0 z = ENNReal.ofReal (2 * Real.artanh ‖z‖) := by
  simpa [DiskPhi] using hyperbolicDistance_unitDisk zero_mem_unitDisk hz

private theorem disk_norm_lt_one {z : ℂ} (hz : z ∈ 𝔻) : ‖z‖ < 1 := by
  simpa [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk] using hz

private theorem disk_distance_lt_real_iff {z : ℂ} {r : ℝ} :
    hyperbolicDistance 𝔻 0 z < ENNReal.ofReal r ↔ ‖z‖ < Real.tanh (r / 2) := by
  have hz' (hz : z ∈ 𝔻) : ‖z‖ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [norm_nonneg z], disk_norm_lt_one hz⟩
  have hm (hz : z ∈ 𝔻) :
      hyperbolicDistance 𝔻 0 z < ENNReal.ofReal r ↔ ‖z‖ < Real.tanh (r / 2) := by
    rw [disk_distance_zero_value hz, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (mul_nonneg (by norm_num) (Real.artanh_nonneg (norm_nonneg _))),
      ← Real.artanh_lt_artanh_iff (hz' hz) (tanh_half_mem r), Real.artanh_tanh]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    exact (hm (connectedComponentIn_subset _ _
      (distance_lt_top_mem_component (h.trans ENNReal.ofReal_lt_top)))).mp h
  · intro h
    exact (hm (by simpa [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk]
      using h.trans (Real.tanh_lt_one (r / 2)))).mpr h

private theorem disk_distance_le_real_iff {z : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    hyperbolicDistance 𝔻 0 z ≤ ENNReal.ofReal r ↔ ‖z‖ ≤ Real.tanh (r / 2) := by
  have hm (hz : z ∈ 𝔻) :
      hyperbolicDistance 𝔻 0 z ≤ ENNReal.ofReal r ↔ ‖z‖ ≤ Real.tanh (r / 2) := by
    rw [disk_distance_zero_value hz, ENNReal.ofReal_le_ofReal_iff hr,
      ← Real.artanh_le_artanh_iff ⟨by linarith [norm_nonneg z], disk_norm_lt_one hz⟩
        (tanh_half_mem r), Real.artanh_tanh]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    exact (hm (connectedComponentIn_subset _ _
      (distance_lt_top_mem_component (h.trans_lt ENNReal.ofReal_lt_top)))).mp h
  · intro h
    exact (hm (by simpa [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk]
      using h.trans_lt (Real.tanh_lt_one (r / 2)))).mpr h

private theorem disk_distance_zero_mono {u v : ℂ} (hu : u ∈ 𝔻) (hv : v ∈ 𝔻)
    (hle : ‖u‖ ≤ ‖v‖) : hyperbolicDistance 𝔻 0 u ≤ hyperbolicDistance 𝔻 0 v := by
  rw [disk_distance_zero_value hu, disk_distance_zero_value hv]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((Real.artanh_le_artanh_iff ⟨by linarith [norm_nonneg u], disk_norm_lt_one hu⟩
      ⟨by linarith [norm_nonneg v], disk_norm_lt_one hv⟩).mpr hle) (by norm_num))

private theorem disk_closedBall_image {U : Set ℂ} {p : ℂ → ℂ} {x : ℂ} {r : ℝ≥0∞}
    (hU : IsOpen U) (hp : PointedDiskCover planeCharts (connectedComponentIn U x) x p)
    (hr : r < ⊤) :
    {y | hyperbolicDistance U x y ≤ r} = p '' {w | hyperbolicDistance 𝔻 0 w ≤ r} := by
  have hball (s : ℝ≥0∞) (y : ℂ) :
      hyperbolicDistance U x y < s ↔ ∃ w, hyperbolicDistance 𝔻 0 w < s ∧ p w = y := by
    change y ∈ Specs.YeChenExp.Geometry.hyperbolicBall U x s ↔ _
    rw [hyperbolicBall_image hU hp]
    rfl
  obtain ⟨R, hrR, hR⟩ := exists_between hr
  let K := Metric.closedBall (0 : ℂ) (Real.tanh (R.toReal / 2))
  have hK : ∀ w, w ∈ K ↔ hyperbolicDistance 𝔻 0 w ≤ R := by
    intro w
    conv_rhs => rw [← ENNReal.ofReal_toReal hR.ne]
    rw [disk_distance_le_real_iff ENNReal.toReal_nonneg]
    simp [K, Metric.mem_closedBall]
  have hKD : K ⊆ 𝔻 := fun w hw =>
    connectedComponentIn_subset _ _ (distance_lt_top_mem_component ((hK w).mp hw |>.trans_lt hR))
  ext y
  constructor
  · intro hy
    change hyperbolicDistance U x y ≤ r at hy
    have hpc : ContinuousOn p K := fun w hw =>
      ((plane_cover_holomorphic hp.1).2 w (hKD hw)).continuousAt.continuousWithinAt
    have heK : IsCompact (K ∩ p ⁻¹' {y}) :=
      (isCompact_closedBall _ _).of_isClosed_subset
        (hpc.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton)
        inter_subset_left
    obtain ⟨w, hw, hwy⟩ := (hball R y).mp (hy.trans_lt hrR)
    obtain ⟨u, hu, humin⟩ := heK.exists_isMinOn
      ⟨w, (hK w).mpr hw.le, hwy⟩ continuous_norm.continuousOn
    refine ⟨u, ?_, hu.2⟩
    change hyperbolicDistance 𝔻 0 u ≤ r
    by_contra! hu'
    obtain ⟨s, hrs, hsu⟩ := exists_between hu'
    obtain ⟨v, hv, hvy⟩ := (hball s y).mp (hy.trans_lt hrs)
    have hvK : v ∈ K := (hK v).mpr (hv.le.trans (hsu.le.trans ((hK u).mp hu.1)))
    exact (not_lt_of_ge (disk_distance_zero_mono (hKD hu.1) (hKD hvK)
      (humin ⟨hvK, hvy⟩))) (hv.trans hsu)
  · rintro ⟨w, hw, rfl⟩
    change hyperbolicDistance U x (p w) ≤ r
    by_contra! h
    exact (lt_irrefl _) ((hball _ _).mpr ⟨w, hw.trans_lt h, rfl⟩)

theorem hyperbolicClosedBall_compact : hyperbolicClosedBall_compact_type := by
  intro U x hx r hr
  obtain ⟨hU, p, hp⟩ := hx
  have he := disk_closedBall_image hU hp hr
  have hK : {w | hyperbolicDistance 𝔻 0 w ≤ r} =
      Metric.closedBall (0 : ℂ) (Real.tanh (r.toReal / 2)) := by
    ext w
    change hyperbolicDistance 𝔻 0 w ≤ r ↔ _
    conv_lhs => rw [← ENNReal.ofReal_toReal hr.ne]
    rw [disk_distance_le_real_iff ENNReal.toReal_nonneg]
    simp [Metric.mem_closedBall]
  have hKD : Metric.closedBall (0 : ℂ) (Real.tanh (r.toReal / 2)) ⊆ 𝔻 := by
    rw [← hK]
    exact fun w hw => connectedComponentIn_subset _ _
      (distance_lt_top_mem_component (hw.trans_lt hr))
  rw [he, hK]
  exact ⟨(isCompact_closedBall _ _).image_of_continuousOn (fun w hw =>
    ((plane_cover_holomorphic hp.1).2 w (hKD hw)).continuousAt.continuousWithinAt),
    image_subset_iff.mpr ((plane_cover_mapsTo hp.1).mono_left hKD)⟩

private theorem isHyperbolicComponent_of_mem {U : Set ℂ} {x y : ℂ}
    (hx : IsHyperbolicComponent U x) (hy : y ∈ connectedComponentIn U x) :
    IsHyperbolicComponent U y := by
  obtain ⟨hU, p, hp⟩ := hx
  obtain ⟨hm, hsurj, _⟩ := hp.1.2.2.1
  obtain ⟨w, hw⟩ := hsurj ⟨y, hy⟩
  have he : p w = y := congrArg Subtype.val hw
  refine ⟨hU, p ∘ DiskPhiInv w, ?_⟩
  rw [← connectedComponentIn_eq hy, ← he]
  exact disk_cover_at hp.1 w.property

theorem hyperbolic_complete : hyperbolic_complete_type := by
  intro U x hx u hu hc
  obtain ⟨N, hN⟩ := hc 1 one_pos
  have hcomp := hyperbolicClosedBall_compact (isHyperbolicComponent_of_mem hx (hu N))
    ENNReal.one_lt_top
  obtain ⟨y, hy, φ, hφ, hlim⟩ := hcomp.1.tendsto_subseq'
    (x := u) ((eventually_atTop.mpr ⟨N, fun n hn => (hN N le_rfl n hn).le⟩).frequently)
  refine ⟨y, ?_, ENNReal.tendsto_nhds_zero.mpr ?_⟩
  · rw [connectedComponentIn_eq (hu N)]
    exact hcomp.2 hy
  · intro ε hε
    by_cases ht : ε = ⊤
    · simp [ht]
    obtain ⟨M, hM⟩ := hc ε hε
    refine eventually_atTop.mpr ⟨M, fun n hn => ?_⟩
    have hclosed := (hyperbolicClosedBall_compact (isHyperbolicComponent_of_mem hx (hu n))
      (lt_top_iff_ne_top.mpr ht)).1.isClosed
    exact hclosed.mem_of_tendsto hlim ((hφ.tendsto_atTop.eventually (eventually_ge_atTop M)).mono
      fun k hk => (hM n hn (φ k) hk).le)

private theorem cayley_ball_criterion {s : ℝ} (hs : 0 ≤ s) {w : ℂ}
    (hw : w ∈ D12Complex.upperHalfPlane) :
    ‖cayley w‖ < Real.tanh (s / 2) ↔
      ‖w - (Real.cosh s : ℂ) * Complex.I‖ < Real.sinh s := by
  let q := Real.tanh (s / 2)
  have hq₀ : 0 ≤ q := by
    dsimp [q]
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le
  have hq₁ : 0 < 1 - q ^ 2 := sub_pos.mpr (Real.tanh_sq_lt_one _)
  have hC : (1 - q ^ 2) * Real.cosh s = 1 + q ^ 2 := by
    have hcs : Real.cosh s = Real.cosh (s / 2) ^ 2 + Real.sinh (s / 2) ^ 2 := by
      rw [← Real.cosh_two_mul, show 2 * (s / 2) = s by ring]
    have hc := Real.cosh_sq_sub_sinh_sq (s / 2)
    rw [hcs]
    dsimp [q]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination hc
  have hS : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs
  have halg :
      Complex.normSq (w - Complex.I) - q ^ 2 * Complex.normSq (w + Complex.I) =
        (1 - q ^ 2) *
          (Complex.normSq (w - (Real.cosh s : ℂ) * Complex.I) - Real.sinh s ^ 2) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination 2 * w.im * hC - (1 - q ^ 2) * Real.cosh_sq_sub_sinh_sq s
  change ‖cayley w‖ < q ↔ _
  rw [cayley, norm_div, div_lt_iff₀
    (norm_pos_iff.mpr (D12Complex.ElementaryMaps.cayley_denominator hw))]
  rw [← sq_lt_sq₀ (norm_nonneg (w - Complex.I)) (mul_nonneg hq₀ (norm_nonneg _)),
    mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← sq_lt_sq₀ (norm_nonneg (w - (Real.cosh s : ℂ) * Complex.I)) hS,
    ← Complex.normSq_eq_norm_sq]
  calc
    _ ↔ Complex.normSq (w - Complex.I) - q ^ 2 * Complex.normSq (w + Complex.I) < 0 :=
      sub_neg.symm
    _ ↔ (1 - q ^ 2) *
        (Complex.normSq (w - (Real.cosh s : ℂ) * Complex.I) - Real.sinh s ^ 2) < 0 := by
      rw [halg]
    _ ↔ _ := by
      rw [show (0 : ℝ) = (1 - q ^ 2) * 0 by simp, mul_lt_mul_iff_right₀ hq₁, sub_neg]

private theorem cayleyInverse_ball_image {s : ℝ} (hs : 0 ≤ s) :
    cayleyInverse '' {w : ℂ | ‖w‖ < Real.tanh (s / 2)} =
      Metric.ball ((Real.cosh s : ℂ) * Complex.I) (Real.sinh s) := by
  have hD : {w : ℂ | ‖w‖ < Real.tanh (s / 2)} ⊆ D12Complex.unitDisk := by
    rw [D12Complex.HalfplaneAutomorphisms.unitDisk_eq_ball]
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    exact hw.trans (Real.tanh_lt_one _)
  ext w
  rw [Metric.mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvD := hD hv
    apply (cayley_ball_criterion hs (D12Complex.ElementaryMaps.cayleyInverse_mapsTo hvD)).mp
    rw [D12Complex.ElementaryMaps.cayley_right_inverse hvD]
    exact hv
  · intro hw
    have hw' : w ∈ D12Complex.upperHalfPlane := by
      change 0 < w.im
      have hi := Complex.abs_im_le_norm (w - (Real.cosh s : ℂ) * Complex.I)
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero] at hi
      linarith [Real.sinh_lt_cosh (x := s), neg_abs_le (w.im - Real.cosh s)]
    exact ⟨cayley w, (cayley_ball_criterion hs hw').mpr hw,
      D12Complex.ElementaryMaps.cayley_left_inverse hw'⟩

private theorem halfPlane_ball_signed (h : ℝ) (z : ℂ) {s : ℝ} (hs : 0 ≤ s) (hz : z.re ≠ h) :
    hyperbolicBall {w : ℂ | 0 < (w.re - h) / (z.re - h)} z (ENNReal.ofReal s) =
      Metric.ball (⟨h + (z.re - h) * Real.cosh s, z.im⟩ : ℂ)
        (|z.re - h| * Real.sinh s) := by
  let d := z.re - h
  let H : Set ℂ := {w | 0 < (w.re - h) / d}
  let F : ℂ → ℂ := fun w => (⟨h, z.im⟩ : ℂ) - d * Complex.I * w
  have hd : d ≠ 0 := sub_ne_zero.mpr hz
  have hH : IsOpen H := isOpen_lt continuous_const (by fun_prop)
  have hFcenter (a : ℝ) : F ((a : ℂ) * Complex.I) = ⟨h + d * a, z.im⟩ := by
    have he : F ((a : ℂ) * Complex.I) = (⟨h, z.im⟩ : ℂ) + (d : ℂ) * a := by
      change (⟨h, z.im⟩ : ℂ) - d * Complex.I * ((a : ℂ) * Complex.I) = _
      linear_combination (-(d : ℂ) * (a : ℂ)) * Complex.I_mul_I
    exact he.trans (by apply Complex.ext <;> simp)
  have hp : PointedDiskCover planeCharts (connectedComponentIn H z) z (F ∘ cayleyInverse) :=
    signed_halfPlane_disk_cover h z hz
  have hball : hyperbolicBall 𝔻 0 (ENNReal.ofReal s) = {w | ‖w‖ < Real.tanh (s / 2)} :=
    Set.ext fun _ => disk_distance_lt_real_iff
  change Specs.YeChenExp.Geometry.hyperbolicBall H z (ENNReal.ofReal s) =
    Metric.ball (⟨h + d * Real.cosh s, z.im⟩ : ℂ) (|d| * Real.sinh s)
  rw [hyperbolicBall_image hH hp]
  change (fun w => F (cayleyInverse w)) '' hyperbolicBall 𝔻 0 (ENNReal.ofReal s) = _
  rw [← Set.image_image F cayleyInverse]
  rw [hball, cayleyInverse_ball_image hs, ← hFcenter]
  have hnorm (u v : ℂ) : ‖F u - F v‖ = |d| * ‖u - v‖ := by
    have he : F u - F v = (-(d : ℂ) * Complex.I) * (u - v) := by dsimp [F]; ring
    rw [he]
    simp
  have hdabs : 0 < |d| := abs_pos.mpr hd
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, hnorm]
    exact mul_lt_mul_of_pos_left (by simpa only [dist_eq_norm] using Metric.mem_ball.mp hu) hdabs
  · intro hw
    let u := ((w - (⟨h, z.im⟩ : ℂ)) * Complex.I) / (d : ℂ)
    have hu : F u = w := by
      have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
      change (⟨h, z.im⟩ : ℂ) - d * Complex.I *
        ((w - ⟨h, z.im⟩) * Complex.I / d) = w
      calc
        _ = (⟨h, z.im⟩ : ℂ) - (w - ⟨h, z.im⟩) * (Complex.I * Complex.I) := by
          field_simp
        _ = w := by rw [Complex.I_mul_I]; ring
    rw [← hu, Metric.mem_ball, dist_eq_norm, hnorm, mul_lt_mul_iff_right₀ hdabs] at hw
    exact ⟨u, Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hw), hu⟩

theorem hyperbolicBall_halfPlane : hyperbolicBall_halfPlane_type := by
  intro h z s hs
  constructor
  · intro hz
    have he : {w : ℂ | 0 < (w.re - h) / (z.re - h)} = {w : ℂ | w.re < h} := by
      ext w
      change 0 < (w.re - h) / (z.re - h) ↔ w.re < h
      rw [lt_div_iff_of_neg (sub_neg.mpr hz), zero_mul, sub_lt_zero]
    have hc : h + (z.re - h) * Real.cosh s = h - (h - z.re) * Real.cosh s := by ring
    change hyperbolicBall {w : ℂ | w.re < h} z (ENNReal.ofReal s) =
      Metric.ball (⟨h - (h - z.re) * Real.cosh s, z.im⟩ : ℂ) ((h - z.re) * Real.sinh s)
    simpa only [he, hc, abs_of_neg (sub_neg.mpr hz), neg_sub] using
      halfPlane_ball_signed h z hs hz.ne
  · intro hz
    have he : {w : ℂ | 0 < (w.re - h) / (z.re - h)} = {w : ℂ | h < w.re} := by
      ext w
      change 0 < (w.re - h) / (z.re - h) ↔ h < w.re
      rw [lt_div_iff₀ (sub_pos.mpr hz), zero_mul, sub_pos]
    change hyperbolicBall {w : ℂ | h < w.re} z (ENNReal.ofReal s) =
      Metric.ball (⟨h + (z.re - h) * Real.cosh s, z.im⟩ : ℂ) ((z.re - h) * Real.sinh s)
    simpa only [he, abs_of_pos (sub_pos.mpr hz)] using halfPlane_ball_signed h z hs hz.ne'

end YeChenExp
