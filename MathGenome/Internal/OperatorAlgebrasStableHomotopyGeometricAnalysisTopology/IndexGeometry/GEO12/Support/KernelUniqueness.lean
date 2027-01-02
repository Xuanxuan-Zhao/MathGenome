import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelUniqueness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelCauchy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelData

noncomputable section
open MeasureTheory Set Filter Topology
namespace IndexGeometry.GEO12.KernelUniqueness
open RicciFlow Geometry KernelCompact KernelDuality
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {a b : ℝ}
  {V : ∀ t, Volume (g t)} {q : M} {u v h : ℝ → M → ℝ}

private lemma uniform_terminal (hc : Closed M) (hab : a < b) (hh : Joint (Icc a b) h)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝[<] b, ∀ x, ‖h s x - h b x‖ < ε := by
  let := hc.1
  let B : Icc a b := ⟨b,right_mem_Icc.mpr hab.le⟩
  have hf : Continuous (fun p : Icc a b × M => h p.1.val p.2) :=
    hh.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property,mem_univ _⟩)
  have hj : Continuous (h b) := cont (slice hh B.property)
  obtain ⟨U,W,hU,_,hB,hW,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := B)) (isCompact_univ (X := M))
    (isOpen_lt (hf.sub (hj.comp continuous_snd)).norm (continuous_const (y := ε)))
    (by
      rintro ⟨s,x⟩ ⟨hs,_⟩
      obtain rfl : s = B := hs
      simpa [B] using he)
  have ht : Ico a b ∈ 𝓝[<] b := Ico_mem_nhdsLT hab
  obtain ⟨O,ho,rfl⟩ := isOpen_induced_iff.mp hU
  have hb : b ∈ O := hB (mem_singleton B)
  filter_upwards [ht, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hb)] with s hs hso x
  exact hsub (show (⟨s,Ico_subset_Icc_self hs⟩,x) ∈
    (Subtype.val ⁻¹' O : Set (Icc a b)) ×ˢ W from ⟨hso,hW (mem_univ x)⟩)

private lemma terminal (hc : Closed M) (hab : a < b) (hu : Kernel V a b q u)
    (hh : Joint (Icc a b) h) :
    Tendsto (fun s => test V u (h s) s) (𝓝[<] b) (𝓝 (h b q)) := by
  have hb := slice hh (right_mem_Icc.mpr hab.le)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ep := half_pos he
  filter_upwards [Ico_mem_nhdsLT hab, uniform_terminal hc hab hh ep,
    Metric.tendsto_nhds.mp (hu.2.2 _ hb) _ ep] with s hs hsmall hlim
  obtain ⟨hn,hm⟩ := hu.2.1 s hs
  have hu' := cont (slice hu.1.1 hs)
  have hs' := cont (slice hh (Ico_subset_Icc_self hs))
  apply lt_of_le_of_lt (dist_triangle _ (test V u (h b) s) _)
  rw [← add_halves ε]
  refine add_lt_add_of_le_of_lt ?_ hlim
  rw [Real.dist_eq, ← Real.norm_eq_abs, test, test,
    ← integral_sub (f := fun x => h s x * u s x) (g := fun x => h b x * u s x) (cint hc (V s) (hs'.mul hu')) (cint hc (V s) ((cont hb).mul hu'))]
  apply le_trans (norm_integral_le_of_norm_le ((cint hc (V s) hu').const_mul (ε/2)) _)
  · rw [integral_const_mul, hm, mul_one]
  · exact Eventually.of_forall fun x => by
      rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hn x)]
      exact mul_le_mul_of_nonneg_right (hsmall x).le (hn x)

private lemma pairing (hc : Closed M) (hm : ConnectedSpace M) (hab : a < b)
    (hg : IsFlow g (Icc a b)) (hu : Kernel V a b q u)
    (hh : Joint (Icc a b) h)
    (hd : ∀ t ∈ Icc a b, ∀ x,
      HasDerivWithinAt (fun s => h s x) (laplacian (g t) (h t) x) (Icc a b) t) :
    test V u (h a) a = h b q := by
  have H := ((duality hc hm g a b hab hg V q).1 _ (.inr rfl) u hu.1).1 h
    (fun s => laplacian (g s) (h s))
    (hh.mono (prod_mono Ico_subset_Icc_self (Subset.refl _)))
    (fun t ht x => (hd t (Ico_subset_Icc_self ht) x).mono Ico_subset_Icc_self)
  have hz (t) (ht : t ∈ Ico a b) :
      HasDerivWithinAt (fun s => test V u (h s) s) 0 (Ico a b) t := by
    simpa [test] using H t ht
  refine tendsto_nhds_unique (f := fun s => test V u (h s) s)
    (tendsto_const_nhds.congr' ?_) (terminal hc hab hu hh)
  filter_upwards [Ico_mem_nhdsLT hab] with s hs
  have e := (convex_Ico a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℝ)) hz (C := 0) (fun _ _ => by simp) hs (left_mem_Ico.mpr hab)
  simpa [sub_eq_zero] using e

private lemma restrict_kernel (hu : Kernel V a b q u) {t : ℝ} (ht : a ≤ t) :
    Kernel V t b q u := by
  have sub : Ico t b ⊆ Ico a b := fun _ hx => ⟨ht.trans hx.1,hx.2⟩
  exact ⟨⟨hu.1.1.mono (prod_mono sub (Subset.refl _)),
    fun s hs x => (hu.1.2 s (sub hs) x).mono sub⟩,
    fun s hs => hu.2.1 s (sub hs), hu.2.2⟩

theorem unique : result := by
  intro M hc hm g a b _ hg V q u v hu hv t ht
  have sub : Icc t b ⊆ Icc a b := fun _ hx => ⟨ht.1.trans hx.1,hx.2⟩
  have hg' : IsFlow g (Icc t b) :=
    ⟨fun U hU X Y hX hY => (hg.1 U hU X Y hX hY).mono (prod_mono sub (Subset.refl _)),
     fun s hs x w z => (hg.2 s (sub hs) x w z).mono sub⟩
  have eqTest (φ : M → ℝ) (hf : ScalarOn M univ φ) :
      test V u φ t = test V v φ t := by
    obtain ⟨h,hh,hi,hd⟩ := (KernelCauchy.result_theorem hc hm g t b ht.2 hg' V q φ hf).2
    have e := (pairing hc hm ht.2 hg' (restrict_kernel hu ht.1) hh hd).trans
      (pairing hc hm ht.2 hg' (restrict_kernel hv ht.1) hh hd).symm
    rwa [show h t = φ from funext hi] at e
  let f := u t - v t
  have su := slice hu.1.1 ht
  have sv := slice hv.1.1 ht
  have sf : ScalarOn M univ f := su.sub sv
  have hz : (∫ x, f x * f x ∂(V t).measure.μ) = 0 := by
    have e := eqTest f sf
    unfold test at e
    have hi : Integrable (fun x => f x * u t x) (V t).measure.μ :=
      cint hc (V t) ((cont sf).mul (cont su))
    have hj : Integrable (fun x => f x * v t x) (V t).measure.μ :=
      cint hc (V t) ((cont sf).mul (cont sv))
    conv_lhs => enter [2, x, 2]; change u t x - v t x
    simp only [mul_sub]
    rw [integral_sub hi hj, e, sub_self]
  funext x
  by_contra hne
  have hp : 0 < ∫ y, f y * f y ∂(V t).measure.μ := by
    have hf : Continuous (fun y => f y * f y) := (cont sf).mul (cont sf)
    apply (integral_pos_iff_support_of_nonneg (fun y => mul_self_nonneg (f y))
      (cint hc (V t) hf)).mpr
    exact KernelData.positive hc (V t) _ hf.isOpen_support
      ⟨x,mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hne)⟩
  exact hp.ne' hz

end IndexGeometry.GEO12.KernelUniqueness
