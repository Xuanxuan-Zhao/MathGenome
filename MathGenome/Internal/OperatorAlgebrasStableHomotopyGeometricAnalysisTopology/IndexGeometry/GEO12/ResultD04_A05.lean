import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DefectSign
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PointedKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciFlow

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12
open RicciFlow IndexGeometry.GEO12.Pointed PointedKernel DirichletKernels KernelInterior KernelLimit Sobolev
attribute [local instance] DirichletKernels.localLimitsMeasurableSpace

theorem kernelDefectSign : Specs.IndexGeometry.GEO12.kernelDefectSign := by
  intro M hc hm g a b hab hg V q u hu t ht
  have hn := KernelComparison.normalized hc hm g a b hab hg V u hu.1 hu.2.1 t ht
  exact ⟨Support.RicciFlow.density_potential (sub_pos.mpr ht.2) hn.2.1,
    DefectSign.sign hc hm g a b hab hg V q u hu t ht⟩

namespace KernelConvergence
variable {M : Manifold} {A : ℕ → Manifold} {q : M} {p : ∀ n, A n}
    {a b : ℝ} {g : ℝ → RiemannianMetric M} {G : ∀ n, ℝ → RiemannianMetric (A n)}
    {W : ∀ n t, Volume (G n t)} {v : ∀ n, ℝ → A n → ℝ}
    {D : ℕ → Set M} {w : ℕ → ℝ → M → ℝ}
set_option maxHeartbeats 800000

lemma windows_of_kernels (C : Comparison q p)
    (hg : ∀ i, IsFlow (G i) (Icc a b))
    (hc : flowAlong C (fun _ => Icc a b) G (Icc a b) g)
    (hv : ∀ n, KernelCompact.Kernel (W n) a b (p n) (v n))
    (B : Patch M a b) : WindowOn (fun i t x => v i t (C.map i x)) B := by
  have hk : kernels G (fun _ => Icc a b) b v := by
    intro i
    have he : Icc a b ∩ Iio b = Ico a b := by
      ext t
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
    refine ⟨hg i,?_,?_⟩
    · rw [he]
      exact (hv i).1
    rw [he]
    intro t ht
    obtain ⟨hp,hm⟩ := (hv i).2.1 t ht
    have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
    refine ⟨hp,W i t,?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp),hm,ENNReal.ofReal_one]
  exact ⟨_,geometricWindows_theorem C _ G a b g v hc hk B,
    Eventually.of_forall fun _ _ _ => rfl⟩

/-- Use one extraction for all patches in all exhaustion domains. -/
lemma simultaneous (d : Exhaustion q D) (hab : a < b)
    (hw : ∀ B : Patch M a b, WindowOn w B) :
    ∃ (τ : ℕ → ℕ) (u : ℝ → M → ℝ), StrictMono τ ∧
      ∀ j, Nonempty (LocalLimit (D j) a b w τ u) := by
  choose P hP hcov using fun j => patch_cover (d.domain j) hab
  let B := fun n : ℕ => P n.unpair.1 n.unpair.2
  choose f hf he using fun n => hw (B n)
  obtain ⟨τ,U,hτ,hU⟩ := compactness_theorem M f hf
  let u := fun t x => limUnder atTop fun i => w (τ i) t x
  have lim (n r s : ℕ) : TendstoUniformlyOn
      (fun i => jet M r s (localize (B n) (w (τ i))))
      (jet M r s (U n)) atTop (region M) :=
    ((hU n).2 r s).congr ((hτ.tendsto_atTop.eventually (he n)).mono
      fun _ h => jets_eq h r s)
  have eq (n) : EqOn (localize (B n) u) (U n) (region M) :=
    fun _ hz => ((zeroJet (lim n 0 0)).tendsto_at hz).limUnder_eq
  refine ⟨τ,u,hτ,fun j => ⟨P j,hP j,hcov j,?_,?_⟩⟩
  · intro i
    have hs := (regular_smooth _ (hU (Nat.pair j i)).1).congr (eq (Nat.pair j i))
    simpa only [B,Nat.unpair_pair] using hs
  intro i r s
  simpa only [B,Nat.unpair_pair] using
    (lim (Nat.pair j i) r s).congr_right (jets_eq (eq (Nat.pair j i)).symm r s)


open JointConvergence

/-- A compact chart test lies over a single exhaustion domain. Its derivative
domain changes only by intersection with a neighborhood of the test. -/
lemma extend_chart (d : Exhaustion q D) (x : M)
    {F : ℕ → Model M × ℝ → ℝ} {f : Model M × ℝ → ℝ}
    (h : ∀ j, smoothLimitOn (chartSet (D j) x a b) F f) :
    smoothLimitOn ((chart x).target ×ˢ Ico a b) F f := by
  let S := (chart x).target ×ˢ Ico a b
  have test (K : Set (Model M × ℝ)) (hk : IsCompact K) (hs : K ⊆ S) :
      ∃ j, K ⊆ chartSet (D j) x a b ∧
        ∀ z ∈ K, chartSet (D j) x a b =ᶠ[𝓝 z] S := by
    let φ := fun z : Model M × ℝ => (chart x).symm z.1
    have hp : ContinuousOn φ K :=
      (continuousOn_extChartAt_symm x).comp continuousOn_fst (fun _ hz => (hs hz).1)
    obtain ⟨j,hj⟩ := (d.covers _ (hk.image_of_continuousOn hp)).exists
    have sub : K ⊆ chartSet (D j) x a b := fun z hz =>
      ⟨⟨(hs hz).1,hj (mem_image_of_mem φ hz)⟩,(hs hz).2⟩
    refine ⟨j,sub,fun z hz => ?_⟩
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((target_open (d.domain j) x).mem_nhds (sub hz).1)] with y hy
    exact propext ⟨fun hy' => ⟨hy'.1.1,hy'.2⟩,fun hy' => ⟨hy,hy'.2⟩⟩
  constructor
  · intro z hz
    obtain ⟨j,hj,he⟩ := test {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    exact ((h j).1 z (hj (mem_singleton z))).congr_set (he z (mem_singleton z))
  intro K hk hs
  obtain ⟨j,hj,he⟩ := test K hk hs
  obtain ⟨hr,hl⟩ := (h j).2 K hk hj
  refine ⟨hr.mono fun n hn z hz => (hn z hz).congr_set (he z hz),?_⟩
  intro k U hU
  filter_upwards [hl k U hU] with n hn z hz
  have eq (v : Model M × ℝ → ℝ) := iteratedFDerivWithin_congr_set
    (𝕜 := ℝ) (f := v) (he z hz) k
  simpa only [eq] using hn z hz

lemma smooth_subsequence (C : Comparison q p) (d : Exhaustion q D)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {u : ℝ → M → ℝ}
    (hv : ∀ n, KernelCompact.Kernel (W n) a b (p n) (v n))
    (L : ∀ j, Nonempty (LocalLimit (D j) a b (fun i t x => v i t (C.map i x)) σ u))
    (x : M) : smoothLimitOn ((chart x).target ×ˢ Ico a b)
      (fun i z => v (σ i) z.2 (C.map (σ i) ((chart x).symm z.1)))
      (fun z => u z.2 ((chart x).symm z.1)) := by
  apply extend_chart d x
  intro j
  apply chart_limit (d.domain j) (L j).some
  apply hσ.tendsto_atTop.eventually
    (show ∀ᶠ i in atTop, SmoothOnCylinder (Ico a b) (D j)
      (fun t y => v i t (C.map i y)) from ?_)
  filter_upwards [C.exhausts _ (d.domain j).compact,C.pointedEmbedding] with i hi he
  have hm : ContMDiffOn M.model (A i).model ∞ (C.map i) (D j) :=
    he.2.2.2.1.mono (subset_closure.trans hi)
  exact (hv i).1.1.comp
    (contMDiffOn_fst.prodMk (hm.comp contMDiffOn_snd (fun _ hz => hz.2)))
    (fun _ hz => ⟨hz.1,mem_univ _⟩)

end KernelConvergence

open KernelConvergence

theorem pointedKernelConvergence : Specs.IndexGeometry.GEO12.pointedKernelConvergence := by
  intro M A q p C a b hab hb g G hg hcomplete hcurv hA hc V W v hv
  obtain ⟨k,hk,identify⟩ := PointedKernel.identify C a b hab hb g G hg hcomplete hcurv hA hc V W v hv
  obtain ⟨D,_,d,_⟩ := hk.exhaustion
  refine ⟨k,hk,fun x => ?_⟩
  apply smooth_of_subsequences
  intro σ hσ
  obtain ⟨τ,u,hτ,L⟩ := simultaneous d hab (w := fun i t y => v (σ i) t (C.map (σ i) y))
    (fun B => (windows_of_kernels C (fun i => (hA i).2.2) hc hv B).subseq hσ)
  have hs := smooth_subsequence C d (hσ.comp hτ) hv (u := u) (fun j => by
    obtain ⟨l⟩ := L j
    exact ⟨l.patch,l.fits,l.covers,l.smooth,l.jets⟩)
  have hu := identify _ (hσ.comp hτ) u (slices_of_smooth_limit
    (w := fun i t y => v (σ (τ i)) t (C.map (σ (τ i)) y)) hs)
  exact ⟨τ,_,hs x,fun z hz => congrFun (hu z.2 hz.2).2 _⟩

end IndexGeometry.GEO12
