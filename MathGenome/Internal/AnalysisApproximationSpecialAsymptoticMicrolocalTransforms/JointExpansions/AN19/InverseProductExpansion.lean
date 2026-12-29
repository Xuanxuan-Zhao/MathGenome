import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.InverseProductExpansion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.InverseIdentityError
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InverseTensorTests
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_01
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InverseIdentityError
noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff Distributions
namespace JointExpansions.AN19.InverseProductExpansion
open BundleCalculus _root_.JointExpansions.AN19.Composition ProperAction
open private pairCLM pair_apply pair_ext weighted_patch weightedTest Patch Realized from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
variable {n q : ℕ} {A : SmoothAtlas n} {D R : FrameBundle A q}
  {i j : A.Index} {x : A.Base} {U V W : Opens (E n)} {r : ℝ}
set_option maxHeartbeats 800000
lemma overlapOpen (A : SmoothAtlas n) (i j : A.Index) : IsOpen (overlap A i j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  exact inter_mem ((A.chart j).open_target.mem_nhds ht.1)
    ((A.chart j).continuousAt_symm ht.1 ((A.chart i).open_source.mem_nhds ht.2))

lemma memOverlap (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    A.chart j x ∈ overlap A i j :=
  ⟨(A.chart j).map_source hj, by rw [Set.mem_preimage,(A.chart j).left_inv hj]; exact hi⟩

lemma changeCoord (i : A.Index) (hj : x ∈ (A.chart j).source) :
    transition A i j (A.chart j x) = A.chart i x := by
  simp only [transition,(A.chart j).left_inv hj]

lemma transSmooth (A : SmoothAtlas n) (i j : A.Index) :
    ContDiffOn ℝ ∞ (transition A i j) (overlap A i j) := A.smooth i j

lemma supportClosed (B : BundleKernel D R) : IsClosed (bundleKernelSupport B) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨i,j,W,hi,hj,ho,hw,hs,h⟩ := not_not.mp hz
  have ht : ContinuousAt (fun p : A.Base × A.Base => (A.chart i p.1,A.chart j p.2)) z :=
    ((A.chart i).continuousAt hi |>.comp_of_eq continuousAt_fst rfl).prodMk
      ((A.chart j).continuousAt hj |>.comp_of_eq continuousAt_snd rfl)
  filter_upwards [continuousAt_fst ((A.chart i).open_source.mem_nhds hi),
    continuousAt_snd ((A.chart j).open_source.mem_nhds hj),ht (ho.mem_nhds hw)]
    with y hy hy' hy''
  exact fun hm => hm ⟨i,j,W,hy,hy',ho,hy'',hs,h⟩

section Weighted
variable {S : Set (E n × E n)} {g : (E n × E n) → ℂ} {F : (E n × E n) → (E n × E n)}
    {U W : Opens (E n × E n)}

def weighted (S : Set (E n × E n)) (g : (E n × E n) → ℂ) (F : (E n × E n) → (E n × E n)) (φ : (E n × E n) → ℂ) :=
  S.indicator fun z => g z * φ (F z)

lemma smoothZero {f : (E n × E n) → ℂ} (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (hs : tsupport f ⊆ S) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x ∈ tsupport f
  · exact hf.contDiffAt (ho.mem_nhds (hs h))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with z hz
    exact image_eq_zero_of_notMem_tsupport hz

lemma weightedSmooth (ho : IsOpen S) (hg : ContDiffOn ℝ ∞ g S)
    (hf : ContDiffOn ℝ ∞ F S) {φ : (E n × E n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport (weighted S g F φ) ⊆ S) : ContDiff ℝ ∞ (weighted S g F φ) :=
  smoothZero ho ((hg.mul (hφ.comp_contDiffOn hf)).congr
    (fun _ h => by simp [weighted,h])) hs

lemma weightedBound (ho : IsOpen S) (hg : ContDiffOn ℝ ∞ g S)
    (hf : ContDiffOn ℝ ∞ F S) (K J : Compacts (E n × E n)) (hj : (J : Set (E n × E n)) ⊆ S)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : 𝓓_{K}((E n × E n), ℂ)) (z : (E n × E n)), z ∈ J →
      ‖iteratedFDeriv ℝ m (weighted S g F φ) z‖ ≤
        C * ((Finset.Iic m).sup (ContDiffMapSupportedIn.seminorm ℂ (E n × E n) ℂ ⊤ K)) φ := by
  have b (i : Fin (m+1)) : ∃ D : ℝ, 1 ≤ D ∧ ∀ z ∈ J,
      ‖iteratedFDerivWithin ℝ i.val F S z‖ ≤ D ∧
      ‖iteratedFDerivWithin ℝ i.val g S z‖ ≤ D := by
    obtain ⟨a,ha⟩ := J.isCompact.exists_bound_of_continuousOn
      ((hf.continuousOn_iteratedFDerivWithin (by simp) ho.uniqueDiffOn).mono hj)
    obtain ⟨c,hc⟩ := J.isCompact.exists_bound_of_continuousOn
      ((hg.continuousOn_iteratedFDerivWithin (by simp) ho.uniqueDiffOn).mono hj)
    exact ⟨max 1 (max a c),le_max_left _ _,fun z hz =>
      ⟨le_max_of_le_right (le_max_of_le_left (ha z hz)),
       le_max_of_le_right (le_max_of_le_right (hc z hz))⟩⟩
  choose d hd hb using b
  let D := ∑ i, d i
  have hl (i) : d i ≤ D :=
    Finset.single_le_sum (s := Finset.univ) (fun j _ => zero_le_one.trans (hd j))
      (Finset.mem_univ i)
  have hD := (hd 0).trans (hl 0)
  let C : ℝ := ∑ i ∈ Finset.range (m+1),
    (m.choose i : ℝ) * D * (m-i).factorial * D ^ (m-i)
  refine ⟨C,Finset.sum_nonneg (fun _ _ => by positivity),?_⟩
  intro φ z hz
  let B := ((Finset.Iic m).sup (ContDiffMapSupportedIn.seminorm ℂ (E n × E n) ℂ ⊤ K)) φ
  have he : Set.EqOn (weighted S g F φ) (fun y => g y * φ (F y)) S :=
    fun _ h => by simp [weighted,h]
  rw [← iteratedFDerivWithin_of_isOpen m ho (hj hz),iteratedFDerivWithin_congr he (hj hz) m]
  have hcomp (k : ℕ) (hk : k ≤ m) :
      ‖iteratedFDerivWithin ℝ k (φ ∘ F) S z‖ ≤ k.factorial * B * D ^ k := by
    apply norm_iteratedFDerivWithin_comp_le φ.contDiff.contDiffOn hf (by simp)
      uniqueDiffOn_univ ho.uniqueDiffOn (Set.mapsTo_univ _ _) (hj hz)
    · intro i hi
      rw [iteratedFDerivWithin_univ]
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
        ((Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℂ (E n × E n) ℂ ⊤ K)
          (Finset.mem_Iic.mpr (hi.trans hk))) φ)
    · intro i hi hik
      let j : Fin (m+1) := ⟨i,by omega⟩
      exact (((hb j z hz).1).trans (hl j)).trans (by simpa using pow_le_pow_right₀ hD hi)
  apply (norm_iteratedFDerivWithin_mul_le hg (φ.contDiff.comp_contDiffOn hf)
    ho.uniqueDiffOn (hj hz) (by simp : (m : ℕ∞ω) ≤ ∞)).trans
  unfold C
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  let j : Fin (m+1) := ⟨i,Finset.mem_range.mp hi⟩
  have h₁ : ‖iteratedFDerivWithin ℝ i g S z‖ ≤ D := ((hb j z hz).2).trans (hl j)
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
    (hcomp (m-i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)) ?_
  change _ ≤ _ * B
  exact le_of_eq (by ring)


lemma weightedCLM (ho : IsOpen S) (hg : ContDiffOn ℝ ∞ g S)
    (hf : ContDiffOn ℝ ∞ F S)
    (hs : ∀ K : Compacts (E n × E n), (K : Set (E n × E n)) ⊆ U →
      ∃ J : Compacts (E n × E n), (J : Set (E n × E n)) ⊆ S ∧ (J : Set (E n × E n)) ⊆ W ∧
        ∀ φ : (E n × E n) → ℂ, tsupport φ ⊆ (K : Set (E n × E n)) →
          Function.support (weighted S g F φ) ⊆ (J : Set (E n × E n))) :
    ∃ T : 𝓓(U, ℂ) →L[ℂ] 𝓓(W, ℂ), ∀ φ, ⇑(T φ) = weighted S g F φ := by
  choose J hj hw hb using hs
  have stage (K : Compacts (E n × E n)) (h : (K : Set (E n × E n)) ⊆ U) :
      ∃ L : 𝓓_{K}(E n × E n, ℂ) →L[ℂ] 𝓓(W, ℂ), ∀ φ, ⇑(L φ) = weighted S g F φ := by
    let R : 𝓓_{K}(E n × E n, ℂ) →L[ℂ] 𝓓_{J K h}(E n × E n, ℂ) :=
      ContDiffMapSupportedIn.mkCLM ℂ (fun φ => weighted S g F φ)
        (by intro φ ψ x; by_cases hx : x ∈ S <;> simp [weighted,hx,mul_add])
        (by intro c φ x; by_cases hx : x ∈ S <;> simp [weighted,hx,mul_left_comm])
        (fun φ => weightedSmooth ho hg hf φ.contDiff
          ((closure_minimal (hb K h φ φ.tsupport_subset)
            (J K h).isCompact.isClosed).trans (hj K h)))
        (fun φ _ hx => by exact not_ne_iff.mp fun hn => hx (hb K h φ φ.tsupport_subset hn))
        (fun m _ => ⟨Finset.Iic m,weightedBound ho hg hf K (J K h) (hj K h) m⟩)
    exact ⟨(TestFunction.ofSupportedInCLM ℂ (hw K h)).comp R,fun _ => rfl⟩
  choose L hL using stage
  let T (φ : 𝓓(U, ℂ)) := L ⟨tsupport φ,φ.hasCompactSupport⟩ φ.tsupport_subset
    (ContDiffMapSupportedIn.of_support_subset φ.contDiff subset_closure)
  have he (φ : 𝓓(U, ℂ)) : ⇑(T φ) = weighted S g F φ :=
    hL ⟨tsupport φ,φ.hasCompactSupport⟩ φ.tsupport_subset _
  refine ⟨TestFunction.limitCLM ℂ T L ?_,he⟩
  intro K h φ
  apply DFunLike.ext'
  rw [he,hL]
  rfl

end Weighted

abbrev rect (A : SmoothAtlas n) (i j : A.Index) := rectangle (patch A i) (patch A j)
def coord (A : SmoothAtlas n) (i j : A.Index) (z : E n × E n) :=
  ((A.chart i).symm z.1,(A.chart j).symm z.2)

lemma multiply (K : BundleKernel D R) (g : A.Base × A.Base → ℂ)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (g ∘ coord A i j) (rect A i j : Set _)) :
    ∃ (B : BundleKernel D R) (T : ∀ i j, TestFunction (rect A i j) ℂ ⊤ →L[ℂ] TestFunction (rect A i j) ℂ ⊤),
      (∀ i j φ z, T i j φ z = g (coord A i j z) * φ z) ∧
      (∀ i j φ, tsupport (T i j φ) ⊆ tsupport φ) ∧
      ∀ i j a b ψ, B.val i j a b ψ = K.val i j a b (T i j ψ) := by
  have aux (i j : A.Index) :
      ∃ T : TestFunction (rect A i j) ℂ ⊤ →L[ℂ] TestFunction (rect A i j) ℂ ⊤,
        ∀ φ z, T φ z = g (coord A i j z) * φ z := by
    obtain ⟨T,hT⟩ := weightedCLM (U := rect A i j) (W := rect A i j)
      (rect A i j).isOpen (hg i j) contDiffOn_id (by
        intro C hC
        refine ⟨C,hC,hC,fun φ hφ z hz => hφ (subset_tsupport _ ?_)⟩
        intro he
        apply hz
        by_cases h : z ∈ rect A i j <;> simp [weighted,he])
    refine ⟨T,fun φ z => ?_⟩
    rw [hT]
    by_cases h : z ∈ rect A i j
    · exact Set.indicator_of_mem h _ 
    · rw [weighted,Set.indicator_of_notMem h,image_eq_zero_of_notMem_tsupport (show z ∉ tsupport φ from fun hz => h (φ.tsupport_subset hz)),mul_zero]
  choose T ht using aux
  have hs (i j) (φ : TestFunction (rect A i j) ℂ ⊤) : tsupport (T i j φ) ⊆ tsupport φ := by
    rw [show ⇑(T i j φ) = fun z => g (coord A i j z) * φ z from funext (ht i j φ)]
    exact tsupport_mul_subset_right
  refine ⟨⟨fun i j a b => (K.val i j a b).comp (T i j),?_⟩,T,ht,hs,fun _ _ _ _ _ => rfl⟩
  · intro i j k l a b φ hφ
    obtain ⟨ψ,hψ,_⟩ := K.glue i j k l a b φ hφ
    obtain ⟨θ,hθ,e⟩ := K.glue i j k l a b _ ((hs i j φ).trans hφ)
    refine ⟨ψ,hψ, e.trans ?_⟩
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      congrArg (K.val k l c d) ?_
    ext z
    change θ c d z = T k l (ψ c d) z
    rw [hθ,ht,hψ]
    by_cases h : z ∈ overlap A i k ×ˢ overlap A j l
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,ht]
      simp only [coord,transition,(A.chart i).left_inv h.1.2,(A.chart j).left_inv h.2.2]
      ring
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,mul_zero]

def lift (χ : TestSpace (patch A i)) (j : A.Index) (t : E n) :=
  liftCut A i χ ((A.chart j).symm t)

lemma liftSelf (χ : TestSpace (patch A i)) {t} (ht : t ∈ patch A i) :
    lift χ i t = χ t := by
  simp [lift,liftCut,(A.chart i).map_target ht,(A.chart i).right_inv ht]

lemma liftZero (χ : TestSpace (patch A i)) {t} (ht : t ∈ patch A j)
    (hn : (A.chart j).symm t ∉ (A.chart i).symm '' tsupport χ) :
    ∀ᶠ y in 𝓝 t, lift χ j y = 0 := by
  have hc := IsCompact.image_of_continuousOn χ.hasCompactSupport
    ((A.chart i).symm.continuousOn.mono χ.tsupport_subset)
  filter_upwards [(A.chart j).continuousAt_symm ht (hc.isClosed.isOpen_compl.mem_nhds hn)] with y hy
  unfold lift liftCut
  by_cases h : (A.chart j).symm y ∈ (A.chart i).source
  · rw [Set.indicator_of_mem h]
    exact image_eq_zero_of_notMem_tsupport fun he => hy ⟨_,he,(A.chart i).left_inv h⟩
  · exact Set.indicator_of_notMem h _

lemma liftSmooth (χ : TestSpace (patch A i)) (j : A.Index) :
    ContDiffOn ℝ ∞ (lift χ j) (patch A j : Set _) := by
  intro t ht
  by_cases h : t ∈ overlap A i j
  · apply ContDiffAt.contDiffWithinAt
    apply (χ.contDiff.contDiffAt.comp t ((transSmooth A i j).contDiffAt
      ((overlapOpen A i j).mem_nhds h))).congr_of_eventuallyEq
    filter_upwards [(overlapOpen A i j).mem_nhds h] with y hy
    exact Set.indicator_of_mem (show (A.chart j).symm y ∈ (A.chart i).source from hy.2) (fun s => χ (A.chart i s))
  · apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    apply liftZero χ ht
    rintro ⟨y,hy,e⟩
    exact h ⟨ht,by rw [Set.mem_preimage,← e]; exact (A.chart i).map_target (χ.tsupport_subset hy)⟩

def far (χ ψ : TestSpace (patch A i)) (z : A.Base × A.Base) :=
  liftCut A i χ z.1 * (1 - liftCut A i ψ z.2)

lemma farSmooth (χ ψ : TestSpace (patch A i)) (j k : A.Index) :
    ContDiffOn ℝ ∞ (far χ ψ ∘ coord A j k) (rect A j k : Set _) :=
  ((liftSmooth χ j).comp contDiffOn_fst fun _ h => h.1).mul
    (contDiffOn_const.sub ((liftSmooth ψ k).comp contDiffOn_snd fun _ h => h.2))

lemma farZero {χ ψ : TestSpace (patch A i)}
    (h : ∀ t ∈ tsupport χ, ∀ᶠ y in 𝓝 t, ψ y = 1) (j k : A.Index)
    {z} (hz : z ∈ rect A j k) (he : (A.chart j).symm z.1 = (A.chart k).symm z.2) :
    ∀ᶠ w in 𝓝 z, far χ ψ (coord A j k w) = 0 := by
  by_cases hm : (A.chart j).symm z.1 ∈ (A.chart i).symm '' tsupport χ
  · obtain ⟨t,ht,et⟩ := hm
    have ha : (A.chart k).symm z.2 ∈ (A.chart i).source :=
      (et.trans he) ▸ (A.chart i).map_target (χ.tsupport_subset ht)
    have hb : ∀ᶠ s in 𝓝 ((A.chart k).symm z.2), liftCut A i ψ s = 1 := by
      have eq : A.chart i ((A.chart k).symm z.2) = t := by
        rw [← he,← et,(A.chart i).right_inv (χ.tsupport_subset ht)]
      have hh := h t ht
      rw [← eq] at hh
      filter_upwards [(A.chart i).open_source.mem_nhds ha,(A.chart i).continuousAt ha hh] with y hy hy'
      exact (Set.indicator_of_mem hy _).trans hy'
    filter_upwards [continuousAt_snd ((A.chart k).continuousAt_symm hz.2 hb)] with w hw
    change _ * (1 - liftCut A i ψ ((A.chart k).symm w.2)) = 0
    rw [show liftCut A i ψ ((A.chart k).symm w.2) = 1 from hw,sub_self,mul_zero]
  · filter_upwards [continuousAt_fst (liftZero χ hz.1 hm)] with w hw
    change lift χ j w.1 * _ = 0
    rw [show lift χ j w.1 = 0 from hw,zero_mul]

/-- The factor χ(x)(1 − ψ(y)) vanishes near the diagonal. Its product with K
remains proper and has smooth entries even across chart boundaries. -/
lemma farKernel {χ ψ : TestSpace (patch A i)}
    (h : ∀ t ∈ tsupport χ, ∀ᶠ y in 𝓝 t, ψ y = 1)
    {K : BundleKernel D R} (hk : Proper r K) :
    ∃ B : BundleKernel D R, BundleProperlySupported B ∧ BundleCalculus.Smooth B ∧
      ∀ j k a b (φ θ : RectangleTest (patch A j) (patch A k)),
        (∀ z, θ z = far χ ψ (coord A j k z) * φ z) → B.val j k a b φ = K.val j k a b θ := by
  obtain ⟨B,T,ht,hs,eq⟩ := multiply K _ (farSmooth χ ψ)
  have sub : bundleKernelSupport B ⊆ bundleKernelSupport K := by
    intro z hz
    rintro ⟨j,k,W,hj,hk',ho,hw,hu,e⟩
    apply hz
    refine ⟨j,k,W,hj,hk',ho,hw,hu,fun a b φ hφ => ?_⟩
    rw [eq,e a b _ ((hs j k φ).trans hφ)]
  have full (j k : A.Index) (a b : Fin q) :
      ∃ f, ContDiffOn ℝ ∞ f (rect A j k : Set _) ∧
        ∀ φ, B.val j k a b φ = ∫ z, f z * φ z ∂(euclideanVolume n).prod (euclideanVolume n) := by
    obtain ⟨f,hf,ef⟩ := hk.2.1 j k a b
    refine ⟨fun z => f z * far χ ψ (coord A j k z),?_,?_⟩
    · intro z hz
      by_cases he : (A.chart j).symm z.1 = (A.chart k).symm z.2
      · apply ContDiffAt.contDiffWithinAt
        apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        filter_upwards [farZero h j k hz he] with w hw
        rw [hw,mul_zero]
      · have hn := ((A.chart j).continuousAt_symm hz.1 |>.comp_of_eq continuousAt_fst rfl).prodMk
          ((A.chart k).continuousAt_symm hz.2 |>.comp_of_eq continuousAt_snd rfl)
        exact (hf.contDiffAt (inter_mem ((rect A j k).isOpen.mem_nhds hz)
          (hn (isClosed_diagonal.isOpen_compl.mem_nhds he)))).contDiffWithinAt.mul
            (farSmooth χ ψ j k z hz)
    · intro φ
      rw [eq,ef]
      · apply integral_congr_ae
        filter_upwards with z
        rw [ht,mul_assoc]
      · intro z hz
        have hu := (T j k φ).tsupport_subset hz
        refine ⟨hu,fun he => ?_⟩
        have hz' : z ∉ tsupport (T j k φ) := by
          rw [tsupport,mem_closure_iff_frequently,not_frequently]
          filter_upwards [farZero h j k hu he] with w hw
          simp [Function.mem_support,ht,hw]
        exact hz' hz
  refine ⟨B,⟨fun C hc => ?_,fun C hc => ?_⟩,⟨?_,?_⟩,?_⟩
  · exact (hk.1.1 C hc).of_isClosed_subset ((supportClosed B).inter
      (hc.isClosed.preimage continuous_fst)) (fun _ hz => ⟨sub hz.1,hz.2⟩)
  · exact (hk.1.2 C hc).of_isClosed_subset ((supportClosed B).inter
      (hc.isClosed.preimage continuous_snd)) (fun _ hz => ⟨sub hz.1,hz.2⟩)
  · intro j k a b
    obtain ⟨f,hf,e⟩ := full j k a b
    exact ⟨f,hf.mono (fun _ hz => hz.1),fun φ _ => e φ⟩
  · exact fun j a b => full j j a b
  · intro j k a b φ θ he
    rw [eq]
    exact congrArg _ (DFunLike.ext _ _ fun z => (ht j k φ z).trans (he z).symm)

def localized (K : Kernel U) (χ ψ : TestSpace U) : Kernel U :=
  weight K (productTest χ ψ) (productTest χ ψ).contDiff

lemma localProper {K : Kernel U} (hk : IsPsi r K) (χ ψ : TestSpace U) :
    IsProperPsi r (localized K χ ψ) := by
  let b := productTest χ ψ
  obtain ⟨C,hC,hb,hu⟩ := exists_compact_between (show IsCompact (tsupport b) from b.hasCompactSupport)
    (kernelDomain U).isOpen b.tsupport_subset
  obtain ⟨p,Q,hp,hQ,e⟩ := compact_representation hk hC hu
  have H : Patch r K (interior C) :=
    ⟨isOpen_interior,Q,⟨p,hp,hQ⟩,fun φ hφ => e φ (hφ.trans interior_subset)⟩
  obtain ⟨L,⟨a,ha,hl⟩,el⟩ := weighted_patch H b b.contDiff hb
  have eq : localized K χ ψ = L := by
    ext φ
    rw [el]
    apply congrArg K
    ext z
    exact mul_comm (φ z) (b z)
  constructor
  · rw [eq]
    obtain ⟨k,hk',ek,_⟩ := KernelLimit.regular ha hl
    exact ⟨⟨k,hk',ek⟩,fun x hx => ⟨U,hx,L,⟨le_rfl,fun _ => rfl⟩,a,ha,hl⟩⟩
  · have sub : kernelSupport (localized K χ ψ) ⊆ tsupport b := by
      intro z hz; by_contra hn
      apply hz.2
      refine Set.mem_sUnion.mpr ⟨(tsupport b)ᶜ ∩ (kernelDomain U : Set _),
        ⟨(isClosed_tsupport _).isOpen_compl.inter (kernelDomain U).isOpen,
        Set.inter_subset_right,?_⟩,hn,hz.1⟩
      intro φ hφ
      rw [eq,el]
      have he : weightedTest b b.contDiff φ = 0 := by
        ext w
        change b w * φ w = 0
        by_cases hw : w ∈ tsupport φ
        · rw [image_eq_zero_of_notMem_tsupport (hφ hw).1,zero_mul]
        · rw [image_eq_zero_of_notMem_tsupport hw,mul_zero]
      rw [he,map_zero]
    have hc := compact_support_piece (K := localized K χ ψ)
      (show IsCompact (tsupport b) from b.hasCompactSupport) b.tsupport_subset
    rw [Set.inter_eq_self_of_subset_left sub] at hc
    exact fun X _ hx => ⟨hc.inter_right (hx.isClosed.preimage continuous_fst),
      hc.inter_right (hx.isClosed.preimage continuous_snd)⟩

lemma localSymbol {K : Kernel U} {χ ψ : TestSpace U} {a : Sym n}
    (hk : HasLocalLeftSymbol W r K a) (hχ : ∀ x ∈ W, χ x = 1)
    (hψ : ∀ x ∈ W, ψ x = 1) : HasLocalLeftSymbol W r (localized K χ ψ) a := by
  obtain ⟨L,⟨h,e⟩,hl⟩ := hk
  refine ⟨L,⟨h,fun φ => ?_⟩,hl⟩
  rw [← e]
  apply congrArg K
  ext z
  change φ z * (χ z.1 * ψ z.2) = φ z
  by_cases hz : z ∈ tsupport φ
  · simp [hχ _ (φ.tsupport_subset hz).1,hψ _ (φ.tsupport_subset hz).2]
  · simp [image_eq_zero_of_notMem_tsupport hz]

def times (χ u : TestSpace U) : TestSpace U :=
  ⟨fun x => χ x * u x,χ.contDiff.mul u.contDiff,χ.hasCompactSupport.of_isClosed_subset
    (isClosed_tsupport _) tsupport_mul_subset_left,tsupport_mul_subset_left.trans χ.tsupport_subset⟩

lemma times_eq {χ u : TestSpace U} (h : ∀ t ∈ tsupport u, χ t = 1) :
    times χ u = u := by
  ext t
  change χ t * u t = u t
  by_cases ht : t ∈ tsupport u
  · rw [h _ ht,one_mul]
  · simp [image_eq_zero_of_notMem_tsupport ht]

lemma testOf (χ : TestSpace U) {f : E n → ℂ} (hf : ContDiffOn ℝ ∞ f (U : Set _)) :
    ∃ u : TestSpace U, ∀ x, u x = χ x * f x := by
  have hd : ContDiff ℝ ∞ (fun x => χ x * f x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (U.isOpen.mem_nhds (χ.tsupport_subset hx)))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  exact ⟨⟨_,hd,χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left,
    tsupport_mul_subset_left.trans χ.tsupport_subset⟩,fun _ => rfl⟩

lemma frameTest (R : FrameBundle A q) (ψ : TestSpace (patch A i))
    (u : TestSpace (patch A j)) (d b : Fin q) :
    ∃ w : TestSpace (patch A i), ∀ t, w t =
      ψ t * (R.S i j (transition A j i t) d b * lift u i t) := by
  apply testOf
  intro t ht
  apply ContDiffAt.contDiffWithinAt
  by_cases h : t ∈ overlap A j i
  · have hy : transition A j i t ∈ overlap A i j := memOverlap ((A.chart i).map_target h.1) h.2
    exact (((R.smooth i j d b).contDiffAt ((overlapOpen A i j).mem_nhds hy)).comp t
      ((transSmooth A j i).contDiffAt ((overlapOpen A j i).mem_nhds h))).mul
        ((liftSmooth u i).contDiffAt ((patch A i).isOpen.mem_nhds ht))
  · have hn : (A.chart i).symm t ∉ (A.chart j).symm '' tsupport u := by
      rintro ⟨y,hy,e⟩
      exact h ⟨ht,by rw [Set.mem_preimage,← e]; exact (A.chart j).map_target (u.tsupport_subset hy)⟩
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [liftZero u ht hn] with y hy
    rw [hy,mul_zero]

lemma jacSelf {t : E n} (ht : t ∈ patch A i) :
    absJacobian (transition A i i) t = 1 := by
  have h : transition A i i =ᶠ[𝓝 t] id := by
    filter_upwards [(patch A i).isOpen.mem_nhds ht] with z hz
    exact (A.chart i).right_inv hz
  simp [absJacobian,h.fderiv_eq,fderiv_id]

/-- Move the input test cut by ψ to the output chart using bundle gluing. -/
lemma transfer (K : BundleKernel R D) (ψ : TestSpace (patch A i))
    (a b : Fin q) (u : TestSpace (patch A j)) (v : TestSpace (patch A i))
    (w : Fin q → TestSpace (patch A i))
    (hw : ∀ d t, w d t = ψ t * (R.S i j (transition A j i t) d b * lift u i t)) :
    ∃ y : TestSpace (patch A j), (∀ t, y t = u t * lift ψ j t) ∧
      K.val i j a b (productTest v y) =
        ∑ d, kernelAction (diagonalKernel K i a d) (w d) v := by
  obtain ⟨y,hy⟩ := testOf u (liftSmooth ψ j)
  have hs : tsupport y ⊆ overlap A i j := by
    intro t ht
    refine ⟨y.tsupport_subset ht,?_⟩
    by_contra he
    have hn : (A.chart j).symm t ∉ (A.chart i).symm '' tsupport ψ := by
      rintro ⟨s,hs,eq⟩
      exact he (show (A.chart j).symm t ∈ (A.chart i).source by
        rw [← eq]; exact (A.chart i).map_target (ψ.tsupport_subset hs))
    rw [tsupport,mem_closure_iff_frequently] at ht
    exact ht (show ∀ᶠ s in 𝓝 t, s ∉ Function.support y by
      filter_upwards [liftZero ψ (y.tsupport_subset (show t ∈ tsupport y by
        rwa [tsupport,mem_closure_iff_frequently])) hn] with s h
      simp [Function.mem_support,hy,h])
  have hv : tsupport (productTest v y) ⊆ overlap A i i ×ˢ overlap A i j := by
    apply closure_minimal _ (((isClosed_tsupport v).prod (isClosed_tsupport y))) |>.trans
      (Set.prod_mono (show tsupport v ⊆ overlap A i i from fun _ h =>
        ⟨v.tsupport_subset h,(A.chart i).map_target (v.tsupport_subset h)⟩) hs)
    intro z hz
    change v z.1 * y z.2 ≠ 0 at hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  obtain ⟨θ,hθ,e⟩ := K.glue i j i i a b _ hv
  refine ⟨y,hy,e.trans ?_⟩
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun d _ => congrArg (K.val i i a d) ?_
    ext z
    change θ a d z = v z.1 * w d z.2
    rw [hθ,hw]
    by_cases hz : z ∈ overlap A i i ×ˢ overlap A j i
    · rw [Set.indicator_of_mem hz,jacSelf hz.1.1,D.unit i _ hz.1.1,Matrix.one_apply_eq]
      change 1 * _ * (v (transition A i i z.1) * y (transition A j i z.2)) * _ = _
      rw [hy]
      have he : lift ψ j (transition A j i z.2) = ψ z.2 := by
        simp only [lift,liftCut,transition,(A.chart j).left_inv hz.2.2,
          Set.indicator_of_mem ((A.chart i).map_target hz.2.1),(A.chart i).right_inv hz.2.1]
      rw [he]
      simp only [lift,liftCut,Set.indicator_of_mem (show (A.chart i).symm z.2 ∈
        (A.chart j).source from hz.2.2),transition,(A.chart i).right_inv hz.1.1,Complex.ofReal_one]
      ring
    · rw [Set.indicator_of_notMem hz]
      by_cases hx : z.1 ∈ tsupport v
      · by_cases ht : z.2 ∈ tsupport ψ
        · have hn : (A.chart i).symm z.2 ∉ (A.chart j).source := fun h =>
            hz ⟨⟨v.tsupport_subset hx,(A.chart i).map_target (v.tsupport_subset hx)⟩,ψ.tsupport_subset ht,h⟩
          simp [lift,liftCut,hn]
        · simp [image_eq_zero_of_notMem_tsupport ht]
      · simp [image_eq_zero_of_notMem_tsupport hx]
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro d _
    have hh : θ c d = 0 := by
      ext z
      rw [hθ]
      by_cases hz : z ∈ overlap A i i ×ˢ overlap A j i
      · rw [Set.indicator_of_mem hz,D.unit i _ hz.1.1,Matrix.one_apply_ne (Ne.symm hc)]
        simp
      · rw [Set.indicator_of_notMem hz]; rfl
    rw [hh,map_zero]
  · simp

def act (K : Kernel U) (v : TestSpace U) : TestSpace U →+ ℂ where
  toFun u := kernelAction K u v
  map_zero' := by
    have he : kernelTensor v 0 = 0 := by ext z; change v z.1 * 0 = 0; simp
    rw [kernelAction,he,map_zero]
  map_add' u w := by
    have he : kernelTensor v (u+w) = kernelTensor v u + kernelTensor v w := by
      ext z; exact mul_add (v z.1) (u z.2) (w z.2)
    rw [kernelAction,he,map_add]; rfl

lemma singleOut (K : BundleKernel R D) (u : Tests A j q) (v : TestSpace (patch A i)) (a : Fin q) :
    bundleKernelAction K i j u (Pi.single a v) =
      ∑ b, K.val i j a b (productTest v (u b)) := by
  unfold bundleKernelAction
  rw [Finset.sum_eq_single a,Pi.single_eq_same]
  · intro c _ hc
    rw [Pi.single_eq_of_ne hc]
    apply Finset.sum_eq_zero
    intro b _
    have he : productTest (0 : TestSpace (patch A i)) (u b) = 0 := by
      ext z; change (0 : ℂ) * u b z.2 = 0; simp
    rw [he,map_zero]
  · simp

lemma singleBoth (K : BundleKernel R D) (u v : TestSpace (patch A i)) (a b : Fin q) :
    bundleKernelAction K i i (Pi.single b u) (Pi.single a v) =
      kernelAction (diagonalKernel K i a b) u v := by
  rw [singleOut,Finset.sum_eq_single b,Pi.single_eq_same]
  · rfl
  · intro c _ hc
    rw [Pi.single_eq_of_ne hc]
    exact map_zero (act (diagonalKernel K i a c) v)
  · simp

lemma eval_sum {ι : Type} [Fintype ι] (w : ι → TestSpace U) (t : E n) :
    (∑ b, w b) t = ∑ b, w b t := by
  change (FunLike.coeAddMonoidHom (TestSpace U) (E n) ℂ (∑ b, w b)) t = _
  rw [map_sum,Finset.sum_apply]; rfl

lemma splitAction {K B : BundleKernel R D} {χ ψ : TestSpace (patch A i)}
    (e : ∀ j k a b (φ θ : RectangleTest (patch A j) (patch A k)),
        (∀ z, θ z = far χ ψ (coord A j k z) * φ z) → B.val j k a b φ = K.val j k a b θ)
    (u : Tests A j q) :
    ∃ w : Tests A i q, (∀ d t, w d t = ψ t * components R i j u t d) ∧
      ∀ a (v : TestSpace (patch A i)), times χ v = v →
        bundleKernelAction K i j u (Pi.single a v) - bundleKernelAction B i j u (Pi.single a v) =
          ∑ d, act (diagonalKernel K i a d) v (w d) := by
  choose W hw using fun b d => frameTest R ψ (u b) d b
  refine ⟨fun d => ∑ b, W b d,?_,?_⟩
  · intro d t
    rw [eval_sum]
    by_cases ht : t ∈ patch A i
    · by_cases h : (A.chart i).symm t ∈ (A.chart j).source
      · have ho : t ∈ overlap A j i := ⟨ht,h⟩
        simp only [hw,components,Set.indicator_of_mem ho,Matrix.mulVec,dotProduct,
          lift,liftCut,Set.indicator_of_mem h,transition,Finset.mul_sum]
      · have hn : t ∉ overlap A j i := fun he => h he.2
        simp [hw,components,Set.indicator_of_notMem hn,lift,liftCut,h]
    · have hz := image_eq_zero_of_notMem_tsupport (show t ∉ tsupport ψ from fun hh => ht (ψ.tsupport_subset hh))
      simp [hw,hz]
  · intro a v hv
    rw [singleOut,singleOut,← Finset.sum_sub_distrib]
    simp only [map_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    obtain ⟨y,hy,ey⟩ := transfer K ψ a b (u b) v (W b) (hw b)
    have he : B.val i j a b (productTest v (u b)) =
        K.val i j a b (productTest v (u b) - productTest v y) := by
      apply e
      intro z
      change v z.1 * u b z.2 - v z.1 * y z.2 =
        lift χ i z.1 * (1 - lift ψ j z.2) * (v z.1 * u b z.2)
      rw [hy]
      by_cases hx : z.1 ∈ tsupport v
      · rw [liftSelf χ (v.tsupport_subset hx)]
        have h : χ z.1 * v z.1 = v z.1 := DFunLike.congr_fun hv _
        linear_combination -(u b z.2)*(1-lift ψ j z.2)*h
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [he,map_sub,sub_sub_cancel]
    exact ey

lemma localAction (K : Kernel U) (χ ψ u v : TestSpace U) :
    kernelAction (localized K χ ψ) u v = kernelAction K (times ψ u) (times χ v) := by
  apply congrArg K
  ext z
  change v z.1 * u z.2 * (χ z.1 * ψ z.2) = χ z.1 * v z.1 * (ψ z.2 * u z.2)
  ring

def locMat (K : BundleKernel R D) (i : A.Index) (χ ψ : TestSpace (patch A i)) :
    MatrixKernel (patch A i) q q := fun a b => localized (diagonalKernel K i a b) χ ψ

/-- With χ equal to one on both tests, subtracting the far product gives
the chart product (χ K η)(ψ L χ), where η equals one on the support of ψ. -/
lemma compareAction {K B : BundleKernel R D} {L : BundleKernel D R} {M H : BundleKernel D D}
    {χ ψ η : TestSpace (patch A i)} {P : MatrixKernel (patch A i) q q}
    (e : ∀ j k a b (φ θ : RectangleTest (patch A j) (patch A k)),
        (∀ z, θ z = far χ ψ (coord A j k z) * φ z) → B.val j k a b φ = K.val j k a b θ)
    (hm : Product K L M) (hh : Product B L H)
    (hp : MatrixProduct (locMat K i χ η) (locMat L i ψ χ) P)
    (hη : ∀ t ∈ tsupport ψ, η t = 1)
    (a b : Fin q) (u v : TestSpace (patch A i)) (hu : times χ u = u) (hv : times χ v = v) :
    kernelAction (diagonalKernel M i a b - diagonalKernel H i a b) u v =
      kernelAction (P a b) u v := by
  obtain ⟨N,s,w,hw⟩ := (hm i (Pi.single b u)).1
  choose W hW eW using fun k => splitAction e (w k)
  obtain ⟨Q,hQ,eq⟩ := hp a b
  have sub (d : Fin q) (t : E n) :
      (∑ k, W k d) t = ψ t * (∑ k, components R i (s k) (w k) t d) := by
    simp only [eval_sum,hW,Finset.mul_sum]
  have mid (d : Fin q) : kernelAction (Q d) u v =
      act (diagonalKernel K i a d) v (∑ k, W k d) := by
    obtain ⟨F,T,hT,et⟩ := hQ d
    have he : T u = ∑ k, W k d := by
      apply pair_ext
      intro y
      rw [pair_apply,pair_apply,← hT.1]
      change kernelAction (localized (diagonalKernel L i d b) ψ χ) u y = _
      rw [localAction,hu,← singleBoth,hw]
      rw [Finset.sum_eq_single d,Pi.single_eq_same]
      · apply integral_congr_ae
        filter_upwards with t
        rw [sub]
        change _ * (ψ t * y t) = _
        ring
      · intro c _ hc
        rw [Pi.single_eq_of_ne hc]
        simp [testPairing]
      · simp
    rw [et,he]
    change kernelAction (localized (diagonalKernel K i a d) χ η) _ _ = _
    rw [localAction,hv]
    have ht : times η (∑ k, W k d) = ∑ k, W k d := by
      ext t
      change η t * (∑ k, W k d) t = _
      rw [sub]
      by_cases h : t ∈ tsupport ψ
      · rw [hη t h,one_mul]
      · simp [image_eq_zero_of_notMem_tsupport h]
    rw [ht]; rfl
  change kernelAction (diagonalKernel M i a b) u v - kernelAction (diagonalKernel H i a b) u v = _
  rw [← singleBoth,← singleBoth,(hm i _).2 N s w hw,(hh i _).2 N s w hw,
    ← Finset.sum_sub_distrib,eq]
  simp only [fun k => eW k a v hv]
  rw [Finset.sum_comm]
  unfold kernelAction
  rw [sum_apply]
  exact Finset.sum_congr rfl fun d _ => (map_sum (act (diagonalKernel K i a d) v)
    (fun k => W k d) Finset.univ).symm.trans (mid d).symm

lemma compareKernel {K B : Kernel U} (h : W ≤ U)
    (he : ∀ u v : TestSpace U, tsupport u ⊆ W → tsupport v ⊆ W →
      kernelAction K u v = kernelAction B u v) :
    restrictKernel W K = restrictKernel W B := by
  apply InverseTensorTests.ext
  intro u v
  let inc (w : TestSpace W) : TestSpace U :=
    ⟨w,w.contDiff,w.hasCompactSupport,w.tsupport_subset.trans h⟩
  rw [kernelAction,kernelAction,restrict_eval h,restrict_eval h]
  exact he (inc u) (inc v) u.tsupport_subset v.tsupport_subset

lemma comparison {M H P : Kernel U} {c d : Sym n}
    (h : W ≤ U) (hc : HasLocalLeftSymbol W 0 M c)
    (hd : HasLocalLeftSymbol W 0 P d) (hh : IsSmoothingKernel H)
    (he : restrictKernel W (M-H) = restrictKernel W P) :
    Smoothing W (c-d) := by
  obtain ⟨X,⟨_,ex⟩,hx⟩ := hc
  obtain ⟨Y,⟨_,ey⟩,hy⟩ := hd
  apply ProperCalculus.uniqueSymbol hx hy
  obtain ⟨f,hf,ef⟩ := hh
  refine ⟨f,hf.mono (Set.prod_mono h h),fun φ => ?_⟩
  have eq := DFunLike.congr_fun he φ
  rw [restrict_eval h,restrict_eval h,sub_apply,ex,ey] at eq
  rw [sub_apply,← eq,sub_sub_cancel]
  exact ef (extendKernelTest h φ)

/-- Compare the global product symbol to the proper chart product modulo
smoothing symbols on a square where the outer cutoff is one. -/
lemma expansionOn (sm : BundleCalculus.Expected.smoothing) (ideal : BundleCalculus.Expected.ideal)
    {K : BundleKernel R D} {L : BundleKernel D R} {M : BundleKernel D D}
    (hk : Proper r K) (hl : Proper (-r) L) (hm : Product K L M)
    {a b c : MatrixSym n q q} (hw : W ≤ patch A i)
    (ha : LocalMatrixSymbol W r (diagonalKernel K i) a)
    (hb : LocalMatrixSymbol W (-r) (diagonalKernel L i) b)
    (hc : LocalMatrixSymbol W 0 (diagonalKernel M i) c)
    (χ : TestSpace (patch A i)) (hχ : ∀ t ∈ W, χ t = 1)
    (j k : Fin q) (N : ℕ) (hn : 1 ≤ N) :
    IsSymbol W (-(N : ℝ)) ((fun z => c z j k) - ∑ l,
      CompactComposition.expansion (fun z => a z j l) (fun z => b z l k) N) := by
  obtain ⟨ψ,hψ⟩ := compact_cutoff χ.hasCompactSupport χ.tsupport_subset
  obtain ⟨η,hη⟩ := compact_cutoff ψ.hasCompactSupport ψ.tsupport_subset
  have hp (t) (ht : t ∈ W) : ψ t = 1 :=
    (hψ t (subset_tsupport χ (show χ t ≠ 0 by rw [hχ _ ht]; exact one_ne_zero))).self_of_nhds
  have ht (t) (h : t ∈ tsupport ψ) : η t = 1 := (hη t h).self_of_nhds
  have he (t) (h : t ∈ W) : η t = 1 :=
    ht t (subset_tsupport ψ (show ψ t ≠ 0 by rw [hp _ h]; exact one_ne_zero))
  obtain ⟨B,hB,sB,e⟩ := farKernel hψ hk
  obtain ⟨H,hH,_,sH⟩ := ideal (K := B) (m := r) ⟨hB,(sm B).mpr sB r⟩ hl (.inl sB)
  have k' : EntrywiseKernel (IsProperPsi r) (locMat K i χ η) :=
    fun u v => localProper (hk.2.2 i u v) χ η
  have l' : EntrywiseKernel (IsProperPsi (-r)) (locMat L i ψ χ) :=
    fun u v => localProper (hl.2.2 i u v) ψ χ
  obtain ⟨P,hP,_,_,ep⟩ := matrixComposition k' l'
  obtain ⟨d,hd,ed,_⟩ := ep W a b hw (fun u v => localSymbol (ha u v) hχ he)
    (fun u v => localSymbol (hb u v) hp hχ)
  rw [add_neg_cancel] at hd ed
  have eq := compareKernel (K := diagonalKernel M i j k - diagonalKernel H i j k)
    (B := P j k) hw (fun u v hu hv => compareAction e hm hH hP ht j k u v
      (times_eq fun t h => hχ t (hu h)) (times_eq fun t h => hχ t (hv h)))
  have sd := comparison hw (hc j k) (hd j k) (sH.2 i j k) eq (-(N : ℝ))
  have se := ed j k N hn
  rw [zero_sub] at se
  simpa only [sub_add_sub_cancel] using symbol_add sd se

theorem error_conditional (comp : BundleCalculus.Expected.composition)
    (sm : BundleCalculus.Expected.smoothing) (ideal : BundleCalculus.Expected.ideal)
    (sub : InverseIdentityError.Expected.subtract) : Expected.error := by
  intro n q A D R r K L hk hl i V a b hv ha hb
  obtain ⟨⟨M,hm⟩,calcM⟩ := comp hk hl
  obtain ⟨hM,lead,_⟩ := calcM M hm
  rw [add_neg_cancel] at hM lead
  obtain ⟨c,hc,_⟩ := lead i V a b hv ha hb
  obtain ⟨F,hf,ef,sf⟩ := sub hM
  refine ⟨F,hf,⟨M,hm,ef⟩,⟨c,sf i V c hv hc,?_⟩,Conic.bundle.1 hf.2⟩
  intro j k N hn
  apply symbol_local
  intro C hC hcompact
  obtain ⟨X,hx,hcx,hxv⟩ := exists_compact_between hcompact V.isOpen hC
  let W : Opens (E n) := ⟨interior X,isOpen_interior⟩
  have hw : W ≤ V := interior_subset.trans hxv
  obtain ⟨χ,hχ⟩ := compact_cutoff (U := patch A i) hx (hxv.trans hv)
  exact ⟨W,hcx,expansionOn sm ideal hk hl hm (a := a) (b := b) (c := c) (hw.trans hv)
    (fun u v => restrict_local hw (ha u v)) (fun u v => restrict_local hw (hb u v))
    (fun u v => restrict_local hw (hc u v)) χ
    (fun t h => (hχ t (interior_subset h)).self_of_nhds) j k N hn⟩

end JointExpansions.AN19.InverseProductExpansion

theorem _root_.«JointExpansions».«AN19».«InverseProductExpansion».«error» : _root_.«JointExpansions».«AN19».«InverseProductExpansion».«Expected».«error» :=
  @_root_.«JointExpansions».«AN19».«InverseProductExpansion».«error_conditional» (@_root_.«JointExpansions».«AN19».«BundleCalculus».«composition») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«smoothing») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«ideal») (@_root_.«JointExpansions».«AN19».«InverseIdentityError».«subtract»)
