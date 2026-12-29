import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleProductSymbols
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_02

noncomputable section
open TopologicalSpace Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.BundleProductSymbols
open BundleCalculus _root_.JointExpansions.AN19.Composition
variable {n p q r : ℕ} {A : SmoothAtlas n} {D : FrameBundle A r} {B : FrameBundle A q}
  {R : FrameBundle A p} {m l : ℝ} {K : BundleKernel B R} {L : BundleKernel D B}
  {M : BundleKernel D R}

lemma symbol_mul {a : BundleCalculus.Field A p q} {b : BundleCalculus.Field A q r}
    (ha : Symbol B R m a) (hb : Symbol D B l b) :
    Symbol D R (m+l) (fun i z => a i z * b i z) := by
  constructor
  · intro i
    constructor
    · intro u v x hx ξ hξ t ht
      simp only [Matrix.mul_apply, Finset.smul_sum, Real.rpow_add ht]
      apply Finset.sum_congr rfl
      intro k _
      exact (congrArg₂ (· * ·) ((ha.1 i).1 u k x hx ξ hξ t ht)
        ((hb.1 i).1 k v x hx ξ hξ t ht)).trans (by simp only [smul_mul_assoc, mul_smul_comm, mul_smul]; exact smul_comm _ _ _)
    · intro u v
      simp only [Matrix.mul_apply]
      exact ContDiffOn.sum fun k _ => ((ha.1 i).2 u k).mul ((hb.1 i).2 k v)
  · intro i j t ht ξ hξ
    rw [Matrix.mul_assoc, hb.2 i j t ht ξ hξ, ← Matrix.mul_assoc,
      ha.2 i j t ht ξ hξ, Matrix.mul_assoc]

lemma ray_mul {a : MatrixSym n p q} {b : MatrixSym n q r} {x ξ : E n}
    {P : Matrix (Fin p) (Fin q) ℂ} {Q : Matrix (Fin q) (Fin r) ℂ}
    (ha : ∀ i j, Tendsto (Change.ray m (fun z => a z i j) x ξ) atTop (𝓝 (P i j)))
    (hb : ∀ i j, Tendsto (Change.ray l (fun z => b z i j) x ξ) atTop (𝓝 (Q i j)))
    (u v) : Tendsto (Change.ray (m+l) (fun z => (a z * b z) u v) x ξ)
      atTop (𝓝 ((P * Q) u v)) := by
  conv => rhs; arg 1; rw [Matrix.mul_apply]
  have h := tendsto_finsetSum Finset.univ (fun k _ => (ha u k).mul (hb k v))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Change.ray, Matrix.mul_apply, Finset.smul_sum, Real.rpow_add ht,
    mul_inv, mul_smul, smul_mul_assoc, mul_smul_comm]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

def LeadingLaw (m l : ℝ) (K : BundleKernel B R) (L : BundleKernel D B)
    (M : BundleKernel D R) : Prop :=
  ∀ i V a b, V ≤ patch A i → LocalMatrixSymbol V m (diagonalKernel K i) a →
    LocalMatrixSymbol V l (diagonalKernel L i) b →
    Leading V (m+l) (diagonalKernel M i) (fun z => a z * b z)

lemma principal_mul (law : LeadingLaw m l K L M)
    (hk : IsBundlePsi m K) (hl : IsBundlePsi l L) (hm : IsClassicalBundlePsi (m+l) M)
    {a b} (ha : Principal m K a) (hb : Principal l L b) :
    Principal (m+l) M (fun i z => a i z * b i z) := by
  refine ⟨symbol_mul ha.1 hb.1, ?_⟩
  intro i x hx ξ hξ u v c
  obtain ⟨V,f,hV,hf⟩ := Change.common_psi (hk.2 i) hx
  obtain ⟨W,g,hW,hg⟩ := Change.common_psi (hl.2 i) hx
  let T := patch A i ⊓ V ⊓ W
  have ht : x ∈ T := ⟨⟨hx,hV⟩,hW⟩
  obtain ⟨s,hs,he⟩ := law i T f g (le_trans inf_le_left inf_le_left)
    (fun j k => Change.left_mono (hf j k) (le_trans inf_le_left inf_le_right))
    (fun j k => Change.left_mono (hg j k) inf_le_right)
  obtain ⟨d,hd⟩ := Change.principal_exists (hm.2 i u v) hx ξ
  have lim := (Change.ray_principal (hs u v) ht hξ hd).sub (Change.ray_small (he u v).2 ht hξ)
  rw [sub_zero] at lim
  have other := ray_mul (a := f) (b := g) (P := a i (x,ξ)) (Q := b i (x,ξ))
    (fun j k => Change.ray_principal (hf j k) hV hξ ((ha.2 i x hx ξ hξ j k _).2 rfl))
    (fun j k => Change.ray_principal (hg j k) hW hξ ((hb.2 i x hx ξ hξ j k _).2 rfl)) u v
  have eq : d = (a i (x,ξ) * b i (x,ξ)) u v := by
    apply tendsto_nhds_unique lim
    apply other.congr'
    filter_upwards with t
    simp [Change.ray, smul_sub]
  dsimp only
  rw [← eq]
  exact ⟨fun h => h.unique hd hξ, fun h => h.symm ▸ hd⟩


variable {U V : Opens (E n)}

lemma model {H : MatrixKernel U p q} {a : MatrixSym n p q}
    (h : V ≤ U) (ha : LocalMatrixSymbol V m H a) :
    ∃ P : MatrixKernel V p q, EntrywiseKernel (IsProperPsi m) P ∧
      LocalMatrixSymbol V m P a ∧
      ∀ i j, IsSmoothingKernel (Change.restrictK (H i j) h - P i j) := by
  obtain ⟨χ,hχ⟩ := ProperAction.cutoff V
  have e (i j) : HasLeftSymbol m (Change.restrictK (H i j) h) (fun z => a z i j) := by
    obtain ⟨F,⟨_,eq⟩,hf⟩ := ha i j
    have : Change.restrictK (H i j) h = F := ContinuousLinearMap.ext fun φ =>
      (Change.restrictK_apply _ _ _).trans (eq φ)
    rwa [this]
  choose P _ hp hs using fun i j => ProperAction.quantize (e i j).1 χ hχ
  exact ⟨P,hp,fun i j => ⟨P i j,⟨le_rfl,fun _ => rfl⟩,hs i j⟩,
    fun i j => ProperAction.unique (e i j) (hs i j)⟩

lemma transfer {F : Kernel U} {G : Kernel V} {a : Sym n} (h : V ≤ U)
    (he : IsSmoothingKernel (Change.restrictK F h - G))
    (ha : HasLocalLeftSymbol V m G a) : HasLocalLeftSymbol V m F a := by
  obtain ⟨Q,⟨_,eq⟩,hs,H,hH,hQ⟩ := ha
  have : G = Q := ContinuousLinearMap.ext fun φ => eq φ
  subst Q
  refine ⟨Change.restrictK F h,⟨h,fun φ => (Change.restrictK_apply _ _ _).symm⟩,
    hs,H,hH,?_⟩
  have e := ProperCalculus.smoothing_sub he
    (ProperCalculus.smoothing_sub (ProperCalculus.smoothing_sub hQ hQ) hQ)
  simpa only [sub_self,zero_sub,sub_neg_eq_add,sub_add_sub_cancel] using e

def Comparison (m l : ℝ) (K : BundleKernel B R) (L : BundleKernel D B)
    (M : BundleKernel D R) : Prop :=
  ∀ i (V : Opens (E n)) (h : V ≤ patch A i) (P : MatrixKernel V p q)
    (Q : MatrixKernel V q r) (T : MatrixKernel V p r),
    EntrywiseKernel (IsProperPsi m) P → EntrywiseKernel (IsProperPsi l) Q →
    (∀ u v, IsSmoothingKernel (Change.restrictK (diagonalKernel K i u v) h - P u v)) →
    (∀ u v, IsSmoothingKernel (Change.restrictK (diagonalKernel L i u v) h - Q u v)) →
    MatrixProduct P Q T → EntrywiseKernel (IsProperPsi (m+l)) T → ∀ u v,
      IsSmoothingKernel (Change.restrictK (diagonalKernel M i u v) h - T u v)

lemma composeSymbols (hc : Comparison m l K L M) (i : A.Index)
    {a : MatrixSym n p q} {b : MatrixSym n q r} (h : V ≤ patch A i)
    (ha : LocalMatrixSymbol V m (diagonalKernel K i) a)
    (hb : LocalMatrixSymbol V l (diagonalKernel L i) b) :
    ∃ c : MatrixSym n p r, LocalMatrixSymbol V (m+l) (diagonalKernel M i) c ∧
      (∀ u v, (fun z => (a z * b z) u v) ∈ LeadingSymbol V (m+l) (fun z => c z u v)) ∧
      (EntrywiseSym (ClassicalSymbol V m) a → EntrywiseSym (ClassicalSymbol V l) b →
        EntrywiseSym (ClassicalSymbol V (m+l)) c) := by
  obtain ⟨P,hP,hf,ep⟩ := model h ha
  obtain ⟨Q,hQ,hg,eq⟩ := model h hb
  obtain ⟨T,ht,hT,_,hs⟩ := matrixComposition hP hQ
  obtain ⟨c,he,_,hl,hcl⟩ := hs V a b le_rfl hf hg
  exact ⟨c,fun u v => transfer h (hc i V h P Q T hP hQ ep eq ht hT u v) (he u v),hl,hcl⟩

lemma diagonal_smooth (ho : BundleSmoothOffDiagonal M) (i : A.Index) (u v) :
    SmoothOffDiagonal (diagonalKernel M i u v) := by
  obtain ⟨f,hf,ef⟩ := ho i i u v
  have sub : {z : E n × E n | z ∈ kernelDomain (patch A i) ∧ z.1 ≠ z.2} ⊆
      {z | z ∈ rectangle (patch A i) (patch A i) ∧
        (A.chart i).symm z.1 ≠ (A.chart i).symm z.2} := by
    intro z hz
    exact ⟨hz.1,fun e => hz.2 ((A.chart i).symm.injOn hz.1.1 hz.1.2 e)⟩
  exact ⟨f,hf.mono sub,fun φ hφ => ef φ (hφ.trans sub)⟩

lemma order (hc : Comparison m l K L M) (ho : BundleSmoothOffDiagonal M)
    (hk : IsBundlePsi m K) (hl : IsBundlePsi l L) : IsBundlePsi (m+l) M := by
  refine ⟨ho,fun i u v => Change.psi_of_left (diagonal_smooth ho i u v) ?_⟩
  intro x hx
  obtain ⟨V,f,hV,hf⟩ := Change.common_psi (hk.2 i) hx
  obtain ⟨W,g,hW,hg⟩ := Change.common_psi (hl.2 i) hx
  let T := patch A i ⊓ V ⊓ W
  have ht : x ∈ T := ⟨⟨hx,hV⟩,hW⟩
  obtain ⟨c,hs,_⟩ := composeSymbols hc i (V := T) (a := f) (b := g)
    (le_trans inf_le_left inf_le_left)
    (fun j k => Change.left_mono (hf j k) (le_trans inf_le_left inf_le_right))
    (fun j k => Change.left_mono (hg j k) inf_le_right)
  exact ⟨T,_,ht,hs u v⟩

lemma classicalOrder (hc : Comparison m l K L M) (hm : IsBundlePsi (m+l) M)
    (hk : IsClassicalBundlePsi m K) (hl : IsClassicalBundlePsi l L) :
    IsClassicalBundlePsi (m+l) M := by
  refine ⟨hm.1,fun i u v => ⟨hm.2 i u v,?_⟩⟩
  intro x hx
  obtain ⟨V,f,hV,hf,cf⟩ := Change.common_symbols (hk.2 i) hx
  obtain ⟨W,g,hW,hg,cg⟩ := Change.common_symbols (hl.2 i) hx
  let T := patch A i ⊓ V ⊓ W
  have ht : x ∈ T := ⟨⟨hx,hV⟩,hW⟩
  have tv : T ≤ V := le_trans inf_le_left inf_le_right
  have tw : T ≤ W := inf_le_right
  obtain ⟨c,hs,_,cc⟩ := composeSymbols hc i (V := T) (a := f) (b := g)
    (le_trans inf_le_left inf_le_left)
    (fun j k => Change.left_mono (hf j k) tv) (fun j k => Change.left_mono (hg j k) tw)
  exact ⟨T,ht,_,hs u v,cc (fun j k => classical_mono tv (cf j k))
    (fun j k => classical_mono tw (cg j k)) u v⟩


def LocalComparison : Prop :=
  ∀ {n p q r : ℕ} {A : SmoothAtlas n} {D : FrameBundle A r} {B : FrameBundle A q}
    {R : FrameBundle A p} {m l : ℝ} {K : BundleKernel B R} {L : BundleKernel D B},
    Cutoffs A → Proper m K → Proper l L → ∀ M, Product K L M →
    BundleProperlySupported M → BundleSmoothOffDiagonal M ∧ Comparison m l K L M

theorem laws_of_comparison (loc : LocalComparison) : Expected.laws := by
  intro n p q r A D B R m l K L C hk hl M prod supp
  obtain ⟨ho,hc⟩ := loc C hk hl M prod supp
  have hm := order hc ho hk.2 hl.2
  have law : LeadingLaw m l K L M := by
    intro i V a b h ha hb
    obtain ⟨c,hs,he,_⟩ := composeSymbols hc i h ha hb
    exact ⟨c,hs,he⟩
  refine ⟨hm,law,fun ck cl => ?_⟩
  have cm := classicalOrder hc hm ck cl
  exact ⟨cm,fun _ _ => principal_mul law hk.2 hl.2 cm⟩

open MeasureTheory Set
open scoped Manifold
private abbrev Base (n : ℕ) := E n × E n

-- Adapted from the split parent draft to compare representations on rectangles.
private theorem testInt {D : Opens (Base n)} {W : Set (Base n)} (ho : IsOpen W)
    {f : Base n → ℂ} (h : ContinuousOn f W)
    (φ : TestFunction D ℂ ⊤) (hs : tsupport φ ⊆ W) :
    Integrable (fun z => f z * φ z) ((euclideanVolume n).prod (euclideanVolume n)) := by
  unfold euclideanVolume
  refine Continuous.integrable_of_hasCompactSupport ?_
    (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right)
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport φ
  · exact (h.continuousAt (ho.mem_nhds (hs hz))).mul φ.continuous.continuousAt
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
    simp [image_eq_zero_of_notMem_tsupport hw]

private theorem localUnique {D : Opens (Base n)} {W : Set (Base n)} (ho : IsOpen W)
    (hs : W ⊆ D) {f g : Base n → ℂ} (hf : ContinuousOn f W) (hg : ContinuousOn g W)
    (he : ∀ φ : TestFunction D ℂ ⊤, tsupport φ ⊆ W →
      (∫ z, f z * φ z ∂(euclideanVolume n).prod (euclideanVolume n)) =
      (∫ z, g z * φ z ∂(euclideanVolume n).prod (euclideanVolume n))) :
    EqOn f g W := by
  let μ : Measure (Base n) := volume.prod volume
  have ae : ∀ᵐ x ∂μ, x ∈ W → (f - g) x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hf.sub hg).locallyIntegrableOn ho.measurableSet)
    intro u hu hc ht
    let φ : TestFunction D ℂ ⊤ := ⟨_,Complex.ofRealCLM.contDiff.comp hu,
      hc.comp_left (map_zero _),(tsupport_comp_subset (map_zero _) u).trans (ht.trans hs)⟩
    have sub : tsupport φ ⊆ W :=
      (tsupport_comp_subset (map_zero Complex.ofRealCLM) u).trans ht
    have e := sub_eq_zero.mpr (he φ sub)
    rw [← integral_sub (testInt ho hf φ sub) (testInt ho hg φ sub)] at e
    rw [← e]
    apply integral_congr_ae
    filter_upwards with x
    change u x • (f x - g x) = f x * (u x : ℂ) - g x * (u x : ℂ)
    rw [Complex.real_smul,mul_comm,sub_mul]
  apply Measure.eqOn_open_of_ae_eq (μ := μ) _ ho hf hg
  exact (ae_restrict_iff' ho.measurableSet).mpr (ae.mono fun x h hx => sub_eq_zero.mp (h hx))

variable {Ω : Opens (Base n)}

def RegularAt (H : TestFunction Ω ℂ ⊤ →L[ℂ] ℂ) (z : Base n) : Prop :=
  ∃ (W : Set (Base n)) (f : Base n → ℂ), IsOpen W ∧ z ∈ W ∧ ContDiffOn ℝ ∞ f W ∧
    ∀ φ : TestFunction Ω ℂ ⊤, tsupport φ ⊆ W →
      H φ = ∫ y, f y * φ y ∂(euclideanVolume n).prod (euclideanVolume n)

lemma glue {H : TestFunction Ω ℂ ⊤ →L[ℂ] ℂ} {S : Set (Base n)}
    (ho : IsOpen S) (hs : S ⊆ Ω) (h : ∀ z ∈ S, RegularAt H z) :
    ∃ f : Base n → ℂ, ContDiffOn ℝ ∞ f S ∧
      ∀ φ : TestFunction Ω ℂ ⊤, tsupport φ ⊆ S →
        H φ = ∫ z, f z * φ z ∂(euclideanVolume n).prod (euclideanVolume n) := by
  classical
  choose W f hw hx hf he using fun x : S => h x x.property
  let g := fun z => if hz : z ∈ S then f ⟨z,hz⟩ z else 0
  have eq (i : S) : EqOn g (f i) (S ∩ W i) := by
    intro z hz
    let j : S := ⟨z,hz.1⟩
    dsimp only [g]
    rw [dite_eq_left hz.1]
    exact localUnique ((ho.inter (hw i)).inter (hw j))
      (inter_subset_left.trans (inter_subset_left.trans hs))
      ((hf j).continuousOn.mono inter_subset_right)
      ((hf i).continuousOn.mono (inter_subset_left.trans inter_subset_right))
      (fun φ hφ => (he j φ (hφ.trans inter_subset_right)).symm.trans
        (he i φ (hφ.trans (inter_subset_left.trans inter_subset_right)))) ⟨hz,hx j⟩
  have hg : ContDiffOn ℝ ∞ g S := by
    intro z hz
    let i : S := ⟨z,hz⟩
    exact (((hf i).mono inter_subset_right).congr (eq i) |>.contDiffAt
      ((ho.inter (hw i)).mem_nhds ⟨hz,hx i⟩)).contDiffWithinAt
  refine ⟨g,hg,?_⟩
  intro φ hφ
  have cover : tsupport φ ⊆ ⋃ i, W i := fun z hz => mem_iUnion.mpr ⟨⟨z,hφ hz⟩, hx _⟩
  obtain ⟨s,hs'⟩ := φ.hasCompactSupport.elim_finite_subcover W hw cover
  have cov : tsupport φ ⊆ ⋃ i : s, W i.val := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hs' hz)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hzi⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, Base n))
    (isClosed_tsupport φ) (fun i : s => W i.val) (fun i => hw i.val) cov
  let ψ : s → TestFunction Ω ℂ ⊤ := fun i =>
    ⟨fun w => (ρ i w : ℂ) * φ w,
      (Complex.ofRealCLM.contDiff.comp (ρ i).contMDiff.contDiff).mul φ.contDiff,
      φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right,
      tsupport_mul_subset_right.trans φ.tsupport_subset⟩
  have supp (i : s) : tsupport (ψ i) ⊆ S ∩ W i.val :=
    subset_inter (tsupport_mul_subset_right.trans hφ) (tsupport_mul_subset_left.trans
      ((tsupport_comp_subset (map_zero Complex.ofRealCLM) (ρ i)).trans (hρ i)))
  have dec (w) : φ w = ∑ i, ψ i w := by
    change φ w = ∑ i : s, (ρ i w : ℂ) * φ w
    rw [← Finset.sum_mul,← Complex.ofReal_sum]
    by_cases hw' : w ∈ tsupport φ
    · have e : ∑ i : s, ρ i w = 1 := by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hw'
      rw [e,Complex.ofReal_one,one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hw']
  have e : φ = ∑ i, ψ i := by
    ext w
    change φ w = (FunLike.coeAddMonoidHom (TestFunction Ω ℂ ⊤) (Base n) ℂ (∑ i, ψ i)) w
    rw [map_sum,Finset.sum_apply]
    exact dec w
  conv => lhs; rw [e,map_sum]
  simp_rw [dec,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => testInt ho hg.continuousOn (ψ i)
    ((supp i).trans inter_subset_left))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he i.val _ ((supp i).trans inter_subset_right)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport (ψ i)
  · rw [eq i.val (supp i hz)]
  · simp [image_eq_zero_of_notMem_tsupport hz]


lemma smooth_difference {F : Kernel U} {G : Kernel V} (h : V ≤ U)
    (hf : SmoothOffDiagonal F) (hg : SmoothOffDiagonal G)
    (hd : ∀ x ∈ V, RegularAt (Change.restrictK F h - G) (x,x)) :
    IsSmoothingKernel (Change.restrictK F h - G) := by
  have reg : ∀ z ∈ kernelDomain V, RegularAt (Change.restrictK F h - G) z := by
    rintro ⟨x,y⟩ hz
    by_cases he : x = y
    · subst y
      exact hd x hz.1
    obtain ⟨f,cf,ef⟩ := hf
    obtain ⟨g,cg,eg⟩ := hg
    let W := {z : Base n | z ∈ kernelDomain V ∧ z.1 ≠ z.2}
    have hw : IsOpen W := (kernelDomain V).isOpen.inter isClosed_diagonal.isOpen_compl
    have sub : W ⊆ {z : Base n | z ∈ kernelDomain U ∧ z.1 ≠ z.2} :=
      fun _ hz' => ⟨⟨h hz'.1.1,h hz'.1.2⟩,hz'.2⟩
    refine ⟨W,f-g,hw,⟨hz,he⟩,(cf.mono sub).sub cg,?_⟩
    intro φ hφ
    rw [sub_apply, Change.restrictK_apply, ef _ (hφ.trans sub), eg φ hφ]
    change (∫ z, f z * φ z ∂(euclideanVolume n).prod (euclideanVolume n)) -
      (∫ z, g z * φ z ∂(euclideanVolume n).prod (euclideanVolume n)) = _
    rw [← integral_sub (testInt hw (cf.mono sub).continuousOn φ hφ)
      (testInt hw cg.continuousOn φ hφ)]
    simp only [Pi.sub_apply,sub_mul]
  obtain ⟨k,hk,ek⟩ := glue (kernelDomain V).isOpen (Subset.refl _) reg
  exact ⟨k,hk,fun φ => ek φ φ.tsupport_subset⟩

def Separated (M : BundleKernel D R) : Prop :=
  ∀ i j u v z, z ∈ rectangle (patch A i) (patch A j) →
    (A.chart i).symm z.1 ≠ (A.chart j).symm z.2 → RegularAt (M.val i j u v) z

lemma separated_smooth (h : Separated M) : BundleSmoothOffDiagonal M := by
  intro i j u v
  have hc : ContinuousOn (Prod.map (A.chart i).symm (A.chart j).symm)
      (rectangle (patch A i) (patch A j) : Set _) :=
    (A.chart i).continuousOn_symm.prodMap (A.chart j).continuousOn_symm
  exact glue (hc.isOpen_inter_preimage (rectangle (patch A i) (patch A j)).isOpen
    isClosed_diagonal.isOpen_compl) inter_subset_left (fun z hz => h i j u v z hz.1 hz.2)

def DiagonalComparison (m l : ℝ) (K : BundleKernel B R) (L : BundleKernel D B)
    (M : BundleKernel D R) : Prop :=
  ∀ i (V : Opens (E n)) (h : V ≤ patch A i) (P : MatrixKernel V p q)
    (Q : MatrixKernel V q r) (T : MatrixKernel V p r),
    EntrywiseKernel (IsProperPsi m) P → EntrywiseKernel (IsProperPsi l) Q →
    (∀ u v, IsSmoothingKernel (Change.restrictK (diagonalKernel K i u v) h - P u v)) →
    (∀ u v, IsSmoothingKernel (Change.restrictK (diagonalKernel L i u v) h - Q u v)) →
    MatrixProduct P Q T → EntrywiseKernel (IsProperPsi (m+l)) T → ∀ u v x, x ∈ V →
      RegularAt (Change.restrictK (diagonalKernel M i u v) h - T u v) (x,x)

lemma comparison_of_local (hs : Separated M) (hd : DiagonalComparison m l K L M) :
    BundleSmoothOffDiagonal M ∧ Comparison m l K L M := by
  have ho := separated_smooth hs
  refine ⟨ho,?_⟩
  intro i V h P Q T hp hq ep eq ht hT u v
  exact smooth_difference h (diagonal_smooth ho i u v) (hT u v).1.1
    (hd i V h P Q T hp hq ep eq ht hT u v)

open JointAnalysis.AN07 (splitCoords productOpen productSpan)

/-- Tensor tests determine the distribution even when the two patches differ. -/
lemma rectangle_ext {H J : RectangleTest U V →L[ℂ] ℂ}
    (he : ∀ (v : TestSpace U) (u : TestSpace V), H (productTest v u) = J (productTest v u)) :
    H = J := by
  let pull : TestFunction (productOpen U V) ℂ ⊤ →L[ℂ] RectangleTest U V :=
    pullTest (splitCoords n n).symm (by
      intro z hz
      change splitCoords n n ((splitCoords n n).symm z) ∈ (U : Set _) ×ˢ (V : Set _) at hz
      rw [ContinuousLinearEquiv.apply_symm_apply] at hz
      exact hz)
  have eq : EqOn (H.comp pull) (J.comp pull) (productSpan U V : Set _) := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨v,u,e⟩ := hψ
      have ep : pull ψ = productTest v u := by
        ext z
        change ψ ((splitCoords n n).symm z) = v z.1 * u z.2
        rw [e,ContinuousLinearEquiv.apply_symm_apply]
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ep,he]
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy]
    | smul _ _ _ hx => rw [map_smul,map_smul,hx]
  apply ContinuousLinearMap.ext
  intro φ
  let ψ : TestFunction (productOpen U V) ℂ ⊤ :=
    pullTest (D := rectangle U V) (splitCoords n n) (fun _ h => h) φ
  have e : pull ψ = φ := by
    ext z
    change φ (splitCoords n n ((splitCoords n n).symm z)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have d := eq.closure (H.comp pull).continuous (J.comp pull).continuous
    (JointAnalysis.AN11.OpenKernel.density U V ψ)
  simpa only [ContinuousLinearMap.comp_apply,e] using d

lemma regular_of_products {H : TestFunction Ω ℂ ⊤ →L[ℂ] ℂ}
    {x y : E n} (hx : x ∈ U) (hy : y ∈ V) (h : rectangle U V ≤ Ω)
    {f : Base n → ℂ} (hf : ContDiffOn ℝ ∞ f (rectangle U V : Set _))
    (he : ∀ (v : TestSpace U) (u : TestSpace V),
      H (TestFunction.monoCLM ℂ (productTest v u)) =
        ∫ z, f z * (v z.1 * u z.2) ∂(euclideanVolume n).prod (euclideanVolume n)) :
    RegularAt H (x,y) := by
  let J : RectangleTest U V →L[ℂ] ℂ :=
    TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ)
      ((volume : Measure (E n)).prod volume) f
  have ev (φ : RectangleTest U V) :
      J φ = ∫ z, f z * φ z ∂(euclideanVolume n).prod (euclideanVolume n) := by
    unfold J
    rw [TestFunction.integralAgainstBilinCLM_eq_integral
      (hf.continuousOn.locallyIntegrableOn (rectangle U V).isOpen.measurableSet)]
    exact integral_congr_ae (.of_forall fun z => mul_comm (φ z) (f z))
  have e : H.comp (TestFunction.monoCLM ℂ) = J :=
    rectangle_ext fun v u => (he v u).trans (ev (productTest v u)).symm
  refine ⟨_,f,(rectangle U V).isOpen,⟨hx,hy⟩,hf,?_⟩
  intro φ hφ
  let ψ : RectangleTest U V := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
  have ext : TestFunction.monoCLM ℂ ψ = φ := by
    apply TestFunction.ext
    intro z
    rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,h⟩]
    rfl
  have ee := DFunLike.congr_fun e ψ
  rw [ContinuousLinearMap.comp_apply,ext,ev] at ee
  exact ee


def single {s : ℕ} (a : Fin s) (v : TestSpace U) : Fin s → TestSpace U :=
  fun d => if d = a then v else 0

lemma test_zero_left (v : TestSpace V) : productTest (0 : TestSpace U) v = 0 := by
  ext z
  change (0 : ℂ) * v z.2 = 0
  exact zero_mul _

lemma test_zero_right (v : TestSpace U) : productTest v (0 : TestSpace V) = 0 := by
  ext z
  change v z.1 * (0 : ℂ) = 0
  exact mul_zero _

lemma action_row (i j : A.Index) (u : Tests A j q) (a : Fin p) (v : TestSpace (patch A i)) :
    bundleKernelAction K i j u (single a v) =
      ∑ b, K.val i j a b (productTest v (u b)) := by
  unfold bundleKernelAction
  rw [Finset.sum_eq_single a]
  · simp [single]
  · intro d _ hd
    simp [single,hd,test_zero_left]
  · simp

lemma action_entry (i j : A.Index) (b : Fin q) (u : TestSpace (patch A j))
    (a : Fin p) (v : TestSpace (patch A i)) :
    bundleKernelAction K i j (single b u) (single a v) =
      K.val i j a b (productTest v u) := by
  rw [action_row,Finset.sum_eq_single b]
  · simp [single]
  · intro d _ hd
    simp [single,hd,test_zero_right]
  · simp

lemma product_entry (prod : Product K L M) (j : A.Index) (b : Fin r)
    (u : TestSpace (patch A j)) :
    ∃ (N : ℕ) (s : Fin N → A.Index) (w : (k : Fin N) → Tests A (s k) q),
      (∀ i a (v : TestSpace (patch A i)), L.val i j a b (productTest v u) =
        testPairing (fun x => ∑ k, components B i (s k) (w k) x a) v) ∧
      ∀ i a (v : TestSpace (patch A i)), M.val i j a b (productTest v u) =
        ∑ k, ∑ d, K.val i (s k) a d (productTest v (w k d)) := by
  obtain ⟨⟨N,s,w,hw⟩,h⟩ := prod j (single b u)
  refine ⟨N,s,w,?_,?_⟩
  · intro i a v
    have e := hw i (single a v)
    rw [action_entry,Finset.sum_eq_single a] at e
    · simpa [single] using e
    · intro d _ hd
      simp [single,hd,testPairing]
    · simp
  · intro i a v
    rw [← action_entry,h N s w hw]
    exact Finset.sum_congr rfl fun k _ => action_row i (s k) (w k) a v

/-- An entrywise calculation on pairs of tests suffices to identify the whole product. -/
lemma product_unique {M' : BundleKernel D R} (prod : Product K L M)
    (prod' : Product K L M') (i j : A.Index) (a b) : M.val i j a b = M'.val i j a b := by
  apply rectangle_ext
  intro v u
  obtain ⟨N,s,w,hw⟩ := (prod j (single b u)).1
  rw [← action_entry,← action_entry,(prod j _).2 N s w hw,(prod' j _).2 N s w hw]

lemma self_jacobian {i : A.Index} {x : E n} (hx : x ∈ patch A i) :
    absJacobian (transition A i i) x = 1 := by
  have e : transition A i i =ᶠ[𝓝 x] id := by
    filter_upwards [(patch A i).isOpen.mem_nhds hx] with t ht
    exact (A.chart i).right_inv ht
  unfold absJacobian
  rw [e.fderiv_eq, fderiv_id]
  simp

lemma input_change (i j k : A.Index) (a : Fin p) (b : Fin q)
    (v : TestSpace (patch A i)) (u : TestSpace (patch A j))
    (hu : tsupport u ⊆ overlap A k j) (w : Tests A k q)
    (hw : ∀ d, ⇑(w d) = (overlap A j k).indicator (fun t =>
      B.S k j (transition A j k t) d b * u (transition A j k t))) :
    K.val i j a b (productTest v u) = ∑ d, K.val i k a d (productTest v (w d)) := by
  have hv : tsupport v ⊆ overlap A i i :=
    fun _ ht => ⟨v.tsupport_subset ht,(A.chart i).map_target (v.tsupport_subset ht)⟩
  have supp : tsupport (productTest v u) ⊆ overlap A i i ×ˢ overlap A k j := by
    refine Subset.trans ?_ (Set.prod_mono hv hu)
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro z hz
    change v z.1 * u z.2 ≠ 0 at hz
    exact ⟨subset_tsupport v (left_ne_zero_of_mul hz),subset_tsupport u (right_ne_zero_of_mul hz)⟩
  obtain ⟨ψ,he,eq⟩ := K.glue i j i k a b (productTest v u) supp
  have e (c d) : ψ c d = if a = c then productTest v (w d) else 0 := by
    apply TestFunction.ext
    rintro ⟨x,y⟩
    rw [he c d]
    by_cases hx : x ∈ overlap A i i
    · by_cases hy : y ∈ overlap A j k
      · rw [Set.indicator_of_mem (show (x,y) ∈ overlap A i i ×ˢ overlap A j k from ⟨hx,hy⟩)]
        have ex : transition A i i x = x := (A.chart i).right_inv hx.1
        by_cases h : a = c
        · rw [ite_eq_left h]
          change R.S i i x a c * B.S k j (transition A j k y) d b *
            (v (transition A i i x) * u (transition A j k y)) *
            (absJacobian (transition A i i) x : ℂ) = v x * w d y
          rw [hw d,Set.indicator_of_mem hy,R.unit i x hx.1, Matrix.one_apply,
            ite_eq_left h,ex,self_jacobian hx.1]
          push_cast
          ring
        · rw [ite_eq_right h]
          simp [R.unit i x hx.1,h]
      · rw [Set.indicator_of_notMem (fun h => hy h.2)]
        split
        · change 0 = v x * w d y
          rw [hw d,Set.indicator_of_notMem hy,mul_zero]
        · rfl
    · rw [Set.indicator_of_notMem (fun h => hx h.1)]
      split
      · change 0 = v x * w d y
        rw [image_eq_zero_of_notMem_tsupport (mt (@hv x) hx),zero_mul]
      · rfl
  rw [eq,Finset.sum_eq_single a]
  · simp [e]
  · intro c _ hc
    simp [e,Ne.symm hc]
  · simp


lemma transport_input (B : FrameBundle A q) (j k : A.Index) (b : Fin q)
    (u : TestSpace (patch A j)) (hu : tsupport u ⊆ overlap A k j) :
    ∃ w : Tests A k q, ∀ d, ⇑(w d) = (overlap A j k).indicator (fun t =>
      B.S k j (transition A j k t) d b * u (transition A j k t)) := by
  let F := transition A j k
  let G := transition A k j
  let C := G '' tsupport u
  have hc : IsCompact C := u.hasCompactSupport.image_of_continuousOn
    ((A.smooth k j).continuousOn.mono hu)
  have sub : C ⊆ overlap A j k := Set.image_subset_iff.mpr fun _ ht =>
    Change.ov_map k j (hu ht)
  let f (d : Fin q) := (overlap A j k).indicator (fun t => B.S k j (F t) d b * u (F t))
  have hs (d) : tsupport (f d) ⊆ C := by
    apply closure_minimal _ hc.isClosed
    intro t ht
    have ht' : t ∈ overlap A j k := by
      by_contra hn
      exact ht (indicator_of_notMem hn _)
    refine ⟨F t,subset_tsupport u ?_,Change.ov_inv j k t ht'⟩
    exact right_ne_zero_of_mul (show B.S k j (F t) d b * u (F t) ≠ 0 by
      simpa only [Function.mem_support,f,indicator_of_mem ht'] using ht)
  have smooth (d) : ContDiff ℝ ∞ (f d) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht : t ∈ overlap A j k
    · have ho := (Change.ov A j k).isOpen.mem_nhds ht
      have ht' : F t ∈ overlap A k j := Change.ov_map j k ht
      have hF : ContDiffAt ℝ ∞ F t := (A.smooth j k).contDiffAt ho
      have hB := (B.smooth k j d b).contDiffAt ((Change.ov A k j).isOpen.mem_nhds ht')
      apply ((hB.comp t hF).mul (u.contDiff.contDiffAt.comp t hF)).congr_of_eventuallyEq
      filter_upwards [ho] with s hs' using indicator_of_mem hs' _
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds (mt (@sub t) ht)] with s hs'
      exact image_eq_zero_of_notMem_tsupport (mt (@hs d s) hs')
  exact ⟨fun d => ⟨f d,smooth d,hc.of_isClosed_subset (isClosed_tsupport _) (hs d),
    (hs d).trans (sub.trans (Change.ov_le j k))⟩,fun _ => rfl⟩


/-- The finite set of middle patches depends only on the output compact.
The same sum is one on a neighborhood of every relevant input to K. -/
lemma finite_middle (C : Cutoffs A) (hk : BundleProperlySupported K)
    {X : Set A.Base} (hx : IsCompact X) :
    ∃ s : Finset C.I, ∀ z ∈ bundleKernelSupport K, z.1 ∈ X →
      ∀ᶠ y in 𝓝 z.2, (∑ k ∈ s, liftCut A (C.idx k) (C.outCut k) y) = 1 := by
  classical
  let Y := Prod.snd '' (bundleKernelSupport K ∩ Prod.fst ⁻¹' X)
  have hy : IsCompact Y := (hk.1 X hx).image continuous_snd
  let T := fun k => tsupport (liftCut A (C.idx k) (C.inCut k))
  have fin : {k | (T k ∩ Y).Nonempty}.Finite := C.finite.finite_nonempty_inter_compact hy
  refine ⟨fin.toFinset,?_⟩
  intro z hz hzX
  filter_upwards [C.finite.eventually_subset (fun _ => isClosed_tsupport _) z.2] with y hsub
  rw [← (C.unity y).tsum_eq]
  symm
  apply tsum_eq_sum
  intro k hk'
  by_contra ne
  have mem : y ∈ T k := by
    apply subset_tsupport
    change liftCut A (C.idx k) (C.inCut k) y ≠ 0
    by_cases h : y ∈ (A.chart (C.idx k)).source
    · rw [liftCut,indicator_of_mem h] at ne ⊢
      rw [(C.around k _ (subset_tsupport _ ne)).self_of_nhds]
      exact one_ne_zero
    · exact (ne (indicator_of_notMem h _)).elim
  exact hk' (fin.mem_toFinset.mpr ⟨z.2,hsub mem,⟨z,⟨hz,hzX⟩,rfl⟩⟩)

lemma local_vanish (K : BundleKernel B R) (i j : A.Index) (z : Base n)
    (hz : z ∈ rectangle (patch A i) (patch A j))
    (hn : ((A.chart i).symm z.1,(A.chart j).symm z.2) ∉ bundleKernelSupport K) :
    ∃ W : Set (Base n), IsOpen W ∧ z ∈ W ∧ ∀ a b (φ : RectangleTest (patch A i) (patch A j)),
      tsupport φ ⊆ W → K.val i j a b φ = 0 := by
  classical
  obtain ⟨k,l,D,hk,hl,ho,hd,_,he⟩ := not_not.mp hn
  let S := overlap A k i ×ˢ overlap A l j
  let F := Prod.map (transition A k i) (transition A l j)
  have hs : IsOpen S := (Change.ov A k i).isOpen.prod (Change.ov A l j).isOpen
  have hf : ContinuousOn F S :=
    (A.smooth k i).continuousOn.prodMap (A.smooth l j).continuousOn
  refine ⟨S ∩ F ⁻¹' D,hf.isOpen_inter_preimage hs ho,⟨⟨⟨hz.1,hk⟩,hz.2,hl⟩,hd⟩,?_⟩
  intro a b φ hφ
  have sub := hφ.trans inter_subset_left
  obtain ⟨ψ,ep,eq⟩ := K.glue i j k l a b φ sub
  rw [eq]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => he c d _ ?_
  have hc := φ.hasCompactSupport.image_of_continuousOn (hf.mono sub)
  refine Subset.trans (closure_minimal ?_ hc.isClosed) (image_subset_iff.mpr (hφ.trans inter_subset_right))
  intro t ht
  change ψ c d t ≠ 0 at ht
  rw [ep] at ht
  by_cases h : t ∈ overlap A i k ×ˢ overlap A j l
  · rw [indicator_of_mem h] at ht
    refine ⟨_,subset_tsupport φ (right_ne_zero_of_mul (left_ne_zero_of_mul ht)),?_⟩
    exact Prod.ext (Change.ov_inv i k t.1 h.1) (Change.ov_inv j l t.2 h.2)
  · exact (ht (indicator_of_notMem h _)).elim


lemma vanish (K : BundleKernel B R) (i j : A.Index) (a b)
    (φ : RectangleTest (patch A i) (patch A j))
    (h : ∀ z ∈ tsupport φ,
      ((A.chart i).symm z.1,(A.chart j).symm z.2) ∉ bundleKernelSupport K) :
    K.val i j a b φ = 0 := by
  let D := rectangle (patch A i) (patch A j)
  let S := {z : Base n | z ∈ D ∧
    ((A.chart i).symm z.1,(A.chart j).symm z.2) ∉ bundleKernelSupport K}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨W,hW,hw,e⟩ := local_vanish K i j z hz.1 hz.2
    filter_upwards [D.isOpen.mem_nhds hz.1,hW.mem_nhds hw] with t ht ht'
    refine ⟨ht,fun hn => hn ⟨i,j,W ∩ D,(A.chart i).map_target ht.1,
      (A.chart j).map_target ht.2,hW.inter D.isOpen,?_,inter_subset_right,
      fun _ _ _ hp => e _ _ _ (hp.trans inter_subset_left)⟩⟩
    rw [(A.chart i).right_inv ht.1,(A.chart j).right_inv ht.2]
    exact ⟨ht',ht⟩
  have sub : S ⊆ D := fun _ hz => hz.1
  have reg : ∀ z ∈ S, RegularAt (K.val i j a b) z := by
    intro z hz
    obtain ⟨W,hW,hw,e⟩ := local_vanish K i j z hz.1 hz.2
    exact ⟨W,fun _ => 0,hW,hw,contDiffOn_const,fun ψ hp => by simp [e a b ψ hp]⟩
  obtain ⟨f,hf,ef⟩ := glue ho sub reg
  have zero (z) (hz : z ∈ S) : f z = 0 := by
    obtain ⟨W,hW,hw,e⟩ := local_vanish K i j z hz.1 hz.2
    refine localUnique (D := D) (ho.inter hW) (inter_subset_left.trans sub)
      (hf.continuousOn.mono inter_subset_left) (continuousOn_const (c := (0:ℂ))) ?_
      (show z ∈ S ∩ W from ⟨hz,hw⟩)
    intro ψ hp
    rw [← ef ψ (hp.trans inter_subset_left),e a b ψ (hp.trans inter_subset_right)]
    simp
  have hs : tsupport φ ⊆ S := fun z hz => ⟨φ.tsupport_subset hz,h z hz⟩
  rw [ef φ hs]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport φ
  · exact mul_eq_zero_of_left (zero z (hs hz)) _
  · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hz)


structure Batch (A : SmoothAtlas n) where
  I : Type
  idx : I → A.Index
  outCut : (k : I) → TestSpace (patch A (idx k))
  pad : (k : I) → TestSpace (patch A (idx k))
  around : ∀ k t, t ∈ tsupport (outCut k) → pad k t = 1

def Covers (K : BundleKernel B R) (X : Set A.Base) (C : Batch A) (s : Finset C.I) : Prop :=
  ∀ z ∈ bundleKernelSupport K, z.1 ∈ X →
    ∀ᶠ y in 𝓝 z.2, (∑ k ∈ s, liftCut A (C.idx k) (C.outCut k) y) = 1

lemma cutoff_sum (C : Batch A)
    {X : Set A.Base} {s : Finset C.I} (hs : Covers K X C s) :
    ∀ (i j : A.Index) a b (v : TestSpace (patch A i))
      (u : TestSpace (patch A j)) (w : C.I → TestSpace (patch A j)),
      MapsTo (A.chart i).symm (tsupport v) X →
      (∀ k t, w k t = liftCut A (C.idx k) (C.outCut k) ((A.chart j).symm t) * u t) →
      K.val i j a b (productTest v u) =
        ∑ k ∈ s, K.val i j a b (productTest v (w k)) := by
  intro i j a b v u w hv hw
  rw [← map_sum,← sub_eq_zero,← map_sub]
  let φ := productTest v u - ∑ k ∈ s, productTest v (w k)
  have ev (z : Base n) : φ z = v z.1 *
      (u z.2 - (∑ k ∈ s, liftCut A (C.idx k) (C.outCut k) ((A.chart j).symm z.2)) * u z.2) := by
    let T := RectangleTest (patch A i) (patch A j)
    change v z.1 * u z.2 - (FunLike.coeAddMonoidHom T (Base n) ℂ
      (∑ k ∈ s, productTest v (w k))) z = _
    rw [map_sum,Finset.sum_apply]
    change v z.1 * u z.2 - ∑ k ∈ s, v z.1 * w k z.2 = _
    simp only [hw,Finset.sum_mul,mul_sub,Finset.mul_sum]
  apply vanish
  intro z hz hn
  have hz' := mem_closure_iff_frequently.mp (show z ∈ tsupport φ from hz)
  by_cases h : z.1 ∈ tsupport v
  · have hy := hs _ hn (hv h)
    apply hz'
    have ht := ((A.chart j).continuousAt_symm (φ.tsupport_subset hz).2).comp
      (continuous_snd.continuousAt (x := z))
    filter_upwards [ht.eventually hy] with t he
    change ¬ φ t ≠ 0
    simp only [Function.comp_apply] at he
    rw [ev,he,one_mul,sub_self,mul_zero]
    simp
  · apply hz'
    filter_upwards [((isClosed_tsupport v).isOpen_compl.preimage continuous_fst).mem_nhds
      (show z ∈ Prod.fst ⁻¹' (tsupport v)ᶜ from h)] with t ht
    change ¬ φ t ≠ 0
    rw [ev,image_eq_zero_of_notMem_tsupport (show t.1 ∉ tsupport v from ht),zero_mul]
    simp


lemma cut_test (j k : A.Index) (χ : TestSpace (patch A k)) (u : TestSpace (patch A j)) :
    ∃ w : TestSpace (patch A j), tsupport w ⊆ overlap A k j ∧
      ∀ t, w t = liftCut A k χ ((A.chart j).symm t) * u t := by
  let Y := (A.chart k).symm '' tsupport χ
  let f := fun t => liftCut A k χ ((A.chart j).symm t) * u t
  have hc : IsClosed Y := (χ.hasCompactSupport.image_of_continuousOn
    ((A.chart k).continuousOn_symm.mono χ.tsupport_subset)).isClosed
  have sub : tsupport f ⊆ tsupport u := tsupport_mul_subset_right
  have zero (t) (ht : (A.chart j).symm t ∉ Y) : f t = 0 := by
    unfold f liftCut
    by_cases h : (A.chart j).symm t ∈ (A.chart k).source
    · rw [indicator_of_mem h,image_eq_zero_of_notMem_tsupport
        (show A.chart k ((A.chart j).symm t) ∉ tsupport χ from
          fun hm => ht ⟨_,hm,(A.chart k).left_inv h⟩),zero_mul]
    · rw [indicator_of_notMem h,zero_mul]
  have supp : tsupport f ⊆ overlap A k j := by
    intro t ht
    have hj := u.tsupport_subset (sub ht)
    refine ⟨hj,?_⟩
    have mem : (A.chart j).symm t ∈ Y := by
      by_contra hn
      apply mem_closure_iff_frequently.mp ht
      filter_upwards [((A.chart j).continuousAt_symm hj).eventually
        (hc.isOpen_compl.mem_nhds hn)] with s hs
      exact fun h => h (zero s hs)
    obtain ⟨s,hs,eq⟩ := mem
    change (A.chart j).symm t ∈ (A.chart k).source
    exact eq ▸ (A.chart k).map_target (χ.tsupport_subset hs)
  have smooth : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht : t ∈ tsupport f
    · have ho := (Change.ov A k j).isOpen.mem_nhds (supp ht)
      have hF : ContDiffAt ℝ ∞ (transition A k j) t := (A.smooth k j).contDiffAt ho
      apply ((χ.contDiff.contDiffAt.comp t hF).mul u.contDiff.contDiffAt).congr_of_eventuallyEq
      filter_upwards [ho] with s hs
      exact congrArg (· * u s) (indicator_of_mem
        (show (A.chart j).symm s ∈ (A.chart k).source from hs.2) (fun x => χ (A.chart k x)))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds ht] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
  exact ⟨⟨f,smooth,u.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) sub,
    sub.trans u.tsupport_subset⟩,supp,fun _ => rfl⟩

lemma middle_expansion (C : Batch A)
    {X : Set A.Base} {s : Finset C.I} (hs : Covers K X C s) :
    ∀ (i j : A.Index) a b (v : TestSpace (patch A i))
      (u : TestSpace (patch A j)), MapsTo (A.chart i).symm (tsupport v) X →
      ∃ w : (k : C.I) → Tests A (C.idx k) q,
        (∀ k d t, w k d t = C.outCut k t *
          components B (C.idx k) j (single b u) t d) ∧
        K.val i j a b (productTest v u) =
          ∑ k ∈ s, ∑ d, K.val i (C.idx k) a d (productTest v (w k d)) := by
  have hs := cutoff_sum C hs
  intro i j a b v u hv
  choose f hf ef using fun k => cut_test j (C.idx k) (C.outCut k) u
  choose w hw using fun k => transport_input B j (C.idx k) b (f k) (hf k)
  refine ⟨w,?_,(hs i j a b v u f hv ef).trans (Finset.sum_congr rfl fun k _ =>
    input_change i j (C.idx k) a b v (f k) (hf k) (w k) (hw k))⟩
  intro k d t
  rw [hw k d]
  unfold components
  by_cases h : t ∈ overlap A j (C.idx k)
  · rw [indicator_of_mem h,indicator_of_mem h,ef]
    have e : (A.chart j).symm (transition A j (C.idx k) t) = (A.chart (C.idx k)).symm t :=
      (A.chart j).left_inv h.2
    rw [e,liftCut,indicator_of_mem ((A.chart (C.idx k)).map_target h.1),
      (A.chart (C.idx k)).right_inv h.1,Matrix.mulVec,dotProduct,Finset.sum_eq_single b]
    · simp [single]
      ring
    · intro c _ hc
      simp [single,hc]
    · simp
  · rw [indicator_of_notMem h,indicator_of_notMem h]
    simp


lemma component_sum (B : FrameBundle A q) (i j : A.Index) (w : Tests A j q) (x : E n) (d) :
    (∑ b, components B i j (single b (w b)) x d) = components B i j w x d := by
  unfold components
  by_cases h : x ∈ overlap A j i
  · simp only [indicator_of_mem h,Matrix.mulVec,dotProduct]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · simp [single]
    · intro c _ hc
      simp [single,hc]
    · simp
  · simp [indicator_of_notMem h]

lemma product_sum {ι : Type} [Fintype ι] (v : TestSpace U) (w : ι → TestSpace V) :
    productTest v (∑ i, w i) = ∑ i, productTest v (w i) := by
  ext z
  change v z.1 * (FunLike.coeAddMonoidHom (TestSpace V) (E n) ℂ (∑ i, w i)) z.2 =
    (FunLike.coeAddMonoidHom (RectangleTest U V) (Base n) ℂ (∑ i, productTest v (w i))) z
  rw [map_sum,map_sum,Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
  rfl

def testMul (v w : TestSpace U) : TestSpace U :=
  ⟨fun x => v x * w x,v.contDiff.mul w.contDiff,
    v.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left,
    tsupport_mul_subset_left.trans v.tsupport_subset⟩

lemma localized_product (C : Batch A)
    (prod : Product K L M) {X : Set A.Base} {s : Finset C.I} (hs : Covers K X C s) :
    ∀ (i j : A.Index) a b (v : TestSpace (patch A i))
      (u : TestSpace (patch A j)), MapsTo (A.chart i).symm (tsupport v) X →
      ∃ w : (k : C.I) → Tests A (C.idx k) q,
        (∀ k d (ψ : TestSpace (patch A (C.idx k))),
          testPairing (w k d) ψ =
            L.val (C.idx k) j d b (productTest (testMul (C.outCut k) ψ) u)) ∧
        M.val i j a b (productTest v u) =
          ∑ k ∈ s, ∑ d, K.val i (C.idx k) a d (productTest v (w k d)) := by
  have hs := middle_expansion C hs
  intro i j a b v u hv
  obtain ⟨N,t,f,ef,em⟩ := product_entry prod j b u
  choose g eg ek using fun (c : Fin N) (e : Fin q) => hs i (t c) a e v (f c e) hv
  let w : (k : C.I) → Tests A (C.idx k) q := fun k d => ∑ c, ∑ e, g c e k d
  refine ⟨w,?_,?_⟩
  · intro k d ψ
    rw [ef]
    apply integral_congr_ae
    filter_upwards with x
    have val : w k d x = C.outCut k x * ∑ c, components B (C.idx k) (t c) (f c) x d := by
      change (FunLike.coeAddMonoidHom (TestSpace (patch A (C.idx k))) (E n) ℂ
        (∑ c, ∑ e, g c e k d)) x = _
      simp only [map_sum,Finset.sum_apply]
      change (∑ c, ∑ e, g c e k d x) = _
      simp only [eg,← Finset.mul_sum,component_sum]
    rw [val]
    change _ = _ * (C.outCut k x * ψ x)
    ring
  · rw [em]
    simp only [w,product_sum,map_sum,ek]
    rw [show (∑ c, ∑ e, ∑ k ∈ s, ∑ d, K.val i (C.idx k) a d (productTest v (g c e k d))) =
      ∑ c, ∑ k ∈ s, ∑ e, ∑ d, K.val i (C.idx k) a d (productTest v (g c e k d))
      from Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun d c => ∑ e, K.val i (C.idx k) a d (productTest v (g c e k d)))]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm


open ProperCalculus
open private pairCLM pair_apply pair_ext from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

abbrev GlobalTest (n : ℕ) := TestSpace (⊤ : Opens (E n))
abbrev Form (n : ℕ) := GlobalTest n → GlobalTest n → ℂ

def Good (m : ℝ) (f : Form n) : Prop :=
  ∃ H : Kernel (⊤ : Opens (E n)), IsProperPsi m H ∧ f = kernelAction H

def Soft (f : Form n) : Prop := ∀ m, Good m f

def perform (f : Form n) (u : GlobalTest n) : GlobalTest n :=
  open Classical in if h : ∃ w : GlobalTest n, ∀ v : GlobalTest n, f u v = testPairing w v
    then h.choose else 0

lemma test_ext {w w' : TestSpace U} (h : ∀ v : TestSpace U, testPairing w v = testPairing w' v) :
    w = w' := pair_ext fun v => by rw [pair_apply,pair_apply,h]

lemma perform_eq {f : Form n} {u w : GlobalTest n}
    (h : ∀ v : GlobalTest n, f u v = testPairing w v) : perform f u = w := by
  have e : ∃ w : GlobalTest n, ∀ v : GlobalTest n, f u v = testPairing w v := ⟨w,h⟩
  unfold perform
  rw [dite_eq_left e]
  exact test_ext fun v => (e.choose_spec v).symm.trans (h v)

def compose (f g : Form n) : Form n := fun u v => f (perform g u) v

lemma compose_eq {F G H : Kernel (⊤ : Opens (E n))} (h : ProductKernel F G H) :
    compose (kernelAction F) (kernelAction G) = kernelAction H := by
  obtain ⟨P,T,ht,e⟩ := h
  funext u v
  rw [e,compose,perform_eq (ht.1 u)]

lemma Soft.realize {f : Form n} (h : Soft f) :
    ∃ H : Kernel (⊤ : Opens (E n)), IsSmoothingKernel H ∧ ProperlySupported H ∧ f = kernelAction H := by
  obtain ⟨H,hH,rfl⟩ := h 0
  refine ⟨H,ProperCalculus.smoothing.mp ?_,hH.2,rfl⟩
  intro m
  obtain ⟨J,hJ,e⟩ := h m
  have eq : H = J := kernel_ext fun u v => congrFun (congrFun e u) v
  exact eq.symm ▸ hJ.1

lemma Soft.left {f g : Form n} (hf : Soft f) (hg : Good m g) : Soft (compose f g) := by
  obtain ⟨F,hF,pF,rfl⟩ := hf.realize
  obtain ⟨G,hG,rfl⟩ := hg
  obtain ⟨_,H,_,e,_,_,hp,hs⟩ := ideal hG pF (ProperCalculus.smoothing.mpr hF)
  exact fun l => ⟨H,⟨hs l,hp⟩,compose_eq e⟩

lemma Soft.right {f g : Form n} (hf : Good m f) (hg : Soft g) : Soft (compose f g) := by
  obtain ⟨G,hG,pG,rfl⟩ := hg.realize
  obtain ⟨F,hF,rfl⟩ := hf
  obtain ⟨H,_,e,_,hp,hs,_⟩ := ideal hF pG (ProperCalculus.smoothing.mpr hG)
  exact fun l => ⟨H,⟨hs l,hp⟩,compose_eq e⟩

def clip (a : TestSpace U) (u : GlobalTest n) : TestSpace U :=
  ⟨fun x => u x * a x,u.contDiff.mul a.contDiff,
    a.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right,
    tsupport_mul_subset_right.trans a.tsupport_subset⟩

abbrev Rect (U V : Opens (E n)) := RectangleTest U V →L[ℂ] ℂ

def piece (H : Rect U V) (a : TestSpace U) (b : TestSpace V) : Form n :=
  fun u v => H (productTest (clip a v) (clip b u))

def rectClip (a : TestSpace U) (b : TestSpace V) (φ : KernelTest (⊤ : Opens (E n))) :
    RectangleTest U V :=
  ⟨fun z => (a z.1 * b z.2) * φ z,
   ((a.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd)).mul φ.contDiff,
   φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right,
   tsupport_mul_subset_left.trans ((show tsupport (productTest a b) ⊆ tsupport a ×ˢ tsupport b from
     closure_minimal (fun _ hz => ⟨subset_tsupport a (left_ne_zero_of_mul hz),
       subset_tsupport b (right_ne_zero_of_mul hz)⟩) ((isClosed_tsupport _).prod (isClosed_tsupport _))).trans
     (Set.prod_mono a.tsupport_subset b.tsupport_subset))⟩

lemma piece_good {H : Rect U V} {a : TestSpace U} {b : TestSpace V}
    {J : Kernel (⊤ : Opens (E n))} (hj : IsPsi m J)
    (e : ∀ φ, J φ = H (rectClip a b φ)) : Good m (piece H a b) := by
  have sub : kernelSupport J ⊆ tsupport a ×ˢ tsupport b := by
    intro z hz
    by_contra hn
    apply hz.2
    refine ⟨(tsupport a ×ˢ tsupport b)ᶜ,⟨((isClosed_tsupport _).prod
      (isClosed_tsupport _)).isOpen_compl,fun _ _ => ⟨trivial,trivial⟩,?_⟩,hn⟩
    intro φ hφ
    have hz' : rectClip a b φ = 0 := by
      ext t
      change a t.1 * b t.2 * φ t = 0
      by_contra h
      have he := left_ne_zero_of_mul h
      exact hφ (subset_tsupport φ (right_ne_zero_of_mul h))
        ⟨subset_tsupport a (left_ne_zero_of_mul he),subset_tsupport b (right_ne_zero_of_mul he)⟩
    rw [e,hz',map_zero]
  have hc : IsCompact (kernelSupport J) := by
    have h := ProperAction.compact_support_piece (K := J) (a.hasCompactSupport.prod b.hasCompactSupport)
      (fun _ _ => ⟨trivial,trivial⟩)
    rwa [inter_eq_self_of_subset_left sub] at h
  refine ⟨J,⟨hj,fun C _ hC => ⟨hc.inter_right (hC.isClosed.preimage continuous_fst),
    hc.inter_right (hC.isClosed.preimage continuous_snd)⟩⟩,?_⟩
  funext u v
  unfold piece kernelAction
  rw [e]
  congr 1
  ext z
  change v z.1 * a z.1 * (u z.2 * b z.2) = a z.1 * b z.2 * (v z.1 * u z.2)
  ring


open KernelLimit AmplitudeReduction

lemma rect_supp (a : TestSpace U) (b : TestSpace V) (φ : KernelTest (⊤ : Opens (E n))) :
    tsupport (rectClip a b φ) ⊆ tsupport a ×ˢ tsupport b := by
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro z hz
  change a z.1 * b z.2 * φ z ≠ 0 at hz
  have h := left_ne_zero_of_mul hz
  exact ⟨subset_tsupport a (left_ne_zero_of_mul h),subset_tsupport b (right_ne_zero_of_mul h)⟩

lemma diagonal_piece {H : Kernel U} (hh : IsPsi m H) (a b : TestSpace U) :
    Good m (piece H a b) := by
  obtain ⟨p,L,hp,hL,e⟩ := ProperAction.compact_representation hh
    (a.hasCompactSupport.prod b.hasCompactSupport) (Set.prod_mono a.tsupport_subset b.tsupport_subset)
  let c := fun z : Base n => a z.1 * b z.2
  have hc : ContDiff ℝ ∞ c := (a.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd)
  have hs : Function.support c ⊆ tsupport a ×ˢ tsupport b :=
    fun _ h => ⟨subset_tsupport _ (left_ne_zero_of_mul h),subset_tsupport _ (right_ne_zero_of_mul h)⟩
  have hq := (scale_supported hc (IsCompact.union a.hasCompactSupport b.hasCompactSupport)
    (Set.union_subset a.tsupport_subset b.tsupport_subset)
    (hs.trans (Set.prod_mono Set.subset_union_left Set.subset_union_right)) hp).1
  obtain ⟨J,hJ,_⟩ := distributionLimit (U := ⊤) hq
  obtain ⟨f,hf,ef,_⟩ := regular hq hJ
  refine piece_good (J := J) ⟨⟨f,hf,ef⟩,fun x hx =>
    ⟨⊤,hx,J,⟨le_rfl,fun _ => rfl⟩,_,hq,hJ⟩⟩ ?_
  intro φ
  refine Eq.trans ?_ (e _ (rect_supp a b φ)).symm
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  apply tendsto_nhds_unique (hJ χ hχ φ)
  apply (hL χ hχ (rectClip a b φ)).congr'
  filter_upwards with ε
  apply integral_congr_ae
  filter_upwards with z
  have eq : cutoffKernel (scaleBase c p) χ ε z = c z * cutoffKernel p χ ε z := by
    unfold cutoffKernel inverseFourier
    change _ * (∫ ξ, _ * (c z * p (z.1,z.2,ξ) * χ (ε • ξ)) ∂euclideanVolume n) = _
    rw [mul_left_comm (c z),← integral_const_mul (c z)]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    ring
  rw [eq]
  change _ * (c z * φ z) = _
  ring

lemma smooth_piece {H : Rect U V} {a : TestSpace U} {b : TestSpace V}
    {S : Set (Base n)} {f : Base n → ℂ} (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (e : ∀ φ : RectangleTest U V, tsupport φ ⊆ S →
      H φ = ∫ z, f z * φ z ∂(euclideanVolume n).prod (euclideanVolume n))
    (hs : tsupport a ×ˢ tsupport b ⊆ S) : Soft (piece H a b) := by
  let g := fun z : Base n => f z * (a z.1 * b z.2)
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport a ×ˢ tsupport b
    · exact (hf.contDiffAt (ho.mem_nhds (hs hz))).mul
        ((a.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd)).contDiffAt
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [((isClosed_tsupport a).prod (isClosed_tsupport b)).isOpen_compl.mem_nhds hz]
        with t ht
      have h : a t.1 * b t.2 = 0 := by
        by_contra hn
        exact ht ⟨subset_tsupport a (left_ne_zero_of_mul hn),subset_tsupport b (right_ne_zero_of_mul hn)⟩
      simp [g,h]
  have hJ : IsSmoothingKernel (smoothKernel (⊤ : Opens (E n)) g) :=
    ⟨g,hg.contDiffOn,smoothKernel_apply hg.contDiffOn⟩
  intro l
  apply piece_good (psi_of_smooth hJ l)
  intro φ
  rw [smoothKernel_apply hg.contDiffOn,e _ ((rect_supp a b φ).trans hs)]
  apply integral_congr_ae
  filter_upwards with z
  exact mul_assoc _ _ _


variable {f g f' g' : Form n}

lemma Soft.add (hf : Soft f) (hg : Soft g) : Soft (f + g) := by
  intro l
  obtain ⟨F,hF,rfl⟩ := hf l
  obtain ⟨G,hG,rfl⟩ := hg l
  exact ⟨F+G,⟨psi_add hF.1 hG.1,proper_add hF.2 hG.2⟩,rfl⟩

lemma Soft.neg (hf : Soft f) : Soft (-f) := by
  obtain ⟨F,hF,pF,rfl⟩ := hf.realize
  have he : kernelSupport (-F) = kernelSupport F := by
    simp [kernelSupport]
  have hp : ProperlySupported (-F) := by
    intro C h hc
    rw [he]
    exact pF C h hc
  have hs : IsSmoothingKernel (-F) := by
    simpa using smoothing_sub (smoothing.mp (fun _ => psi_zero)) hF
  exact fun l => ⟨-F,⟨psi_of_smooth hs l,hp⟩,rfl⟩

lemma Soft.sub (hf : Soft f) (hg : Soft g) : Soft (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma soft_zero : Soft (0 : Form n) := fun _ => ⟨0,⟨psi_zero,proper_zero⟩,rfl⟩

lemma soft_sum {ι : Type} {s : Finset ι} {f : ι → Form n}
    (h : ∀ i ∈ s, Soft (f i)) : Soft (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (soft_zero (n := n))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma Good.eval (hf : Good m f) (u v) : f u v = testPairing (perform f u) v := by
  obtain ⟨F,hF,rfl⟩ := hf
  obtain ⟨_,_,T,_,ht,_⟩ := ProperAction.actions hF
  rw [perform_eq (ht.1 u), ht.1]

lemma perform_sub (hf : Good m f) (hg : Good l g) (u) :
    perform (f-g) u = perform f u - perform g u := by
  apply perform_eq
  intro v
  rw [Pi.sub_apply,Pi.sub_apply,hf.eval,hg.eval,← pair_apply,← pair_apply,← pair_apply,map_sub]

lemma compose_congr (_hf : Good m f) (hg : Good l g)
    (hf' : Good m f') (hg' : Good l g') (df : Soft (f-f')) (dg : Soft (g-g')) :
    Soft (compose f g - compose f' g') := by
  have eq : compose f g - compose f' g' = compose (f-f') g + compose f' (g-g') := by
    funext u v
    simp only [Pi.sub_apply,Pi.add_apply,compose,perform_sub hg hg']
    obtain ⟨H,hH,rfl⟩ := hf'
    have h : kernelTensor v (perform g u - perform g' u) =
        kernelTensor v (perform g u) - kernelTensor v (perform g' u) := by
      ext z
      exact mul_sub (v z.1) (perform g u z.2) (perform g' u z.2)
    unfold kernelAction
    rw [h,map_sub]
    abel
  rw [eq]
  exact (df.left hg).add (Soft.right hf' dg)

lemma piece_sub {H J : Rect U V} (a : TestSpace U) (b : TestSpace V) :
    piece (H-J) a b = piece H a b - piece J a b := rfl

lemma piece_diff {H J : Kernel U} (h : IsSmoothingKernel (H-J)) (a b : TestSpace U) :
    Soft (piece H a b - piece J a b) :=
  fun l => diagonal_piece (psi_of_smooth h l) a b

lemma piece_restrict {H : Kernel U} (h : V ≤ U) (a b : TestSpace V) :
    piece (Change.restrictK H h) a b =
    piece H (TestFunction.monoCLM ℂ a) (TestFunction.monoCLM ℂ b) := by
  funext u v
  unfold piece
  refine (Change.restrictK_apply H h (productTest (clip a v) (clip b u))).trans ?_
  congr 1
  ext z
  change v z.1 * a z.1 * (u z.2 * b z.2) =
    v z.1 * TestFunction.monoCLM ℂ a z.1 * (u z.2 * TestFunction.monoCLM ℂ b z.2)
  rw [TestFunction.monoCLM_apply,TestFunction.monoCLM_apply,
    ite_eq_left ⟨le_rfl,h⟩,ite_eq_left ⟨le_rfl,h⟩]


lemma padded {a b : TestSpace U} (h : ∀ t ∈ tsupport a, b t = 1)
    {H : Rect U V} {u : GlobalTest n} {c : TestSpace V} {w : TestSpace U}
    (hw : ∀ ψ : TestSpace U, testPairing w ψ = H (productTest (testMul a ψ) (clip c u))) :
    clip b (perform (piece H a c) u) = w := by
  let w' : GlobalTest n := ⟨w,w.contDiff,w.hasCompactSupport,fun _ _ => trivial⟩
  obtain ⟨d,hd⟩ := ProperAction.compact_cutoff (U := U)
    (IsCompact.union a.hasCompactSupport w.hasCompactSupport) (Set.union_subset a.tsupport_subset w.tsupport_subset)
  have e : perform (piece H a c) u = w' := by
    apply perform_eq
    intro v
    refine Eq.trans ?_ ((hw (clip d v)).symm.trans ?_)
    · unfold piece
      have : clip a v = testMul a (clip d v) := by
        ext x
        change v x * a x = a x * (v x * d x)
        by_cases hx : x ∈ tsupport a
        · rw [(hd x (.inl hx)).self_of_nhds,mul_one,mul_comm]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      rw [this]
    · apply integral_congr_ae
      filter_upwards with x
      change w x * (v x * d x) = w x * v x
      by_cases hx : x ∈ tsupport w
      · rw [(hd x (.inr hx)).self_of_nhds,mul_one]
      · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [e]
  apply test_ext
  intro v
  have he : testMul a (testMul b v) = testMul a v := by
    ext t
    change a t * (b t * v t) = a t * v t
    by_cases ht : t ∈ tsupport a
    · rw [h t ht,one_mul]
    · simp [image_eq_zero_of_notMem_tsupport ht]
  rw [hw,← he,← hw]
  apply integral_congr_ae
  filter_upwards with t
  exact mul_assoc (w t) (b t) (v t)

def term (K : BundleKernel B R) (L : BundleKernel D B) (i j : A.Index)
    (a : Fin p) (b : Fin r) (v : TestSpace (patch A i)) (u : TestSpace (patch A j))
    (k : A.Index) (χ η : TestSpace (patch A k)) : Form n :=
  ∑ d, compose (piece (K.val i k a d) v η) (piece (L.val k j d b) χ u)

lemma expansion (prod : Product K L M) (i j : A.Index) (a : Fin p) (b : Fin r)
    (v : TestSpace (patch A i)) (u : TestSpace (patch A j))
    (C : Batch A) (s : Finset C.I)
    (hs : Covers K ((A.chart i).symm '' tsupport v) C s) :
    piece (M.val i j a b) v u =
      ∑ k ∈ s, term K L i j a b v u (C.idx k) (C.outCut k) (C.pad k) := by
  funext y x
  obtain ⟨w,hw,e⟩ := localized_product C prod hs i j a b (clip v x) (clip u y)
    (fun t ht => ⟨t,tsupport_mul_subset_right ht,rfl⟩)
  simp only [Finset.sum_apply,term,compose]
  refine e.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => ?_)
  change _ = K.val _ _ _ _ (productTest (clip v x) (clip (C.pad k) (perform _ _)))
  rw [padded (C.around k) (hw k d)]


def region (A : SmoothAtlas n) (i : A.Index) (a : TestSpace (patch A i)) : Set A.Base :=
  (A.chart i).symm '' tsupport a

lemma region_compact (A : SmoothAtlas n) (i : A.Index) (a : TestSpace (patch A i)) :
    IsCompact (region A i a) :=
  a.hasCompactSupport.image_of_continuousOn ((A.chart i).continuousOn_symm.mono a.tsupport_subset)

lemma away_piece (ho : BundleSmoothOffDiagonal K) {i j : A.Index}
    {v : TestSpace (patch A i)} {u : TestSpace (patch A j)}
    (hd : Disjoint (region A i v) (region A j u)) (a b) : Soft (piece (K.val i j a b) v u) := by
  obtain ⟨g,hg,e⟩ := ho i j a b
  have hc : ContinuousOn (Prod.map (A.chart i).symm (A.chart j).symm)
      (rectangle (patch A i) (patch A j) : Set _) :=
    (A.chart i).continuousOn_symm.prodMap (A.chart j).continuousOn_symm
  refine smooth_piece (hc.isOpen_inter_preimage (rectangle (patch A i) (patch A j)).isOpen
    isClosed_diagonal.isOpen_compl) hg e ?_
  intro z hz
  refine ⟨⟨v.tsupport_subset hz.1,u.tsupport_subset hz.2⟩,?_⟩
  exact fun he => Set.disjoint_left.mp hd ⟨z.1,hz.1,he⟩ ⟨z.2,hz.2,rfl⟩

def Batch.total (C : Batch A) (s : Finset C.I) (x : A.Base) :=
  ∑ k ∈ s, liftCut A (C.idx k) (C.outCut k) x

abbrev Batch.merge (C D : Batch A) : Batch A where
  I := C.I ⊕ D.I
  idx := Sum.elim C.idx D.idx
  outCut := fun k => match k with
    | .inl t => C.outCut t
    | .inr t => D.outCut t
  pad := fun k => match k with
    | .inl t => C.pad t
    | .inr t => D.pad t
  around := by
    rintro (t|t)
    · exact C.around t
    · exact D.around t

def widen (h : V ≤ U) (f : TestSpace V) : TestSpace U :=
  ⟨f,f.contDiff,f.hasCompactSupport,f.tsupport_subset.trans h⟩

lemma pad_away (A : SmoothAtlas n) (i : A.Index) (v : TestSpace (patch A i))
    {X : Set A.Base} (hx : IsCompact X) (hd : Disjoint (region A i v) X) :
    ∃ w : TestSpace (patch A i), (∀ t ∈ tsupport v, w t = 1) ∧ Disjoint (region A i w) X := by
  let D : Opens (E n) := ⟨(patch A i : Set _) ∩ (A.chart i).symm ⁻¹' Xᶜ,
    (A.chart i).continuousOn_symm.isOpen_inter_preimage (patch A i).isOpen hx.isClosed.isOpen_compl⟩
  have hs : tsupport v ⊆ D := fun t ht =>
    ⟨v.tsupport_subset ht,Set.disjoint_left.mp hd ⟨t,ht,rfl⟩⟩
  obtain ⟨w,hw⟩ := ProperAction.compact_cutoff v.hasCompactSupport hs
  exact ⟨widen (show D ≤ patch A i from inter_subset_left) w,fun t ht => (hw t ht).self_of_nhds,
    Set.disjoint_left.mpr (by rintro _ ⟨t,ht,rfl⟩; exact (w.tsupport_subset ht).2)⟩

lemma residual (C : Batch A) (s : Finset C.I) {X : Set A.Base}
    (hc : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, C.total s y = 1)
    (i : A.Index) (v : TestSpace (patch A i)) :
    ∃ w : TestSpace (patch A i), Disjoint (region A i w) X ∧
      ∀ x, liftCut A i w x = (1-C.total s x) * liftCut A i v x := by
  choose f _ hf using fun k => cut_test i (C.idx k) (C.outCut k) v
  let w := v - ∑ k ∈ s, f k
  have eq (t) : w t = (1-C.total s ((A.chart i).symm t)) * v t := by
    change v t - (FunLike.coeAddMonoidHom (TestSpace (patch A i)) (E n) ℂ (∑ k ∈ s, f k)) t = _
    rw [map_sum,Finset.sum_apply]
    change v t - ∑ k ∈ s, f k t = _
    simp only [hf,Batch.total,sub_mul,one_mul,Finset.sum_mul]
  refine ⟨w,Set.disjoint_left.mpr ?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩ hx
    apply mem_closure_iff_frequently.mp ht
    filter_upwards [((A.chart i).continuousAt_symm (w.tsupport_subset ht)).eventually (hc _ hx)]
      with y hy
    change ¬ w y ≠ 0
    simp [eq,hy]
  · intro x
    by_cases h : x ∈ (A.chart i).source
    · rw [liftCut,liftCut,indicator_of_mem h,indicator_of_mem h,eq,(A.chart i).left_inv h]
    · simp [liftCut,indicator_of_notMem h]

lemma remainder_batch (C : Batch A) (s : Finset C.I) {X : Set A.Base} (hx : IsCompact X)
    (hc : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, C.total s y = 1)
    (cuts : Cutoffs A) (hk : BundleProperlySupported K) :
    ∃ (E : Batch A) (t : Finset E.I), Covers K X (C.merge E) (s.disjSum t) ∧
      ∀ k, Disjoint (region A (E.idx k) (E.outCut k)) X ∧
        Disjoint (region A (E.idx k) (E.pad k)) X := by
  obtain ⟨t,ht⟩ := finite_middle cuts hk hx
  choose f hf ef using fun k => residual C s hc (cuts.idx k) (cuts.outCut k)
  choose g eg hg using fun k => pad_away A (cuts.idx k) (f k) hx (hf k)
  let E : Batch A := ⟨cuts.I,cuts.idx,f,g,eg⟩
  refine ⟨E,t,?_,fun k => ⟨hf k,hg k⟩⟩
  intro z hz hX
  filter_upwards [ht z hz hX] with y hy
  rw [Finset.sum_disjSum]
  change C.total s y + ∑ k ∈ t, liftCut A (cuts.idx k) (f k) y = 1
  simp only [ef,← Finset.mul_sum,hy,mul_one]; ring


lemma central (cuts : Cutoffs A) (hk : Proper m K) (hl : Proper l L) (prod : Product K L M)
    (i j : A.Index) (a : Fin p) (b : Fin r) (v : TestSpace (patch A i)) (u : TestSpace (patch A j))
    (C : Batch A) (s : Finset C.I)
    (hc : ∀ x ∈ region A i v ∪ region A j u, ∀ᶠ y in 𝓝 x, C.total s y = 1) :
    Soft (piece (M.val i j a b) v u -
      ∑ k ∈ s, term K L i j a b v u (C.idx k) (C.outCut k) (C.pad k)) := by
  obtain ⟨E,t,he,hd⟩ := remainder_batch C s
    ((region_compact A i v).union (region_compact A j u)) hc cuts hk.1
  rw [expansion prod i j a b v u (C.merge E) (s.disjSum t) (fun z hz hx => he z hz (.inl hx)),
    Finset.sum_disjSum]
  change Soft ((∑ k ∈ s, term K L i j a b v u (C.idx k) (C.outCut k) (C.pad k)) +
    (∑ k ∈ t, term K L i j a b v u (E.idx k) (E.outCut k) (E.pad k)) - _)
  rw [add_sub_cancel_left]
  apply soft_sum
  intro k _
  apply soft_sum
  intro d _
  exact (away_piece hk.2.1 ((hd k).2.symm.mono_left subset_union_left) a d).left
    (away_piece hl.2.1 ((hd k).1.mono_right subset_union_right) d b 0)

def nearOne {U : Opens (E n)} (a : TestSpace U) : Opens (E n) :=
  ⟨(U : Set _) ∩ interior {t | a t = 1},U.isOpen.inter isOpen_interior⟩

lemma clip_one (a : TestSpace U) (u : TestSpace (nearOne a)) :
    clip a (widen le_top u) = widen (show nearOne a ≤ U from inter_subset_left) u := by
  ext x
  change u x * a x = u x
  by_cases h : x ∈ tsupport u
  · rw [show a x = 1 from interior_subset (s := {t | a t = 1}) (u.tsupport_subset h).2,mul_one]
  · simp [image_eq_zero_of_notMem_tsupport h]

lemma soft_regular {H : Rect U V} {a : TestSpace U} {b : TestSpace V} {x y : E n}
    (hx : x ∈ U) (hy : y ∈ V) (ha : ∀ᶠ t in 𝓝 x, a t = 1) (hb : ∀ᶠ t in 𝓝 y, b t = 1)
    (hs : Soft (piece H a b)) : RegularAt H (x,y) := by
  obtain ⟨J,⟨f,hf,ef⟩,_,e⟩ := hs.realize
  have sub : rectangle (nearOne a) (nearOne b) ≤ rectangle U V :=
    Set.prod_mono inter_subset_left inter_subset_left
  apply regular_of_products (show x ∈ nearOne a from ⟨hx,mem_interior_iff_mem_nhds.mpr ha⟩)
    (show y ∈ nearOne b from ⟨hy,mem_interior_iff_mem_nhds.mpr hb⟩) sub
    (hf.mono (fun _ _ => ⟨trivial,trivial⟩))
  intro v u
  have ee := congrFun (congrFun e (widen le_top u)) (widen le_top v)
  unfold piece kernelAction at ee
  rw [clip_one,clip_one,ef] at ee
  refine Eq.trans ?_ ee
  apply congrArg H
  ext z
  rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,sub⟩]
  rfl

abbrev oneBatch (A : SmoothAtlas n) (i : A.Index) (χ η : TestSpace (patch A i))
    (he : ∀ t ∈ tsupport χ, η t = 1) : Batch A :=
  ⟨Unit,fun _ => i,fun _ => χ,fun _ => η,fun _ => he⟩

lemma lift_one {i : A.Index} {x : E n} (hx : x ∈ patch A i)
    {χ : TestSpace (patch A i)} (h : ∀ᶠ t in 𝓝 x, χ t = 1) :
    ∀ᶠ y in 𝓝 ((A.chart i).symm x), liftCut A i χ y = 1 := by
  have ht := (A.chart i).map_target hx
  have he := (A.chart i).continuousAt ht
  unfold ContinuousAt at he
  rw [(A.chart i).right_inv hx] at he
  filter_upwards [(A.chart i).open_source.mem_nhds ht,he.eventually h] with y hy hy'
  rw [liftCut,indicator_of_mem hy]
  exact hy'

lemma lift_zero {i : A.Index} {x : A.Base} {χ : TestSpace (patch A i)}
    (h : x ∉ region A i χ) : ∀ᶠ y in 𝓝 x, liftCut A i χ y = 0 := by
  filter_upwards [(region_compact A i χ).isClosed.isOpen_compl.mem_nhds h] with y hy
  by_cases ht : y ∈ (A.chart i).source
  · rw [liftCut,indicator_of_mem ht]
    exact image_eq_zero_of_notMem_tsupport fun hm => hy ⟨_,hm,(A.chart i).left_inv ht⟩
  · exact indicator_of_notMem ht _


lemma triple {x : E n} (hx : x ∈ U) :
    ∃ v χ η : TestSpace U, (∀ᶠ t in 𝓝 x, v t = 1) ∧
      (∀ y ∈ tsupport v, ∀ᶠ t in 𝓝 y, χ t = 1) ∧ (∀ y ∈ tsupport χ, η y = 1) := by
  obtain ⟨v,hv⟩ := ProperAction.compact_cutoff (U := U) isCompact_singleton (singleton_subset_iff.mpr hx)
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff v.hasCompactSupport v.tsupport_subset
  obtain ⟨η,hη⟩ := ProperAction.compact_cutoff χ.hasCompactSupport χ.tsupport_subset
  exact ⟨v,χ,η,hv x rfl,hχ,fun _ h => (hη _ h).self_of_nhds⟩

lemma chart_triple (A : SmoothAtlas n) (i : A.Index) {x : E n} (hx : x ∈ patch A i)
    {S : Set A.Base} (ho : IsOpen S) (hs : (A.chart i).symm x ∈ S) :
    ∃ v χ η : TestSpace (patch A i), (∀ᶠ t in 𝓝 x, v t = 1) ∧
      (∀ y ∈ region A i v, ∀ᶠ z in 𝓝 y, liftCut A i χ z = 1) ∧
      (∀ t ∈ tsupport χ, η t = 1) ∧ region A i v ⊆ S ∧ region A i χ ⊆ S ∧ region A i η ⊆ S := by
  let W : Opens (E n) := ⟨(patch A i : Set _) ∩ (A.chart i).symm ⁻¹' S,
    (A.chart i).continuousOn_symm.isOpen_inter_preimage (patch A i).isOpen ho⟩
  have h : W ≤ patch A i := inter_subset_left
  obtain ⟨v,χ,η,hv,hχ,hη⟩ := triple (show x ∈ W from ⟨hx,hs⟩)
  have sub (u : TestSpace W) : region A i (widen h u) ⊆ S := by
    rintro _ ⟨t,ht,rfl⟩
    exact (u.tsupport_subset ht).2
  refine ⟨widen h v,widen h χ,widen h η,hv,?_,hη,sub v,sub χ,sub η⟩
  rintro _ ⟨t,ht,rfl⟩
  exact lift_one (h (v.tsupport_subset ht)) (hχ t ht)

lemma separated (cuts : Cutoffs A) (hk : Proper m K) (hl : Proper l L)
    (prod : Product K L M) : Separated M := by
  intro i j a b z hz hne
  obtain ⟨S,T,hS,hT,hx,hy,hd⟩ := t2_separation hne
  obtain ⟨v,χ,η,hv,hχ,hη,vs,cs,es⟩ := chart_triple A i hz.1 hS hx
  obtain ⟨u,ψ,θ,hu,hψ,hθ,ut,pt,tt⟩ := chart_triple A j hz.2 hT hy
  let C := oneBatch A i χ η hη
  let D := oneBatch A j ψ θ hθ
  let s : Finset Unit := {()}
  have hc : ∀ x ∈ region A i v ∪ region A j u, ∀ᶠ y in 𝓝 x,
      (C.merge D).total (s.disjSum s) y = 1 := by
    intro x hx'
    have eq (y) : (C.merge D).total (s.disjSum s) y =
        liftCut A i χ y + liftCut A j ψ y := by
      unfold Batch.total
      rw [Finset.sum_disjSum,Finset.sum_singleton,Finset.sum_singleton]
      rfl
    rcases hx' with h|h
    · filter_upwards [hχ x h,lift_zero (Set.disjoint_left.mp (hd.mono vs pt) h)] with y h₁ h₂
      rw [eq,h₁,h₂,add_zero]
    · filter_upwards [hψ x h,lift_zero (Set.disjoint_left.mp (hd.symm.mono ut cs) h)] with y h₁ h₂
      rw [eq,h₁,h₂,zero_add]
  have e := central cuts hk hl prod i j a b v u (C.merge D) (s.disjSum s) hc
  rw [Finset.sum_disjSum,Finset.sum_singleton,Finset.sum_singleton] at e
  have ei : Soft (term K L i j a b v u i χ η) := by
    apply soft_sum
    intro d _
    exact Soft.right (diagonal_piece (hk.2.2 i a d) v η)
      (away_piece hl.2.1 (hd.mono cs ut) d b)
  have ej : Soft (term K L i j a b v u j ψ θ) := by
    apply soft_sum
    intro d _
    exact (away_piece hk.2.1 (hd.mono vs tt) a d).left (diagonal_piece (hl.2.2 j d b) ψ u)
  apply soft_regular hz.1 hz.2 hv hu
  have err : Soft (piece (M.val i j a b) v u -
      (term K L i j a b v u i χ η + term K L i j a b v u j ψ θ)) := e
  simpa only [sub_add_cancel] using err.add (ei.add ej)


lemma perform_piece {Q : Kernel U} {T : TestSpace U →L[ℂ] TestSpace U}
    (hT : ∀ u v, kernelAction Q u v = testPairing (T u) v)
    (a b : TestSpace U) (u : GlobalTest n) :
    perform (piece Q a b) u = widen le_top (testMul a (T (clip b u))) := by
  apply perform_eq
  intro v
  refine (hT (clip b u) (clip a v)).trans ?_
  apply integral_congr_ae
  filter_upwards with t
  change T (clip b u) t * (v t * a t) = a t * T (clip b u) t * v t
  ring

lemma away_diagonal {P : Kernel U} (h : SmoothOffDiagonal P) {a b : TestSpace U}
    (hd : Disjoint (tsupport a) (tsupport b)) : Soft (piece P a b) := by
  obtain ⟨f,hf,ef⟩ := h
  refine smooth_piece (open_offDiag U) hf ef ?_
  intro z hz
  refine ⟨⟨a.tsupport_subset hz.1,b.tsupport_subset hz.2⟩,fun e => ?_⟩
  exact Set.disjoint_left.mp hd hz.1 (e.symm ▸ hz.2)

/-- The discarded part of the proper composition has its middle variable
separated from the output. The compact bound for T is uniform over all u. -/
lemma scalar_comparison {P Q J : Kernel U} (hp : IsProperPsi m P) (hq : IsProperPsi l Q)
    (prod : ProductKernel P Q J) {v χ η : TestSpace U}
    (hc : ∀ y ∈ tsupport v, ∀ᶠ t in 𝓝 y, χ t = 1) (he : ∀ y ∈ tsupport χ, η y = 1) :
    Soft (compose (piece P v η) (piece Q χ v) - piece J v v) := by
  obtain ⟨_,T,ht,ej⟩ := prod
  obtain ⟨D,hd,hD,hs⟩ := ht.2.2 _ v.tsupport_subset v.hasCompactSupport
  obtain ⟨ρ,hρ⟩ := ProperAction.compact_cutoff (U := U) (hD.union v.hasCompactSupport)
    (union_subset hd v.tsupport_subset)
  have dis : Disjoint (tsupport v) (tsupport (χ-ρ)) := by
    refine Set.disjoint_left.mpr fun x hx => notMem_tsupport_iff_eventuallyEq.mpr ?_
    filter_upwards [hc x hx,hρ x (.inr hx)] with t h₁ h₂
    change χ t - ρ t = 0
    rw [h₁,h₂,sub_self]
  have eq : compose (piece P v η) (piece Q χ v) - piece J v v =
      compose (piece P v (χ-ρ)) (piece Q ρ v) := by
    funext u w
    have e : clip (χ-ρ) (widen le_top (testMul ρ (T (clip v u)))) =
        clip η (widen le_top (testMul χ (T (clip v u)))) - T (clip v u) := by
      ext t
      change ρ t * T (clip v u) t * (χ t - ρ t) =
        χ t * T (clip v u) t * η t - T (clip v u) t
      by_cases hx : t ∈ tsupport (T (clip v u))
      · rw [(hρ t (.inl (hs _ tsupport_mul_subset_right hx))).self_of_nhds]
        by_cases h : t ∈ tsupport χ
        · rw [he t h]
          ring
        · rw [image_eq_zero_of_notMem_tsupport h]
          ring
      · simp [image_eq_zero_of_notMem_tsupport hx]
    simp only [Pi.sub_apply,compose,perform_piece ht.1]
    let r := clip η (widen le_top (testMul χ (T (clip v u))))
    change kernelAction P r (clip v w) - kernelAction J (clip v u) (clip v w) =
      kernelAction P (clip (χ-ρ) (widen le_top (testMul ρ (T (clip v u))))) (clip v w)
    rw [ej,e]
    unfold kernelAction
    rw [← map_sub]
    apply congrArg P
    ext z
    exact (mul_sub _ _ _).symm
  rw [eq]
  exact (away_diagonal hp.1.1 dis).left (diagonal_piece hq.1 ρ v)

lemma piece_widen {H : Kernel U} (h : V ≤ U) (a b : TestSpace V) :
    piece (Change.restrictK H h) a b = piece H (widen h a) (widen h b) := by
  have eq (w : TestSpace V) : TestFunction.monoCLM ℂ w = widen h w := by
    ext t
    rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,h⟩]
    rfl
  rw [piece_restrict,eq,eq]

lemma matrix_comparison (i : A.Index) (h : V ≤ patch A i)
    {P : MatrixKernel V p q} {Q : MatrixKernel V q r} {J : MatrixKernel V p r}
    (hp : EntrywiseKernel (IsProperPsi m) P) (hq : EntrywiseKernel (IsProperPsi l) Q)
    (ep : ∀ a d, IsSmoothingKernel (Change.restrictK (diagonalKernel K i a d) h - P a d))
    (eq : ∀ d b, IsSmoothingKernel (Change.restrictK (diagonalKernel L i d b) h - Q d b))
    (prod : MatrixProduct P Q J) (hk : IsBundlePsi m K) (hl : IsBundlePsi l L)
    (a b) {v χ η : TestSpace V} (hc : ∀ y ∈ tsupport v, ∀ᶠ t in 𝓝 y, χ t = 1)
    (he : ∀ y ∈ tsupport χ, η y = 1) :
    Soft (term K L i i a b (widen h v) (widen h v) i (widen h χ) (widen h η) -
      piece (J a b) v v) := by
  obtain ⟨F,hF,eF⟩ := prod a b
  have sum : piece (J a b) v v = ∑ d, piece (F d) v v := by
    rw [eF]
    funext u w
    simp only [piece,Finset.sum_apply]
    change (∑ k, F k) (kernelTensor (clip v w) (clip v u)) = _
    rw [sum_apply]
    rfl
  rw [sum,term,← Finset.sum_sub_distrib]
  apply soft_sum
  intro d _
  have hf := diagonal_piece (hk.2 i a d) (widen h v) (widen h η)
  have hg := diagonal_piece (hl.2 i d b) (widen h χ) (widen h v)
  have df := piece_diff (ep a d) v η
  have dg := piece_diff (eq d b) χ v
  rw [piece_widen] at df dg
  have e := compose_congr hf hg (diagonal_piece (hp a d).1 v η)
    (diagonal_piece (hq d b).1 χ v) df dg
  have e' := scalar_comparison (hp a d) (hq d b) (hF d) hc he
  have trans := e.add e'
  rw [sub_add_sub_cancel] at trans
  exact trans


lemma diagonal (cuts : Cutoffs A) (hk : Proper m K) (hl : Proper l L)
    (prod : Product K L M) : DiagonalComparison m l K L M := by
  intro i V h P Q J hp hq ep eq hJ _ a b x hx
  obtain ⟨v,χ,η,hv,hχ,hη⟩ := triple hx
  let C := oneBatch A i (widen h χ) (widen h η) hη
  let s : Finset Unit := {()}
  have hc : ∀ z ∈ region A i (widen h v) ∪ region A i (widen h v),
      ∀ᶠ y in 𝓝 z, C.total s y = 1 := by
    rw [union_self]
    rintro _ ⟨t,ht,rfl⟩
    unfold Batch.total
    simp only [s,Finset.sum_singleton]
    exact lift_one (χ := widen h χ) (h (v.tsupport_subset ht)) (hχ t ht)
  have e := central cuts hk hl prod i i a b (widen h v) (widen h v) C s hc
  rw [Finset.sum_singleton] at e
  have d := matrix_comparison i h hp hq ep eq hJ hk.2 hl.2 a b hχ hη
  apply soft_regular hx hx hv hv
  change Soft (piece (Change.restrictK (diagonalKernel M i a b) h) v v - piece (J a b) v v)
  rw [piece_widen]
  have f := e.add d
  change Soft (piece (M.val i i a b) (widen h v) (widen h v) -
    term K L i i a b (widen h v) (widen h v) i (widen h χ) (widen h η) +
    (term K L i i a b (widen h v) (widen h v) i (widen h χ) (widen h η) -
     piece (J a b) v v)) at f
  rw [sub_add_sub_cancel] at f
  exact f

theorem laws : Expected.laws := by
  apply laws_of_comparison
  intro n p q r A D B R m l K L cuts hk hl M prod _
  exact comparison_of_local (separated cuts hk hl prod) (diagonal cuts hk hl prod)

end JointExpansions.AN19.BundleProductSymbols
