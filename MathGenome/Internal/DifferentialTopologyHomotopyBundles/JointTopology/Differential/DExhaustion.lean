import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DExhaustion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C4_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularDomains
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Localization.Partitions

namespace JointTopology.Exhaustion
open SmoothManifolds JetAtlas JetTest MorseData Filter Topology Set
noncomputable section
universe u
variable {n q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {R : Manifold 1 .euclidean ℝ}

set_option backward.isDefEq.respectTransparency false

/-- The cutoff complements vanish locally beyond a finite index. Outside K j the first j terms are all one. -/
theorem initial (S : Manifold n a M) :
    ∃ h : M → ℝ, IsSmoothReal S h ∧ (∀ x, 0 ≤ h x) ∧ ∀ t, IsCompact (sublevel h t) := by
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let : LocallyCompactSpace M := TopologicalManifold.locallyCompactSpace S.topologicalManifold
  let K : CompactExhaustion M := default
  choose χ hs _hc hsub V ho hv he using fun i =>
    Differential.fixedCutoff S (K i) (interior (K (i+1))) (K.isCompact i)
      isOpen_interior (K.subset_interior_succ i)
  let g (i : ℕ) (x : M) : ℝ := 1 + -(χ i x).val
  have pos (i x) : 0 ≤ g i x := by
    simpa [g, ← sub_eq_add_neg] using sub_nonneg.mpr (χ i x).property.2
  have van (i x) (hx : x ∈ K i) : g i x = 0 := by simp [g,he i x (hv i hx)]
  have lf : LocallyFinite (fun i => ModelData.sectionSupport (g i)) := by
    intro x
    obtain ⟨j,hj⟩ := K.exists_mem x
    refine ⟨interior (K (j+1)), isOpen_interior.mem_nhds (K.subset_interior_succ j hj),
      (finite_Iio (j+1)).subset ?_⟩
    rintro i ⟨y,hy,hy'⟩
    by_contra! h
    have hi : j+1 ≤ i := le_of_not_gt h
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hy _ isOpen_interior hy'
    exact hz' (van i z (K.subset hi (interior_subset hz)))
  let h (x : M) := ∑ᶠ i, g i x
  have sm : IsSmoothReal S h := scalarContDiff_finsum (fun i =>
    scalarContDiff_add (scalarContDiff_const _ _ 1) (fun x => ScalarContDiffAt.neg (hs i x))) lf
  have trunc (x : M) (j : ℕ) (hj : x ∈ K j) : h x = ∑ i ∈ Finset.range j, g i x := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge fun hji => hi (van i x (K.subset hji hj)))
  refine ⟨h,sm,fun x => ?_,fun t => ?_⟩
  · obtain ⟨j,hj⟩ := K.exists_mem x
    rw [trunc x j hj]
    exact Finset.sum_nonneg fun i _ => pos i x
  · obtain ⟨j,hj⟩ := exists_nat_gt t
    have ch : Continuous h := continuous_iff_continuousAt.mpr fun x =>
      ((scalarContDiffAt_iff _ _ _ _).mp (sm x)).1
    apply (K.isCompact j).of_isClosed_subset (isClosed_le ch continuous_const)
    intro x hx
    by_contra hn
    obtain ⟨l,hl⟩ := K.exists_mem x
    have hjl : j ≤ l := (lt_of_not_ge (fun h => hn (K.subset h hl))).le
    have eq (i) (hi : i ∈ Finset.range j) : g i x = 1 := by
      have hz : (χ i x).val = 0 := by
        by_contra hne
        exact hn (K.subset (Finset.mem_range.mp hi)
          (interior_subset (hsub i (subset_closure hne))))
      simp [g,hz]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjl)
      (f := fun i => g i x) (fun i _ _ => pos i x)
    rw [Finset.sum_congr rfl eq, ← trunc x l hl] at hle
    exact hj.not_ge (le_trans (by simpa using hle : (j : ℝ) ≤ h x) hx)

theorem realTarget : ∃ R : Manifold 1 .euclidean ℝ, Standard R ∧
    ∀ f : M → ℝ, IsSmooth S R f ↔ IsSmoothReal S f := by
  obtain ⟨R,hR⟩ := RegularDomains.standard_real_structure
  let A : ℝ ≃L[ℝ] Euclidean 1 :=
    { toFun := fun t _ => t
      invFun := fun v => v 0
      left_inv := fun _ => rfl
      right_inv := fun v => by ext i; rw [Fin.eq_zero i]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun _ => continuous_id
      continuous_invFun := continuous_apply _ }
  refine ⟨R,⟨⟨_,hR⟩,A,rfl,fun _ => rfl⟩,fun f => ⟨?_,?_⟩⟩
  · intro h x
    exact ⟨A.continuous.continuousAt.comp (h x).1,
      fun e he hx => (h x).2 e he _ hR hx (mem_univ _)⟩
  · intro h x
    obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
    exact (manifoldContDiffAt_iff_oneChart _ _ _ S.smoothStructure.property.1
      R.smoothStructure.property.1 f x).mpr
      ⟨((scalarContDiffAt_iff _ _ _ _).mp (h x)).1,c,hc,_,hR,hx,mem_univ _,(h x).2 c hc hx⟩

theorem simultaneous {X : Type*} [TopologicalSpace X] [Nonempty X]
    (h : MapContracts.countableTests X) {A B : Set X} (ha : IsResidual A) (hb : IsResidual B) :
    ∃ x, x ∈ A ∧ x ∈ B := by
  obtain ⟨U,hu,rfl⟩ := ha
  obtain ⟨V,hv,rfl⟩ := hb
  obtain ⟨x,hx⟩ := (h (fun i => U i ∩ V i) (fun i => (hu i).1.inter (hv i).1)
    (fun i => (hu i).2.inter_of_isOpen_left (hv i).2 (hu i).1)).nonempty
  exact ⟨x,mem_iInter.mpr fun i => (mem_iInter.mp hx i).1,
    mem_iInter.mpr fun i => (mem_iInter.mp hx i).2⟩

theorem embedded_of_codim [TopologicalSpace (Jet S R 1)]
    {e : Index S R → OpenPartialHomeomorph (Jet S R 1) (JetCoordinates n 1 1)}
    {Z : Set (Power S R 1 q)} {k} (h : codim e Z k) : Embedded e Z :=
  fun z hz => ⟨(h z hz).1, fun i hi => ⟨k,(h z hz).2 i hi⟩⟩

open DJetAtlas
open scoped ContDiff
set_option maxHeartbeats 700000

theorem noBoundary (R : Manifold 1 .euclidean ℝ) : IsBoundaryless R := by
  apply eq_empty_of_forall_notMem
  rintro x ⟨c,_,_,hx⟩
  exact hx

def constRep (S : Manifold n a M) (R : Manifold 1 .euclidean ℝ) (x : M) (y : ℝ) :
    GermRep S R x := by
  refine ⟨fun _ => y, continuousAt_const,?_⟩
  intro c hc d hd hx hy
  exact ⟨univ,isOpen_univ,mem_univ _,fun _ => (d y).val,contDiffOn_const,EventuallyEq.rfl⟩

theorem zero_const (hS : IsBoundaryless S) (i : Index S R) {x : M} (hx : x ∈ i.1.val.source)
    (y : ℝ) : chartDerivative i.1.val i.2.val (fun _ => y) x 1 = 0 := by
  have hg : ChartExtension i.1.val i.2.val (fun _ => y) x (fun _ => (i.2.val y).val) :=
    ⟨univ,isOpen_univ,mem_univ _,contDiffOn_const,EventuallyEq.rfl⟩
  rw [deriv_eq hS i.1 hx hg]
  ext w
  simp

/-- A zero array in one chart identifies the jet with that of a constant germ. -/
theorem stationary_iff (hS : IsBoundaryless S) (i : Index S R) {z : Jet S R 1} {p}
    (hp : HasJetCoordinates i.1.val i.2.val z p) : stationary z ↔ p.2.2 0 = 0 := by
  refine ⟨fun h => h i p hp,?_⟩
  obtain ⟨x,z⟩ := z
  induction z using Quotient.inductionOn with
  | _ f =>
    intro h j q hq
    have he : Quotient.mk (jetSetoid S R 1 x) (constRep S R x (f.val x)) =
        Quotient.mk (jetSetoid S R 1 x) f := by
      symm
      apply independentLaw hS (noBoundary R) i.1 i.2 x f (constRep S R x (f.val x)) hp.2.2.1 hp.2.2.2.1 rfl
      intro l
      rw [Fin.eq_zero l, ← hp.2.2.2.2.2.2 f rfl 0,h]
      exact (zero_const hS i hp.2.2.1 (f.val x)).symm
    exact Subtype.ext ((hq.2.2.2.2.2.2 _ he 0).trans (zero_const hS j hq.2.2.1 _))

abbrev Arr (n : ℕ) := ↥(symmetricTerm n 1 1)
abbrev Dual (n : ℕ) := Euclidean n →L[ℝ] ℝ

def readArray (A : ℝ ≃L[ℝ] Euclidean 1) (n : ℕ) : Arr n →ₗ[ℝ] Dual n where
  toFun B := LinearMap.toContinuousLinearMap {
    toFun := fun v => A.symm (B.val (fun _ => v))
    map_add' := by
      intro v w
      rw [show (fun _ : Fin 1 => v+w) = Function.update (fun _ => v) 0 (v+w) by
        ext i; rw [Fin.eq_zero i]; simp, B.val.map_update_add]
      simp [Function.update_eq_self,show Function.update (fun _ : Fin 1 => v) 0 w =
        (fun _ => w) by ext i; rw [Fin.eq_zero i]; simp]
    map_smul' := by
      intro t v
      rw [show (fun _ : Fin 1 => t • v) = Function.update (fun _ => v) 0 (t • v) by
        ext i; rw [Fin.eq_zero i]; simp, B.val.map_update_smul]
      simp }
  map_add' := by intro b c; ext v; exact map_add A.symm _ _
  map_smul' := by intro t b; ext v; exact map_smul A.symm _ _

theorem read_pack (A : ℝ ≃L[ℝ] Euclidean 1) {g : Euclidean n → ℝ} {x}
    (hg : Local g x) :
    readArray A n ((pack 1 (A ∘ g) x).2.2 0) = fderiv ℝ g x := by
  ext v
  change A.symm ((project n 1 1 (iteratedFDeriv ℝ 1 (A ∘ g) x)).val (fun _ => v)) = _
  have h := (local_of_smooth (x := g x) (A.contDiff (n := ∞))).compose hg
  rw [project_eq (permute 0 h),iteratedFDeriv_one_apply,
    fderiv_comp x A.differentiableAt (hg.atPoint.differentiableAt (by simp))]
  rw [A.hasFDerivAt.fderiv]
  exact A.symm_apply_apply _

def arrayEquiv (A : ℝ ≃L[ℝ] Euclidean 1) (n : ℕ) : Arr n ≃L[ℝ] Dual n :=
  by
    have hb : Function.Bijective (readArray A n) := by
      constructor
      · intro b c h
        apply Subtype.ext
        ext w
        have hw : (fun _ : Fin 1 => w 0) = w := funext fun i => by rw [Fin.eq_zero i]
        have he := A.symm.injective (show A.symm (b.val (fun _ => w 0)) =
          A.symm (c.val (fun _ => w 0)) from DFunLike.congr_fun h (w 0))
        rw [hw] at he
        exact congrFun he _
      · intro L
        exact ⟨_,(read_pack A (local_of_smooth (x := 0) (L.contDiff (n := ∞)))).trans
          L.fderiv⟩
    let e : Arr n ≃ₗ[ℝ] Dual n := LinearEquiv.ofBijective (readArray A n) hb
    exact LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := Arr n) (F := Dual n) e

def block (A : ℝ ≃L[ℝ] Euclidean 1) (n : ℕ) : Arr n ≃L[ℝ] Euclidean n :=
  (arrayEquiv A n).trans (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := ℝ) (Fin n))

theorem block_pack (A : ℝ ≃L[ℝ] Euclidean 1) {g : Euclidean n → ℝ} {x}
    (hg : Local g x) :
    block A n ((pack 1 (A ∘ g) x).2.2 0) =
      ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := ℝ) (Fin n) (fderiv ℝ g x) :=
  congrArg (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := ℝ) (Fin n)) (read_pack A hg)

variable {d : Chart R} {A : ℝ ≃L[ℝ] Euclidean 1}

theorem scalar_extension (hA : ∀ t, (d.val t).val = A t) {c : Chart S}
    {f : M → ℝ} {x : M} {g : Euclidean n → ℝ}
    (hg : IsChartExtension S f x c.val g) :
    ChartExtension c.val d.val f x (A ∘ g) := by
  obtain ⟨_,_,U,ho,hu,hs,he⟩ := hg
  refine ⟨U,ho,hu,A.contDiff.comp_contDiffOn hs,?_⟩
  filter_upwards [he] with y hy
  simp only [Function.comp_apply,hy,hA]

theorem critical_iff (hS : IsBoundaryless S) (hd : d.val.source = univ)
    (hA : ∀ t, (d.val t).val = A t) (f : SmoothMaps S R) (x : M) :
    stationary (jetExtension 1 f x) ↔ IsCritical S f.val x := by
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  have hy : f.val x ∈ d.val.source := hd.symm ▸ mem_univ _
  obtain ⟨U,ho,hu,G,hs,he⟩ := (f.property x).2 c hc d.val d.property hx hy
  let g := A.symm ∘ G
  have hg : Local g (c x).val := ⟨U,ho,hu,A.symm.contDiff.comp_contDiffOn hs⟩
  have hg' : IsChartExtension S f.val x c g := by
    refine ⟨hc,hx,U,ho,hu,A.symm.contDiff.comp_contDiffOn hs,?_⟩
    filter_upwards [he] with y h
    simp only [g,Function.comp_apply,h,hA,ContinuousLinearEquiv.symm_apply_apply]
  have hp : HasJetCoordinates c d.val (jetExtension 1 f x) (pack 1 (A ∘ g) (c x).val) :=
    pack_graph hS ⟨c,hc⟩ d ⟨f.val,f.property x⟩ hx hy (scalar_extension hA (c := ⟨c,hc⟩) hg')
  rw [stationary_iff hS (⟨c,hc⟩,d) hp, ← (block A n).map_eq_zero_iff,block_pack A hg,
    ContinuousLinearEquiv.map_eq_zero_iff]
  refine ⟨fun h => ⟨c,g,hg',h⟩,?_⟩
  rintro ⟨b,k,hk⟩
  exact (Hessian.change S _ _ _ _ _ _ hk hg').1.2

section
variable {E F G B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Differentiate H along the implicit parametrization of the zero set of D. -/
theorem tangent {p : E} {D : E → F} {H : E → G} (hd : Local D p) (hz : D p = 0)
    (hs : Function.Surjective (fderiv ℝ D p)) (hh : Local H p)
    (he : ∀ᶠ y in 𝓝 p, D y = 0 → H y = 0) (v : E)
    (hv : fderiv ℝ D p v = 0) : fderiv ℝ H p v = 0 := by
  let := FiniteDimensional.complete ℝ E
  let L := fderiv ℝ D p
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have h : HasStrictFDerivAt D L p := hd.atPoint.hasStrictFDerivAt (by simp)
  let φ := h.implicitFunction D L hr (D p)
  have hp : φ 0 = p := h.implicitFunction_apply_image hr
  have hφ : HasFDerivAt φ L.ker.subtypeL 0 := (h.to_implicitFunction hr).hasFDerivAt
  have hm : ∀ᶠ y in 𝓝 (0 : L.ker), D (φ y) = D p :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually (h.map_implicitFunction_eq hr)
  have eq : H ∘ φ =ᶠ[𝓝 0] fun _ => 0 := by
    rw [← hp] at he
    filter_upwards [hm,hφ.continuousAt.eventually he] with y hy hy' using hy' (hy.trans hz)
  have hdH : HasFDerivAt H (fderiv ℝ H p) (φ 0) := by
    rw [hp]
    exact (hh.atPoint.differentiableAt (by simp)).hasFDerivAt
  have hzero := (hdH.comp 0 hφ).unique ((hasFDerivAt_const (0 : G) (0 : L.ker) (𝕜 := ℝ)).congr_of_eventuallyEq eq)
  exact DFunLike.congr_fun hzero (⟨v,hv⟩ : L.ker)

/-- A correction in the kernel of the first normal derivative leaves the second unchanged. -/
theorem transfer_onto {x : B} {P : B → E} {D : E → F} {H : E → G}
    (hp : Local P x) (hd : Local D (P x)) (hz : D (P x) = 0)
    (hs : Function.Surjective (fderiv ℝ D (P x))) (hh : Local H (P x))
    (ht : Function.Surjective (fderiv ℝ H (P x)))
    (he : ∀ᶠ y in 𝓝 (P x), D y = 0 → H y = 0)
    (ho : Function.Surjective (fderiv ℝ (D ∘ P) x)) :
    Function.Surjective (fderiv ℝ (H ∘ P) x) := by
  have h := hp.atPoint.differentiableAt (by simp)
  rw [fderiv_comp x (hd.atPoint.differentiableAt (by simp)) h] at ho
  rw [fderiv_comp x (hh.atPoint.differentiableAt (by simp)) h]
  intro w
  obtain ⟨v,rfl⟩ := ht w
  obtain ⟨u,hu⟩ := ho (fderiv ℝ D (P x) v)
  refine ⟨u,sub_eq_zero.mp ?_⟩
  rw [ContinuousLinearMap.comp_apply,← map_sub]
  exact tangent hd hz hs hh he _ (by rw [map_sub]; exact sub_eq_zero.mpr hu)
end

variable [TopologicalSpace (Jet S R 1)]
  {e : Index S R → OpenPartialHomeomorph (Jet S R 1) (JetCoordinates n 1 1)}
  {i j : Fin q → Index S R} {z : Power S R 1 q} {Z : Set (Power S R 1 q)}
  {k : ℕ}

theorem local_change (hS : IsBoundaryless S) (he : Compatible e)
    (hi : z ∈ (productChart e i).source) (hj : z ∈ (productChart e j).source) :
    Local (productChart e j ∘ (productChart e i).symm) (productChart e i z) := by
  let c := (productChart e i).symm.trans (productChart e j)
  refine ⟨c.source,c.open_source,⟨(productChart e i).map_source hi,?_⟩,?_⟩
  · change (productChart e i).symm (productChart e i z) ∈ (productChart e j).source
    rwa [(productChart e i).left_inv hi]
  apply contDiffOn_pi.mpr
  intro a
  have tr := smooth_change hS (noBoundary R)
    (show Good (i a) (e (i a)).toPartialEquiv from he _) (show Good (j a) (e (j a)).toPartialEquiv from he _)
  apply tr.comp (contDiff_apply ℝ (fun _ : Fin q => JetCoordinates n 1 1) a).contDiffOn
  intro y hy
  exact ⟨hy.1 a trivial,hy.2 a trivial⟩

theorem pull_equations (hS : IsBoundaryless S) (he : Compatible e)
    (hi : z ∈ (productChart e i).source) (hj : z ∈ (productChart e j).source)
    {D : Space n 1 1 q → Euclidean k} (hd : Defines e Z j D (productChart e j z)) :
    Defines e Z i (D ∘ (productChart e j ∘ (productChart e i).symm)) (productChart e i z) := by
  let c := productChart e i
  let b := productChart e j
  let P := b ∘ c.symm
  let Q := c ∘ b.symm
  have hp : Local P (c z) := local_change hS he hi hj
  have hq : Local Q (b z) := local_change hS he hj hi
  have ep : P (c z) = b z := congrArg b (c.left_inv hi)
  have eq : Q (b z) = c z := congrArg c (b.left_inv hj)
  have hD : Local D (P (c z)) := ep.symm ▸ (show Local D (b z) from hd.2.1)
  have cs : Tendsto c.symm (𝓝 (c z)) (𝓝 z) := c.tendsto_symm hi
  have bs : Tendsto b.symm (𝓝 (b z)) (𝓝 z) := b.tendsto_symm hj
  refine ⟨?_,hD.compose hp,?_⟩
  · have hh : ∀ᶠ y in 𝓝 (P (c z)), b.symm y ∈ Z ↔ D y = 0 := by rw [ep]; exact hd.1
    filter_upwards [hp.atPoint.continuousAt.eventually hh,cs.eventually (b.open_source.eventually_mem hj)]
      with y hy hy'
    change c.symm y ∈ Z ↔ D (P y) = 0
    rw [← hy,show b.symm (P y) = c.symm y from b.left_inv hy']
  have hPQ : P ∘ Q =ᶠ[𝓝 (b z)] id := by
    filter_upwards [bs.eventually (c.open_source.eventually_mem hi),b.open_target.eventually_mem (b.map_source hj)]
      with y hy hy'
    simp only [P,Q,Function.comp_apply,c.left_inv hy,b.right_inv hy',id_eq]
  have dp := hp.atPoint.differentiableAt (by simp)
  have dq := hq.atPoint.differentiableAt (by simp)
  have dp' : DifferentiableAt ℝ P (Q (b z)) := eq.symm ▸ dp
  have inv := hPQ.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (g := P) (b z) dp' dq,eq,fderiv_id] at inv
  change Function.Surjective (fderiv ℝ (D ∘ P) (c z))
  rw [fderiv_comp (g := D) (c z) (hD.atPoint.differentiableAt (by simp)) dp,ep]
  intro y
  obtain ⟨w,hw⟩ := hd.2.2 y
  exact ⟨fderiv ℝ Q (b z) w,(congrArg (fderiv ℝ D (b z)) (DFunLike.congr_fun inv w)).trans hw⟩

/-- Keep the base chart witnessing transversality and allow any regular equations in any jet chart. -/
theorem canonical_onto (hS : IsBoundaryless S) (he : Compatible e)
    {f : SmoothMaps S R} {x : Fin q → M} (hz : jets 1 f x ∈ Z)
    (ht : Transverse e Z f x) :
    ∃ i : Fin q → Index S R, jets 1 f x ∈ (productChart e i).source ∧
    ∀ {k : ℕ} {j : Fin q → Index S R} (_hij : jets 1 f x ∈ (productChart e j).source)
    {D : Space n 1 1 q → Euclidean k} (_hd : Defines e Z j D (productChart e j (jets 1 f x))),
    ∃ G : Base n q → Euclidean k,
      (∀ᶠ y in 𝓝 x, G (base i y) = D (productChart e j (jets 1 f y))) ∧
      Function.Surjective (fderiv ℝ G (base i x)) := by
  obtain ⟨i,hi,l,H,hH,G,eg,_,hs⟩ := ht
  let := smoothTopology S R
  refine ⟨i,hi,?_⟩
  intro k j hij D hd
  have hx : DJetTest.Fits i (f,x) := (DJetTest.fits_iff he).mpr hi
  let P := DJetTest.expr 1 i (f,x)
  have hp : Local P (base i x) := DJetTest.expr_local hx 1
  have hn : ∀ᶠ y in 𝓝 x, P (base i y) = productChart e i (jets 1 f y) :=
    DJetTest.expr_near hS he hx
  have eq : H ∘ P =ᶠ[𝓝 (base i x)] G := by
    rw [← DJetTest.base_nhds hS hx]
    exact eventually_map.mpr ((hn.and eg).mono fun _ h => (congrArg H h.1).trans h.2.symm)
  rw [← eq.fderiv_eq] at hs
  have hD := pull_equations hS he hi hij hd
  rw [← hn.self_of_nhds] at hH hD
  let B := D ∘ (productChart e j ∘ (productChart e i).symm)
  have h0 := hH.1.self_of_nhds.mp (by rw [hn.self_of_nhds,(productChart e i).left_inv hi];exact hz)
  refine ⟨B ∘ P,?_,transfer_onto hp hH.2.1 h0 hH.2.2 hD.2.1 hD.2.2
    ((hH.1.and hD.1).mono fun _ h => h.2.mp ∘ h.1.mpr) hs⟩
  have hh : ∀ᶠ y in 𝓝 x, DJetTest.Fits i (f,y) :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually (DJetTest.fits_near hx)
  filter_upwards [hn,hh] with y hy hy'
  simp only [B,Function.comp_apply,hy,(productChart e i).left_inv ((DJetTest.fits_iff he).mp hy')]

def mkCLM (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] F) :
    E →L[ℝ] F := LinearMap.toContinuousLinearMap L

theorem regularLinear (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) :
    Local L x ∧ fderiv ℝ L x = L := ⟨local_of_smooth L.contDiff,L.fderiv⟩

def insertArray (b : Arr n) : Arrays n 1 1 := fun j => Fin.cases (motive := fun l : Fin 1 => ↥(symmetricTerm n 1 (l.val+1))) b (fun m => Fin.elim0 m) j

def oneEq (A : ℝ ≃L[ℝ] Euclidean 1) (n : ℕ) : Space n 1 1 1 →L[ℝ] Euclidean n :=
  mkCLM (Space n 1 1 1) (Euclidean n) {
    toFun := fun y => block A n ((y 0).2.2 0)
    map_add' := fun x y => map_add (block A n) ((x 0).2.2 0) ((y 0).2.2 0)
    map_smul' := fun t x => map_smul (block A n) t ((x 0).2.2 0) }

theorem single_def (A : ℝ ≃L[ℝ] Euclidean 1) (hS : IsBoundaryless S) (he : Compatible e)
    {i : Fin 1 → Index S R} {z : Power S R 1 1} (hi : z ∈ (productChart e i).source) :
    Defines e (single S R) i (oneEq A n) (productChart e i z) := by
  have hreg := regularLinear (Space n 1 1 1) (Euclidean n) (oneEq A n) (productChart e i z)
  refine ⟨?_,hreg.1,?_⟩
  · filter_upwards [(productChart e i).open_target.eventually_mem ((productChart e i).map_source hi)]
      with y hy
    have hp := Good.inv (show Good (i 0) (e (i 0)).toPartialEquiv from he _)
      (p := y 0) (hy 0 trivial)
    exact (stationary_iff hS (i 0) hp).trans (block A n).map_eq_zero_iff.symm
  rw [hreg.2]
  intro w
  refine ⟨fun _ => (0,0,insertArray ((block A n).symm w)),?_⟩
  exact (block A n).apply_symm_apply w

abbrev Two (n : ℕ) := (Fin 2 → Euclidean n) × Euclidean 1

def combine (n : ℕ) : Two n ≃L[ℝ] Euclidean (2*n+1) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Two,Euclidean,ModelData.Euclidean,Module.finrank_prod,
    Module.finrank_pi_fintype,two_mul])

def twoEq (A : ℝ ≃L[ℝ] Euclidean 1) (n : ℕ) : Space n 1 1 2 →L[ℝ] Euclidean (2*n+1) :=
  mkCLM (Space n 1 1 2) (Euclidean (2*n+1)) {
    toFun := fun y => combine n (fun j => block A n ((y j).2.2 0), (y 0).2.1 - (y 1).2.1)
    map_add' := by
      intro x y
      rw [← map_add]
      apply congrArg (combine n)
      exact Prod.ext (funext fun j => map_add (block A n) ((x j).2.2 0) ((y j).2.2 0)) (add_sub_add_comm (x 0).2.1 (y 0).2.1 (x 1).2.1 (y 1).2.1)
    map_smul' := by
      intro t x
      rw [RingHom.id_apply,← map_smul]
      apply congrArg (combine n)
      exact Prod.ext (funext fun j => map_smul (block A n) t ((x j).2.2 0)) (smul_sub t (x 0).2.1 (x 1).2.1).symm }

theorem two_onto (A : ℝ ≃L[ℝ] Euclidean 1) (n : ℕ) : Function.Surjective (twoEq A n) := by
  intro w
  obtain ⟨⟨u,v⟩,rfl⟩ := (combine n).surjective w
  let y : Space n 1 1 2 := fun j => (0,if j = 0 then v else 0,
    insertArray ((block A n).symm (u j)))
  refine ⟨y,?_⟩
  change combine n (fun j => block A n ((y j).2.2 0), (y 0).2.1 - (y 1).2.1) = _
  apply congrArg (combine n)
  refine Prod.ext (funext fun j => (block A n).apply_symm_apply (u j)) ?_
  change (y 0).2.1 - (y 1).2.1 = v
  simp [y]

def standardize (d : Chart R) (i : Fin q → Index S R) : Fin q → Index S R :=
  fun a => ((i a).1,d)

theorem std_mem (hd : d.val.source = univ) (he : Compatible e)
    (hi : z ∈ (productChart e i).source) : z ∈ (productChart e (standardize d i)).source := by
  intro a _
  have hm : z a ∈ (e (i a)).source := hi a trivial
  rw [(he _).1] at hm
  change z a ∈ (e (standardize d i a)).source
  rw [(he _).1]
  exact ⟨hm.1,show jetTarget (z a) ∈ d.val.source by rw [hd]; trivial⟩

/-- In a common target chart the two arrays and the value difference are independent coordinates. -/
theorem double_def (A : ℝ ≃L[ℝ] Euclidean 1) (hS : IsBoundaryless S) (he : Compatible e)
    {i : Fin 2 → Index S R} {z : Power S R 1 2} (hz : z ∈ double S R)
    (hi : z ∈ (productChart e (standardize d i)).source) :
    Defines e (double S R) (standardize d i) (twoEq A n)
      (productChart e (standardize d i) z) := by
  let := S.topologicalManifold.hausdorff
  let j := standardize d i
  let c := productChart e j
  have good (a) : Good (j a) (e (j a)).toPartialEquiv := he _
  have ht : Tendsto (fun y => fun a => jetSource (c.symm y a)) (𝓝 (c z))
      (𝓝 (fun a => jetSource (z a))) := by
    apply tendsto_pi_nhds.mpr
    intro a
    have hm : c z a ∈ (e (j a)).target := c.map_source hi a trivial
    have h := ((good a).tendsto hS (noBoundary R) hm).2.1
    change Tendsto _ _ (𝓝 (jetSource ((e (j a)).symm (e (j a) (z a))))) at h
    rw [(e (j a)).left_inv (hi a trivial)] at h
    exact h.comp (continuous_apply a).continuousAt
  have hreg := regularLinear (Space n 1 1 2) (Euclidean (2*n+1)) (twoEq A n) (c z)
  refine ⟨?_,hreg.1,by rw [hreg.2];exact two_onto A n⟩
  filter_upwards [c.open_target.eventually_mem (c.map_source hi),
    ht.eventually ((open_tuples (continuous_id (X := M)) 2).eventually_mem hz.1)] with y hy hsrc
  have hp (a) : HasJetCoordinates (j a).1.val d.val (c.symm y a) (y a) :=
    (good a).inv (hy a trivial)
  have eq : jetTarget (c.symm y 0) = jetTarget (c.symm y 1) ↔ (y 0).2.1 = (y 1).2.1 := by
    rw [(hp 0).2.2.2.2.2.1,(hp 1).2.2.2.2.2.1]
    exact ⟨fun h => by rw [h],fun h => chart_inj (c := d) (hp 0).2.2.2.1 (hp 1).2.2.2.1 h⟩
  change c.symm y ∈ double S R ↔ combine n
    (fun a => block A n ((y a).2.2 0),(y 0).2.1 - (y 1).2.1) = 0
  rw [(combine n).map_eq_zero_iff,Prod.mk_eq_zero,sub_eq_zero]
  constructor
  · intro h
    exact ⟨funext fun a => (block A n).map_eq_zero_iff.mpr (h.2.1 a (j a) _ (hp a)),eq.mp h.2.2⟩
  · intro h
    exact ⟨hsrc,fun a => (stationary_iff hS (j a) (hp a)).mpr
      ((block A n).map_eq_zero_iff.mp (congrFun h.1 a)), eq.mpr h.2⟩

theorem avoid_double (A : ℝ ≃L[ℝ] Euclidean 1) (hd : d.val.source = univ)
    (hS : IsBoundaryless S) (he : Compatible e) (f : SmoothMaps S R) (x : Fin 2 → M)
    (hz : jets 1 f x ∈ double S R) (ht : Transverse e (double S R) f x) : False := by
  obtain ⟨i,hi,h⟩ := canonical_onto hS he hz ht
  have hj := std_mem hd he hi
  obtain ⟨G,_,hs⟩ := h hj (double_def A hS he hz hj)
  have hl := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ G (base i x)).toLinearMap) hs
  simp [Base,Euclidean,ModelData.Euclidean,Module.finrank_pi_fintype,two_mul] at hl

open scoped ContDiff
abbrev dualCoord (n : ℕ) : Dual n ≃L[ℝ] Euclidean n :=
  ContinuousLinearEquiv.piRing (Fin n)

def gradient (g : Euclidean n → ℝ) (v : Base n 1) : Euclidean n :=
  dualCoord n (fderiv ℝ g (v 0))

/-- The derivative of the gradient in chart coordinates is the Hessian, up to linear identifications. -/
theorem gradient_iff {g : Euclidean n → ℝ} {w : Base n 1} (hg : Local g (w 0)) :
    DifferentiableAt ℝ (gradient g) w ∧
    (Function.Surjective (fderiv ℝ (gradient g) w) ↔
      IsNonsingular (chartHessian g (w 0))) := by
  let P : Base n 1 →L[ℝ] Euclidean n := ContinuousLinearMap.proj 0
  let H := chartHessian g (w 0)
  have hh : HasFDerivAt (fderiv ℝ g) H (P w) :=
    ((hg.atPoint.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (gradient g)
      ((dualCoord n).toContinuousLinearMap.comp (H.comp P)) w :=
    (dualCoord n).hasFDerivAt.comp w (hh.comp w P.hasFDerivAt)
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.fderiv]
  have hr : Module.finrank ℝ (Euclidean n) = Module.finrank ℝ (Dual n) :=
    (dualCoord n).toLinearEquiv.finrank_eq.symm
  have hi := LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr (f := H.toLinearMap)
  constructor
  · intro hs v hv
    have sur : Function.Surjective H := by
      intro L
      obtain ⟨u,hu⟩ := hs (dualCoord n L)
      exact ⟨P u,(dualCoord n).injective hu⟩
    apply hi.mpr sur
    change H v = H 0
    rw [map_zero]
    exact ContinuousLinearMap.ext hv
  · intro h y
    have inj : Function.Injective H := by
      intro u v huv
      apply sub_eq_zero.mp
      apply h
      intro t
      change H (u-v) t = 0
      rw [map_sub,huv,sub_self];rfl
    obtain ⟨v,hv⟩ := hi.mp inj ((dualCoord n).symm y)
    exact ⟨fun _ => v,(congrArg (dualCoord n) hv).trans ((dualCoord n).apply_symm_apply _)⟩

theorem grad_eq (hS : IsBoundaryless S) (he : Compatible e)
    (hd : d.val.source = univ) (hA : ∀ t, (d.val t).val = A t)
    {f : SmoothMaps S R} {x : Fin 1 → M} {i : Fin 1 → Index S R} {g : Euclidean n → ℝ}
    (hg : IsChartExtension S f.val (x 0) (i 0).1.val g) :
    ∀ᶠ y in 𝓝 x, gradient g (base i y) =
      oneEq A n (productChart e (standardize d i) (jets 1 f y)) := by
  let c := (i 0).1
  have hG := scalar_extension hA (c := c) hg
  have hl : Local g (c.val (x 0)).val := by
    obtain ⟨_,_,U,ho,hu,hs,_⟩ := hg
    exact ⟨U,ho,hu,hs⟩
  have hc : ContinuousAt (fun y => (c.val y).val) (x 0) :=
    continuous_subtype_val.continuousAt.comp (c.val.continuousAt hg.2.1)
  suffices aux : ∀ᶠ t in 𝓝 (x 0), dualCoord n (fderiv ℝ g (c.val t).val) =
      block A n (((e (c,d)) (jetExtension 1 f t)).2.2 0) from
    (continuous_apply (0 : Fin 1)).continuousAt.eventually aux
  filter_upwards [nearby hg.2.1 hG,hc.eventually hl.eventually,
    c.val.open_source.eventually_mem hg.2.1] with t ht ht' ht''
  have hp : HasJetCoordinates c.val d.val (jetExtension 1 f t) (pack 1 (A ∘ g) (c.val t).val) :=
    pack_graph hS c d ⟨f.val,f.property t⟩ ht'' (by change f.val t ∈ d.val.source; rw [hd];trivial) ht
  rw [((he (c,d)).2.2 _ _ |>.mp hp).2]
  exact (block_pack A ht').symm

theorem single_transverse (hS : IsBoundaryless S) (he : Compatible e)
    (hd : d.val.source = univ) (hA : ∀ t, (d.val t).val = A t)
    (f : SmoothMaps S R) (p : M) (hp : IsCritical S f.val p) :
    Transverse e (single S R) f (fun _ => p) ↔ IsNondegenerateCritical S f.val p := by
  let x : Fin 1 → M := fun _ => p
  have hz : jets 1 f x ∈ single S R := (critical_iff hS hd hA f p).mpr hp
  constructor
  · intro ht
    obtain ⟨i,hi,h⟩ := canonical_onto hS he hz ht
    have hj := std_mem hd he hi
    obtain ⟨G,eg,hs⟩ := h hj (single_def A hS he hj)
    have hf : DJetTest.Fits i (f,x) := (DJetTest.fits_iff he).mpr hi
    obtain ⟨g,hg⟩ := Hessian.chartExists S _ _ hp _ (i 0).1.property (hf 0).1
    have eq : gradient g =ᶠ[𝓝 (base i x)] G := by
      rw [← DJetTest.base_nhds hS hf]
      apply eventually_map.mpr
      filter_upwards [grad_eq hS he hd hA (f := f) (x := x) (i := i) hg.1,eg]
        with y hy hy' using hy.trans hy'.symm
    have hl : Local g (base i x 0) := by
      obtain ⟨_,_,U,ho,hu,hs',_⟩ := hg.1
      exact ⟨U,ho,hu,hs'⟩
    rw [← eq.fderiv_eq] at hs
    exact ⟨_,g,_,⟨hg,rfl⟩,(gradient_iff (w := base i x) hl).2.mp hs⟩
  · rintro ⟨c,g,H,⟨hg,rfl⟩,hn⟩
    let i : Fin 1 → Index S R := fun _ => (⟨c,hg.1.1⟩,d)
    have hi : jets 1 f x ∈ (productChart e i).source := by
      intro l _
      change jetExtension 1 f p ∈ (e (i l)).source
      rw [(he _).1]
      exact ⟨hg.1.2.1,show f.val p ∈ d.val.source by rw [hd];trivial⟩
    have hl : Local g (base i x 0) := by
      obtain ⟨_,_,U,ho,hu,hs',_⟩ := hg.1
      exact ⟨U,ho,hu,hs'⟩
    obtain ⟨h1,h2⟩ := gradient_iff (w := base i x) hl
    exact ⟨i,hi,n,oneEq A n,single_def A hS he hi,gradient g,
      grad_eq hS he hd hA (f := f) (x := x) (i := i) hg.1,h1,h2.mpr hn⟩

theorem tests : testsType.{u} := by
  intro n a M _ S R hS hR _ e he
  obtain ⟨d,A,hd,hA⟩ := hR
  refine ⟨?_,?_,fun f => ⟨critical_iff hS hd hA f,single_transverse hS he hd hA f,
    avoid_double A hd hS he f⟩⟩
  · exact fun z _ => ⟨Function.injective_of_subsingleton _,fun i hi => ⟨_,single_def A hS he hi⟩⟩
  · intro z hz
    refine ⟨hz.1,fun i hi => ?_⟩
    have hj := std_mem hd he hi
    exact ⟨_,pull_equations hS he hi hj (double_def A hS he hz hj)⟩

/-- Apply both residual tests in the closed unit band around the cutoff sum. -/
theorem exhaustion : exhaustionType.{u} := by
  intro n a M _ S hS _hn
  obtain ⟨h₀,hs,hp,hc⟩ := initial S
  obtain ⟨R,hR,hr⟩ := realTarget (S := S)
  have hb := noBoundary R
  let g : SmoothMaps S R := ⟨h₀,(hr _).mpr hs⟩
  obtain ⟨t,_,_,_,_,_,e,_,he,_⟩ := DJetAtlas.atlasLaw S R hS hb 1
  obtain ⟨h1,h2,ht⟩ := tests S R hS hR e he
  let := smoothTopology S R
  let : Nonempty ↥{f : SmoothMaps S R | ∀ x, |f.val x - g.val x| ≤ 1} := ⟨⟨g,fun x => by simp⟩⟩
  obtain ⟨⟨f,hf⟩,hf1,hf2⟩ := simultaneous (DBaire.bandTests S R hS hb g).2.2
    (C4_1.band hS hR (by decide : 1 ≤ 1) e he _ (embedded_of_codim h1) g).1
    (C4_1.band hS hR (by decide : 1 ≤ 2) e he _ (embedded_of_codim h2) g).1
  change f ∈ Multijet.transverseMaps e (single S R) at hf1
  change f ∈ Multijet.transverseMaps e (double S R) at hf2
  change ∀ x, |f.val x - h₀ x| ≤ 1 at hf
  obtain ⟨crit,reg,avoid⟩ := ht f
  have nd (p) (h : IsCritical S f.val p) : IsNondegenerateCritical S f.val p :=
    (reg p h).mp (hf1 _ (Function.injective_of_subsingleton _) ((crit p).mpr h))
  refine ⟨h₀,f.val,hs,hp,hc,hf,⟨-1,?_⟩,?_,⟨(hr _).mp f.property,nd⟩,
    fun p h => Hessian.isolated S _ _ (nd p h),?_⟩
  · rintro _ ⟨x,rfl⟩
    linarith [(abs_le.mp (hf x)).1,hp x]
  · intro t
    have cf : Continuous f.val := continuous_iff_continuousAt.mpr fun x => (f.property x).1
    apply (hc (t+1)).of_isClosed_subset (isClosed_le cf continuous_const)
    intro x hx
    change f.val x ≤ t at hx
    change h₀ x ≤ t+1
    linarith [(abs_le.mp (hf x)).1]
  · intro x hx y hy eq
    by_contra hxy
    let X : Fin 2 → M := ![x,y]
    have hi : Function.Injective X := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [X,hxy,Ne.symm hxy]
    have hz : jets 1 f X ∈ double S R := by
      refine ⟨hi,?_,eq⟩
      intro j
      fin_cases j
      · exact (crit x).mpr hx
      · exact (crit y).mpr hy
    exact avoid X hz (hf2 X hi hz)

end
end JointTopology.Exhaustion
