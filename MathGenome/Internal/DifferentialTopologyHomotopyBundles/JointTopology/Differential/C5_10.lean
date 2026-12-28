import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_10_A2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DOpenEmbed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_10_A2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DOpenEmbed
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DClosedEmbedding
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.WeakWhitney
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.RelativeManifoldApproximation
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
namespace JointTopology.Differential
open SmoothManifolds RegularLevelData RegularLevels FiniteRegularityData
  RelativeManifoldApproximation Set Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {m n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold m a M}

private def Rep {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ModelChart m a M) (f : M → E) (x : M) :=
  ∃ F : Euclidean m → E, ContDiffAt ℝ (⊤ : ℕ∞) F (c x).val ∧
    (∀ᶠ y in 𝓝 x, F (c y).val = f y) ∧ Function.Injective (fderiv ℝ F (c x).val)

private lemma Rep.post {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {c : ModelChart m a M} {f : M → E} {x : M}
    (h : Rep c f x) (g : E → D) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hi : ∀ z, Function.Injective (fderiv ℝ g z)) : Rep c (g ∘ f) x := by
  obtain ⟨F,hF,e,i⟩ := h
  refine ⟨g ∘ F,hg.contDiffAt.comp _ hF,e.mono fun y hy => congrArg g hy,?_⟩
  rw [fderiv_comp _ (hg.differentiable (by simp) _) (hF.differentiableAt (by simp))]
  exact (hi _).comp i

private def Good (S : Manifold m a M) (f : M → Euclidean n) :=
  IsEmbedding f ∧ ∀ x, ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧ Rep c f x

private lemma coords (b : IsBoundaryless S) {c : ModelChart m a M}
    (hc : c ∈ S.smoothStructure.val) {x : M} (hx : x ∈ c.source) :
    map (fun y => (c y).val) (𝓝 x) = 𝓝 (c x).val := by
  have hi : (c x).val ∈ interior (modelSet m a) := by
    by_contra he
    have hh : x ∈ boundary S := ⟨_,hc,hx,(mem_modelFace_iff_not_mem_interior _).mpr he⟩
    rw [b] at hh
    exact hh
  rw [← Function.comp_def, ← Filter.map_map, c.map_nhds_eq hx, map_nhds_subtype_val,
    nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)]

/-- On the open coordinate image use the actual inverse chart. Pointwise smooth
representatives and transitions show its composite with f is smooth throughout
that image, even though a single representative is only smooth at one point. -/
private lemma realize (b : IsBoundaryless S) {f : M → Euclidean n} (h : Good S f) :
    IsSmoothEmbedding S (standardEuclideanManifold n) f := by
  classical
  let T := standardEuclideanManifold n
  obtain ⟨d,hd,src,hid⟩ := standardEuclideanManifold_standard n
  have mem (x : M) : f x ∈ d.source := by rw [src]; trivial
  have eq : (fun y => (d (f y)).val) = f := funext fun y => hid _
  have sm : IsSmooth S T f := by
    intro x
    obtain ⟨c,hc,hx,_⟩ := h.2 x
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      T.smoothStructure.property.1 f x).mpr
    refine ⟨h.1.continuous.continuousAt,c,hc,d,hd,hx,mem x,?_⟩
    unfold ChartContDiffAt MapData.ChartContDiffAt
    rw [eq]
    let u := fun y => (c y).val
    have : Nonempty M := ⟨x⟩
    let G := Function.invFunOn u c.source
    have inv : Set.LeftInvOn G u c.source :=
      Set.InjOn.leftInvOn_invFunOn (fun _ hy _ hz e => c.injOn hy hz (Subtype.ext e))
    have ho : IsOpen (u '' c.source) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨y,hy,rfl⟩
      rw [← show map u (𝓝 y) = _ from coords b hc hy]
      exact image_mem_map (c.open_source.mem_nhds hy)
    refine ⟨_,ho,mem_image_of_mem u hx,f ∘ G,?_,?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨e,he,hy',F,hF,ef,_⟩ := h.2 y
      obtain ⟨U,op,hu,A,hA,ea⟩ := chartContDiffAt_of_compatible
        (S.smoothStructure.property.1.2 c hc e he) hy hy'
      have E : A (u y) = (e y).val := ea.eq_of_nhds
      apply ContDiffAt.contDiffWithinAt
      rw [← E] at hF
      apply (hF.comp (u y) (hA.contDiffAt (op.mem_nhds hu))).congr_of_eventuallyEq
      rw [← show map u (𝓝 y) = _ from coords b hc hy, Filter.EventuallyEq, eventually_map]
      filter_upwards [show ∀ᶠ z in 𝓝 y, z ∈ c.source from c.open_source.mem_nhds hy,
        ea,ef] with z hz ha hf
      change f (G (u z)) = F (A (u z))
      rw [inv hz,show A (u z) = (e z).val from ha,hf]
    · filter_upwards [c.open_source.mem_nhds hx] with y hy using congrArg f (inv hy)
  refine ⟨sm,h.1.injective,?_,h.1.toHomeomorph,fun _ => rfl⟩
  intro x
  obtain ⟨c,hc,hx,F,hF,e,i⟩ := h.2 x
  apply (MapClasses.chart_invariants S T f
    (manifoldContDiff_of_le ⊤ 1 _ _ f (by simp) sm) x c d hc hd hx (mem x)).2.1.mpr
  unfold FiniteRegularityData.chartDerivative
  rw [eq,FiniteRegularity.coordinateDerivative_eq c f x hx _
    ⟨F,(hF.differentiableAt (by simp)).hasFDerivAt,e⟩]
  exact i

private lemma extract {T : Manifold n .euclidean (Euclidean n)}
    (ht : HasStandardEuclideanChart T) {f : M → Euclidean n} (h : IsSmoothEmbedding S T f) :
    IsEmbedding f ∧ ∀ x c, c ∈ S.smoothStructure.val → x ∈ c.source → Rep c f x := by
  obtain ⟨d,hd,src,hid⟩ := ht
  constructor
  · obtain ⟨k,hk⟩ := h.2.2.2
    rw [show f = Subtype.val ∘ k from (funext hk).symm]
    exact IsEmbedding.subtypeVal.comp k.isEmbedding
  intro x c hc hx
  have mem : f x ∈ d.source := by rw [src]; trivial
  have hi := (MapClasses.chart_invariants S T f
    (manifoldContDiff_of_le ⊤ 1 _ _ f (by simp) h.1) x c d hc hd hx mem).2.1.mp (h.2.2.1 x)
  have hs := (h.1 x).2 c hc d hd hx mem
  unfold ChartContDiffAt MapData.ChartContDiffAt at hs
  unfold FiniteRegularityData.chartDerivative at hi
  rw [show (fun y => (d (f y)).val) = f from funext fun _ => hid _] at hs hi
  obtain ⟨U,op,hu,F,hF,e⟩ := hs
  have hf := hF.contDiffAt (op.mem_nhds hu)
  rw [FiniteRegularity.coordinateDerivative_eq c f x hx _
    ⟨F,(hf.differentiableAt (by simp)).hasFDerivAt,e⟩] at hi
  exact ⟨F,hf,e,hi⟩

/-- The local lift g has nonzero derivative because g ∘ w is locally the identity. -/
private lemma curve (S : Manifold 1 a M) {c : ℝ → M}
    (hc : One.SmoothCoordinates S c) (sur : Function.Surjective c)
    (f : M → ℂ) (hf : IsEmbedding f)
    (hs : ContDiff ℝ (⊤ : ℕ∞) (f ∘ c))
    (hd : ∀ t, ∃ v : ℂ, HasDerivAt (f ∘ c) v t ∧ v ≠ 0) :
    ∃ g : M → Euclidean 2, Good S g := by
  let L : ℂ ≃L[ℝ] Euclidean 2 := ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,Complex.finrank_real_complex])
  refine ⟨L ∘ f,L.toHomeomorph.isEmbedding.comp hf,fun x => ?_⟩
  obtain ⟨t,rfl⟩ := sur x
  obtain ⟨d,mem,hx,hw,g,hg,eg,ec⟩ := hc t
  let w := fun s => (d (c s)).val 0
  have dg := hg.differentiableAt (by simp)
  have dw := hw.differentiableAt (by simp)
  have nz : deriv g (w t) ≠ 0 := by
    have he : g ∘ w =ᶠ[𝓝 t] id := eg
    have de := (dg.hasDerivAt.comp t dw.hasDerivAt).deriv
    change deriv (g ∘ w) t = deriv g (w t) * deriv w t at de
    rw [he.deriv_eq,deriv_id] at de
    exact left_ne_zero_of_mul (de ▸ one_ne_zero : deriv g (w t) * deriv w t ≠ 0)
  refine ⟨d,mem,hx,Rep.post (f := f) ?_ L L.contDiff (fun z => by rw [L.fderiv]; exact L.injective)⟩
  let P : Euclidean 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have ip : Function.Injective P := by
    intro u v e
    funext i
    rw [Subsingleton.elim i 0]
    exact e
  refine ⟨(f ∘ c) ∘ g ∘ P,hs.contDiffAt.comp _ (hg.comp (f := P) (d (c t)).val P.contDiff.contDiffAt),
    ec.mono fun y hy => congrArg f hy.2,?_⟩
  obtain ⟨v,hv,ne⟩ := hd (g (w t))
  have di := hasDerivAt_iff_hasFDerivAt.mp dg.hasDerivAt
  have dj := hasDerivAt_iff_hasFDerivAt.mp hv
  rw [(dj.comp (f := g ∘ P) (d (c t)).val (di.comp (f := P) (d (c t)).val P.hasFDerivAt)).fderiv]
  exact (smul_left_injective ℝ ne).comp ((smul_left_injective ℝ nz).comp ip)

private lemma lineOrCircle (one : LowDimension.oneManifoldType.{u})
    [ConnectedSpace M] (S : Manifold 1 a M) (b : IsBoundaryless S) :
    ∃ f : M → Euclidean 2, Good S f := by
  obtain ⟨c,sm,h⟩ := one S b
  rcases h with ⟨e,rfl⟩ | ⟨P,hP,e,he⟩
  · apply curve S sm e.surjective (Complex.ofReal ∘ e.symm)
      (Complex.isometry_ofReal.isEmbedding.comp e.symm.isEmbedding)
    · simpa [Function.comp_def] using
        (show ContDiff ℝ (⊤ : ℕ∞) Complex.ofReal from Complex.ofRealCLM.contDiff)
    · intro t
      refine ⟨1,?_,one_ne_zero⟩
      simpa [Function.comp_def] using (hasDerivAt_id t).ofReal_comp
  · have : Fact (0 < P) := ⟨hP⟩
    let f := fun x : M => (AddCircle.toCircle (e.symm x) : ℂ)
    have em : IsEmbedding f :=
      IsEmbedding.subtypeVal.comp
        ((AddCircle.continuous_toCircle.isClosedEmbedding (AddCircle.injective_toCircle hP.ne')).isEmbedding.comp
          e.symm.isEmbedding)
    have sur : Function.Surjective c := by
      intro x
      obtain ⟨z,rfl⟩ := e.surjective x
      induction z using QuotientAddGroup.induction_on with
      | _ t => exact ⟨t,(he t).symm⟩
    let k := 2 * Real.pi / P
    have eq : f ∘ c = fun t => Complex.exp (↑(k*t) * Complex.I) := by
      funext t
      simp only [Function.comp_apply,f,← he,e.symm_apply_apply,AddCircle.toCircle_apply_mk,Circle.coe_exp,k]
    apply curve S sm sur f em
    · rw [eq]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp
    · rw [eq]
      intro t
      have hk : k ≠ 0 := by unfold k; positivity
      refine ⟨_,(((hasDerivAt_id' t).const_mul k).ofReal_comp.mul_const Complex.I).cexp,?_⟩
      simp [hk,Complex.exp_ne_zero,Complex.I_ne_zero]

private lemma compactHigh
    [ConnectedSpace M] (b : IsBoundaryless S) (hm : 3 ≤ m) (cp : IsCompact (univ : Set M)) :
    ∃ f : M → Euclidean (2*m), Good S f := by
  have : CompactSpace M := ⟨cp⟩
  obtain ⟨_,_,j,hj,_⟩ := WeakWhitney.existsProperEmbedding S
  obtain ⟨e,he⟩ := hj.2.2.2
  have : ConnectedSpace (range j) :=
    Subtype.connectedSpace (isConnected_range (smoothMap_continuous _ _ _ hj.1))
  let R := transportedManifold S e
  have charts (x : M) (c : ModelChart m a M) (hc : c ∈ S.smoothStructure.val)
      (hx : x ∈ c.source) :
      let d := e.symm.toOpenPartialHomeomorph.trans c
      d ∈ R.smoothStructure.val ∧ e x ∈ d.source ∧ ∀ z, d (e z) = c z := by
    refine ⟨subset_maximalExtension (transportAtlas_isContDiffAtlas ⊤ _ e
      S.smoothStructure.property.1) ⟨c,hc,rfl⟩,⟨trivial,?_⟩,?_⟩
    · change e.symm (e x) ∈ c.source
      simpa
    · intro z
      change c (e.symm (e z)) = _
      simp
  have br : IsBoundaryless R := by
    apply eq_empty_of_forall_notMem
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
    obtain ⟨hd,hy,eq⟩ := charts x c hc hx
    intro h
    have hh := (intrinsicBoundary_iff_chart R _ hd _ hy).mp h
    rw [eq] at hh
    have bad : x ∈ boundary S := ⟨c,hc,hx,hh⟩
    rw [b] at bad
    exact bad
  obtain ⟨T,ht,f,hf⟩ := closedEmbedding R ⟨e.compactSpace,br⟩ hm
  obtain ⟨em,re⟩ := extract ht hf
  refine ⟨f ∘ e,em.comp e.isEmbedding,fun x => ?_⟩
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨hd,hy,eq⟩ := charts x c hc hx
  obtain ⟨F,hF,ef,hi⟩ := re _ _ hd hy
  rw [eq] at hF hi
  refine ⟨c,hc,hx,F,hF,?_,hi⟩
  filter_upwards [e.continuous.continuousAt.eventually ef] with z hz
  rw [eq] at hz
  exact hz

private lemma connectedCase
    (op : GeneralPosition.openEmbeddingType.{u}) (surf : LowDimension.closedSurfaceType.{u})
    (one : LowDimension.oneManifoldType.{u})
    [ConnectedSpace M] (S : Manifold m a M) (b : IsBoundaryless S) (hm : 1 ≤ m) :
    ∃ f : M → Euclidean (2*m), Good S f := by
  by_cases h : m = 1
  · subst m
    exact lineOrCircle one S b
  by_cases cp : IsCompact (univ : Set M)
  · by_cases h2 : m = 2
    · subst m
      obtain ⟨T,ht,f,hf⟩ := surf S ⟨⟨cp⟩,b⟩
      obtain ⟨em,re⟩ := extract ht hf
      refine ⟨f,em,fun x => ?_⟩
      obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
      exact ⟨c,hc,hx,re x c hc hx⟩
    exact compactHigh b (by omega) cp
  obtain ⟨g,em,re⟩ := op S b (by omega) cp
  let L : (ℝ × Euclidean (2*m-1)) ≃L[ℝ] Euclidean (2*m) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,Euclidean]; omega)
  refine ⟨L ∘ g,L.toHomeomorph.isEmbedding.comp em,fun x => ?_⟩
  obtain ⟨c,F,hx,hF,e,i⟩ := re x
  exact ⟨_,c.property,hx,Rep.post (f := g) ⟨F,hF,e,i⟩ L L.contDiff
    fun z => by rw [L.fderiv]; exact L.injective⟩

/-- Place component k inside a translated open cube of side π. -/
private def pack (k : ℕ) (x : Euclidean n) : Euclidean n :=
  fun i => Real.arctan (x i) + k * Real.pi

private lemma packGood {f : M → Euclidean n} (hf : Good S f) (k : ℕ) :
    Good S (pack k ∘ f) := by
  have em : IsEmbedding (pack k : Euclidean n → Euclidean n) := by
    have ar := Real.arctan_strictMono.isEmbedding_of_ordConnected (by rw [Real.range_arctan]; infer_instance)
    exact IsEmbedding.piMap (A := fun _ : Fin n => ℝ) (B := fun _ => ℝ)
      (fun _ => (Homeomorph.addRight (k * Real.pi)).isEmbedding.comp ar)
  have sm : ContDiff ℝ (⊤ : ℕ∞) (pack k : Euclidean n → Euclidean n) := by
    unfold pack
    exact contDiff_pi.mpr fun i => ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).arctan).add contDiff_const
  refine ⟨em.comp hf.1,fun x => ?_⟩
  obtain ⟨c,hc,hx,r⟩ := hf.2 x
  refine ⟨c,hc,hx,r.post _ sm fun z => ?_⟩
  intro v w eq
  funext i
  let P : Euclidean n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have d := ((Real.hasDerivAt_arctan (P z)).comp_hasFDerivAt (f := P) z
    P.hasFDerivAt).add_const (k * Real.pi)
  have E := (P.hasFDerivAt.comp z ((sm.differentiable (by simp) z).hasFDerivAt)).unique d
  have h := congrArg P eq
  change (P.comp (fderiv ℝ (pack k) z)) v = (P.comp (fderiv ℝ (pack k) z)) w at h
  rw [E] at h
  exact mul_left_cancel₀ (by positivity : (1:ℝ) / (1 + (P z)^2) ≠ 0) h

private def band (k : ℕ) :=
  Ioo (-(Real.pi / 2) + k * Real.pi) (Real.pi / 2 + k * Real.pi)

private lemma band_mem (k : ℕ) (z : Euclidean n) (i : Fin n) : pack k z i ∈ band k :=
  ⟨add_lt_add_left (Real.arctan_mem_Ioo _).1 _,add_lt_add_left (Real.arctan_mem_Ioo _).2 _⟩

private lemma band_unique {j k : ℕ} {x : ℝ} (h : x ∈ band j) (g : x ∈ band k) : j = k := by
  have aux {p q : ℕ} (a : x ∈ band p) (b : x ∈ band q) : ¬ p < q := by
    intro l
    have le : (p : ℝ) + 1 ≤ q := by exact_mod_cast l
    linarith [mul_le_mul_of_nonneg_right le Real.pi_pos.le,a.2,b.1]
  exact le_antisymm (not_lt.mp (aux g h)) (not_lt.mp (aux h g))

private lemma piece (b : IsBoundaryless S)
    (conn : ∀ {X : Type u} [TopologicalSpace X] [ConnectedSpace X]
      (R : Manifold m a X), IsBoundaryless R → ∃ f : X → Euclidean n, Good R f)
    (U : Set M) (ho : IsOpen U) (hu : IsConnected U) (k : ℕ) (i : Fin n) :
    ∃ g : U → Euclidean n, IsEmbedding g ∧ (∀ x, g x i ∈ band k) ∧
      ∀ x : U, ∃ c ∈ S.smoothStructure.val, x.val ∈ c.source ∧
        ∃ F : Euclidean m → Euclidean n, ContDiffAt ℝ (⊤ : ℕ∞) F (c x.val).val ∧
          (∀ᶠ y : U in 𝓝 x, F (c y.val).val = g y) ∧
          Function.Injective (fderiv ℝ F (c x.val).val) := by
  have : ConnectedSpace U := Subtype.connectedSpace hu
  obtain ⟨R,_,eq,_⟩ := exists_openSubset_smoothManifold S U ho
  have chart (x : U) (c : ModelChart m a M) (hc : c ∈ S.smoothStructure.val)
      (hx : x.val ∈ c.source) :
      let d := c.subtypeRestr (s := ⟨U,ho⟩) ⟨x⟩
      d ∈ R.smoothStructure.val ∧ x ∈ d.source := by
    dsimp only
    rw [eq]
    exact ⟨subset_maximalExtension
      (openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _ S.smoothStructure.property.1 U ho)
      ⟨⟨x⟩,c,hc,rfl⟩,by simpa using hx⟩
  have br : IsBoundaryless R := by
    apply eq_empty_of_forall_notMem
    intro x h
    obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x.val
    obtain ⟨hd,hy⟩ := chart x c hc hx
    have bad : x.val ∈ boundary S :=
      ⟨c,hc,hx,(intrinsicBoundary_iff_chart R _ hd x hy).mp h⟩
    rw [b] at bad
    exact bad
  obtain ⟨f,hf⟩ := conn R br
  obtain ⟨em,re⟩ := extract (standardEuclideanManifold_standard n) (realize br (packGood hf k))
  refine ⟨_,em,fun x => band_mem k (f x) i,fun x => ?_⟩
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x.val
  obtain ⟨hd,hy⟩ := chart x c hc hx
  exact ⟨c,hc,hx,re x _ hd hy⟩

/-- The component containing x is a neighborhood both in the source and,
after mapping, in the subspace topology of the image. This lets us use the
inducing property on one component at a time, including for infinite unions. -/
private lemma assemble (b : IsBoundaryless S)
    (conn : ∀ {X : Type u} [TopologicalSpace X] [ConnectedSpace X]
      (R : Manifold m a X), IsBoundaryless R → ∃ f : X → Euclidean n, Good R f)
    (i : Fin n) : ∃ f : M → Euclidean n, Good S f := by
  classical
  have := S.topologicalManifold.secondCountable
  have := TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  let I := range (connectedComponent : M → Set M)
  let C : M → I := fun x => ⟨connectedComponent x,mem_range_self x⟩
  have op (j : I) : IsOpen j.val := by
    obtain ⟨_,x,rfl⟩ := j
    exact isOpen_connectedComponent
  have co (j : I) : IsConnected j.val := by
    obtain ⟨_,x,rfl⟩ := j
    exact isConnected_connectedComponent
  have ce (j : I) (x : j.val) : C x.val = j := by
    obtain ⟨_,y,rfl⟩ := j
    exact Subtype.ext (connectedComponent_eq x.property).symm
  have dis : Pairwise (Function.onFun Disjoint (fun j : I => j.val)) := by
    intro j k ne
    exact Set.disjoint_left.mpr fun x hx hy => ne ((ce j ⟨x,hx⟩).symm.trans (ce k ⟨x,hy⟩))
  have : Countable I := dis.countable_of_isOpen_disjoint op (fun j => (co j).nonempty)
  obtain ⟨code,inj⟩ := Countable.exists_injective_nat I
  choose g em tag re using fun j : I => piece b conn j.val (op j) (co j) (code j) i
  let f : M → Euclidean n := fun x => g (C x) ⟨x,mem_connectedComponent⟩
  have eq (j : I) (x : j.val) : f x.val = g j x := by
    have aux (y : M) (j : I) (e : C y = j) (h : y ∈ j.val) : f y = g j ⟨y,h⟩ := by
      subst j
      rfl
    exact aux x.val j (ce j x) x.property
  have loc (x : M) : f x i ∈ band (code (C x)) := tag _ _
  have sep (x y : M) (hy : f y i ∈ band (code (C x))) : y ∈ (C x).val := by
    rw [inj (band_unique hy (loc y))]
    exact mem_connectedComponent
  refine ⟨f,⟨isInducing_iff_nhds.mpr ?_,?_⟩,?_⟩
  · intro x
    let j := C x
    let p : j.val := ⟨x,mem_connectedComponent⟩
    have mem : range (Subtype.val : j.val → M) ∈ comap f (𝓝 (f x)) := by
      rw [Subtype.range_val]
      exact mem_comap.mpr ⟨(fun z : Euclidean n => z i) ⁻¹' band (code j),
        (isOpen_Ioo.preimage (continuous_apply i)).mem_nhds (loc x),fun y hy => sep x y hy⟩
    have eg : f ∘ (Subtype.val : j.val → M) = g j := funext (eq j)
    have nh := (em j).nhds_eq_comap p
    rw [← eg,← comap_comap] at nh
    have e := congrArg (map (Subtype.val : j.val → M)) nh
    rw [(op j).isOpenEmbedding_subtypeVal.map_nhds_eq] at e
    change 𝓝 x = map (Subtype.val : j.val → M) (comap Subtype.val (comap f (𝓝 (f x)))) at e
    rw [map_comap_of_mem mem] at e
    exact e
  · intro x y h
    let j := C x
    let p : j.val := ⟨x,mem_connectedComponent⟩
    let q : j.val := ⟨y,sep x y (h ▸ loc x)⟩
    exact congrArg Subtype.val ((em j).injective ((eq j p).symm.trans (h.trans (eq j q))))
  · intro x
    let j := C x
    let p : j.val := ⟨x,mem_connectedComponent⟩
    obtain ⟨c,hc,hx,F,hF,e,hi⟩ := re j p
    refine ⟨c,hc,hx,F,hF,?_,hi⟩
    rw [← show map (Subtype.val : j.val → M) (𝓝 p) = 𝓝 x from
      (op j).isOpenEmbedding_subtypeVal.map_nhds_eq p,eventually_map]
    exact e.mono fun y hy => hy.trans (eq j y).symm

theorem strongEmbedding_conditional
    (op : GeneralPosition.openEmbeddingType.{u}) (surf : LowDimension.closedSurfaceType.{u})
    (one : LowDimension.oneManifoldType.{u}) : strongEmbeddingType.{u} := by
  intro m a M _ S b hm
  obtain ⟨f,hf⟩ := assemble (n := 2*m) b
    (fun R br => connectedCase op surf one R br hm) ⟨0,by omega⟩
  exact ⟨_,standardEuclideanManifold_standard _,f,realize b hf⟩

end JointTopology.Differential

section
universe manual_level0
theorem _root_.«JointTopology».«Differential».«strongEmbedding» : _root_.«JointTopology».«Differential».«strongEmbeddingType».{manual_level0} :=
  @_root_.«JointTopology».«Differential».«strongEmbedding_conditional».{manual_level0} (@_root_.«JointTopology».«GeneralPosition».«openEmbedding».{manual_level0}) (@_root_.«JointTopology».«LowDimension».«closedSurface».{manual_level0}) (@_root_.«JointTopology».«LowDimension».«oneManifold».{manual_level0})
end
