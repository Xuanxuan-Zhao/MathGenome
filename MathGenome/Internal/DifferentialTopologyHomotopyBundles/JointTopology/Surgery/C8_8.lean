import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STubeShrink
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace JointTopology.Whitney
open SmoothManifolds BundleData BundleMetricData Bundle TubeData Filter Topology ContDiff
  FiniteRegularity InteriorInverse
open scoped RealInnerProductSpace
noncomputable section
universe u w z
local notation "H" n:max => EuclideanSpace ℝ (Fin n)
open private allCompact from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPlanes
open private scaledSecants from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_2
set_option maxHeartbeats 1000000

variable {n r m : ℕ}
private def Onto (P : Plane n) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : H n →L[ℝ] Y) := ∀ y, ∃ v ∈ P, L v = y

/-- Project preimages of a basis onto the nearby planes. -/
private theorem ontoLimit {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {P : ℕ → Plane n} {Q : Plane n}
    {L : ℕ → H n →L[ℝ] Y} {T : H n →L[ℝ] Y}
    (hp : PlaneLimit P Q) (hl : Tendsto L atTop (𝓝 T)) (ht : Onto Q T) :
    ∀ᶠ i in atTop, Onto (P i) (L i) := by
  let b := Module.finBasis ℝ Y
  choose v hv he using fun j => ht (b j)
  have hi : LinearIndependent ℝ (fun j => T (v j)) := by
    simp_rw [he]
    exact b.linearIndependent
  filter_upwards [projectedIndependent hp hl v hv hi] with i h
  have htop := h.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)
  have hs : ⊤ ≤ (P i).map (L i).toLinearMap := by
    rw [← htop]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨_, (P i).starProjection_apply_mem (v j),rfl⟩
  exact fun y => hs (Submodule.mem_top : y ∈ (⊤ : Submodule ℝ Y))

private def radial (F : H n → Euclidean m × H r) (x : H n) :=
  ((F x).1, ‖(F x).2‖ ^ 2)

private def row (L : H n →L[ℝ] Euclidean m × H r) (e : H r) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp L).prod
    ((innerSL ℝ e).comp ((ContinuousLinearMap.snd ℝ _ _).comp L))

/-- Scale the last row of the radial derivative by s i / 2, then undo the scaling after proving surjectivity. -/
private theorem radialLimit {F : H n → Euclidean m × H r} {a : H n}
    {x : ℕ → H n} {P : ℕ → Plane n} {Q : Plane n} {e : H r}
    {s : ℕ → ℝ} (hp : PlaneLimit P Q) (hx : Tendsto x atTop (𝓝 a))
    (hf : ContDiffAt ℝ ∞ F a) (hfx : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ F (x i))
    (he : Tendsto (fun i => s i • (F (x i)).2) atTop (𝓝 e)) (hne : e ≠ 0)
    (hv : ∃ v ∈ Q, fderiv ℝ F a v = (0,e))
    (hh : ∀ u, ∃ w ∈ Q, fderiv ℝ F a w = (u,0)) :
    ∀ᶠ i in atTop, Onto (P i) (fderiv ℝ (radial F) (x i)) := by
  have ho : Onto Q (row (fderiv ℝ F a) e) := by
    rintro ⟨u,t⟩
    obtain ⟨w,hw,ew⟩ := hh u
    obtain ⟨v,hv,ev⟩ := hv
    refine ⟨w + (t / ‖e‖ ^ 2) • v, Q.add_mem hw (Q.smul_mem _ hv), ?_⟩
    ext <;> simp [row, ew, ev,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))]
  have hc : Continuous (fun p : (H n →L[ℝ] Euclidean m × H r) × H r => row p.1 p.2) := by
    have ee : ∀ (p : (H n →L[ℝ] Euclidean m × H r) × H r), row p.1 p.2 =
        (ContinuousLinearMap.inl ℝ _ _).comp ((ContinuousLinearMap.fst ℝ _ _).comp p.1) +
        (ContinuousLinearMap.inr ℝ _ _).comp ((innerSL ℝ p.2).comp ((ContinuousLinearMap.snd ℝ _ _).comp p.1)) := by
      intro p; ext <;> simp [row]
    simp_rw [ee]
    fun_prop
  have ht := (hc.tendsto _).comp
    (((hf.continuousAt_fderiv (by simp)).tendsto.comp hx).prodMk_nhds he)
  have hs : ∀ᶠ i in atTop, s i ≠ 0 := by
    filter_upwards [he.eventually (eventually_ne_nhds hne)] with j hj
    exact fun h => hj (by simp [h])
  filter_upwards [ontoLimit hp ht ho, hfx, hs] with i hi hfi hsi
  have hd := (hfi.differentiableAt (by simp)).hasFDerivAt
  have eq := (hd.fst.prodMk hd.snd.norm_sq).fderiv
  rintro ⟨u,t⟩
  obtain ⟨w,hw,ew⟩ := hi (u,s i * (t / 2))
  refine ⟨w, hw, ?_⟩
  unfold radial
  rw [eq]
  change row (fderiv ℝ F (x i)) (s i • (F (x i)).2) w = _ at ew
  have h2 := congrArg Prod.snd ew
  simp [row] at h2
  refine Prod.ext ?_ ?_
  · have h1 := congrArg Prod.fst ew
    exact h1
  simp
  have := h2.resolve_right hsi
  linarith

/-- Normalize the ambient secants. Strict differentiability compares the two moving endpoints, and injectivity keeps the vertical limit nonzero. -/
private theorem extractVertical {F : H n → Euclidean m × H r} {a : H n}
    {x y : ℕ → H n} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 a))
    (hf : ContDiffAt ℝ ∞ F a) (hi : Function.Injective (fderiv ℝ F a))
    (h : ∀ᶠ i in atTop, F (y i) = ((F (x i)).1,0) ∧ (F (x i)).2 ≠ 0) :
    ∃ (φ : ℕ → ℕ) (s : ℕ → ℝ) (v : H n) (e : H r), StrictMono φ ∧
      Tendsto (fun i => s i • (x (φ i) - y (φ i))) atTop (𝓝 v) ∧
      Tendsto (fun i => s i • (F (x (φ i))).2) atTop (𝓝 e) ∧
      e ≠ 0 ∧ fderiv ℝ F a v = (0,e) := by
  let t := fun i => ‖x i - y i‖⁻¹
  let d := fun i => t i • (x i - y i)
  have hd : ∀ᶠ i in atTop, d i ∈ Metric.sphere (0 : H n) 1 := by
    filter_upwards [h] with i hi'
    have hn : x i - y i ≠ 0 := by
      intro he
      exact hi'.2 (by rw [sub_eq_zero.mp he,hi'.1])
    simp [d,t,norm_smul,hn]
  obtain ⟨v,hv,φ,hφ,hl⟩ := (isCompact_sphere (0 : H n) 1).tendsto_subseq' hd.frequently
  let L := fderiv ℝ F a
  have ht : Tendsto (fun i => t i • (F (x i) - F (y i) - L (x i - y i))) atTop (𝓝 0) :=
    ((hf.hasStrictFDerivAt (by simp)).isLittleO.comp_tendsto
      (hx.prodMk_nhds hy)).norm_right.tendsto_inv_smul_nhds_zero
  have ha : Tendsto (fun i => ((0 : Euclidean m), t (φ i) • (F (x (φ i))).2))
      atTop (𝓝 (L v)) := by
    have hh := (ht.comp hφ.tendsto_atTop).add ((L.continuous.tendsto v).comp hl)
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [hφ.tendsto_atTop.eventually h] with i hi'
    apply Prod.ext <;> simp [Function.comp,d,hi'.1,smul_sub]
  have hz : (L v).1 = 0 := by
    have hf0 : Tendsto (fun _ : ℕ => (0 : Euclidean m)) atTop (𝓝 (L v).1) := (continuous_fst.tendsto _).comp ha
    exact tendsto_nhds_unique hf0 tendsto_const_nhds
  refine ⟨φ,t ∘ φ,v,(L v).2,hφ,hl,(continuous_snd.tendsto _).comp ha,?_,Prod.ext hz rfl⟩
  intro he
  have hv0 : v = 0 := hi (show L v = L 0 by rw [map_zero]; exact Prod.ext hz he)
  simp [hv0] at hv


variable {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {A B : Stratum S} {c : ModelData.ModelChart n k M}

private theorem transfer {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : M} (hs : IsBoundaryless S) (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source)
    {f g : Euclidean n → Y} (h : ∀ᶠ y in 𝓝 x, f (c y).val = g (c y).val) :
    f =ᶠ[𝓝 (c x).val] g := by
  let D := ambientChart c
  have ha : x ∈ D.source := by
    refine ⟨hx, ?_⟩
    change (c x).val ∈ interior (ModelData.modelSet n k)
    by_contra hn
    have hb : x ∈ boundary S :=
      ⟨c,hc,hx,(mem_modelFace_iff_not_mem_interior (c x)).mpr hn⟩
    rw [hs] at hb
    exact hb
  have ht := D.symm.continuousAt (D.map_source ha) |>.tendsto
  rw [D.left_inv ha] at ht
  filter_upwards [ht.eventually h,D.open_target.eventually_mem (D.map_source ha)] with y hy hyt
  change f (D (D.symm y)) = g (D (D.symm y)) at hy
  rwa [D.right_inv hyt] at hy

private abbrev iso (n : ℕ) := (EuclideanSpace.equiv (Fin n) ℝ).symm
private def chosen (A : Stratum S) (a : A.carrier) :=
  Classical.choose (A.smooth.smoothStructure.property.1.1 a)
private theorem chosen_mem (A : Stratum S) (a : A.carrier) :
    chosen A a ∈ A.smooth.smoothStructure.val ∧ a ∈ (chosen A a).source :=
  Classical.choose_spec (A.smooth.smoothStructure.property.1.1 a)

private theorem inclusion (A : Stratum S) (a : A.carrier)
    (hc : c ∈ S.smoothStructure.val) (hx : a.val ∈ c.source) :
    ∃ I : Euclidean A.dim → H n, ContDiffAt ℝ ∞ I (chosen A a a).val ∧
      (∀ᶠ y in 𝓝 a, I (chosen A a y).val = coords c y.val) ∧
      ∀ v, v ∈ tangentPlane c A a ↔ ∃ w, fderiv ℝ I (chosen A a a).val w = v := by
  let d := chosen A a
  obtain ⟨hd,ha⟩ := chosen_mem A a
  obtain ⟨U,hU,hu,G,hG,he⟩ := ((A.embedded.1 a).2 d hd c hc ha hx)
  have hg : ContDiffAt ℝ ∞ G (d a).val := hG.contDiffAt (hU.mem_nhds hu)
  have hf := (hg.differentiableAt (by simp)).hasFDerivAt
  have eq : chartDerivative d c Subtype.val a = fderiv ℝ G (d a).val :=
    coordinateDerivative_eq d _ a ha _ ⟨G,hf,he⟩
  refine ⟨iso n ∘ G,(iso n).contDiff.contDiffAt.comp _ hg,
    he.mono (fun y hy => congrArg (iso n) hy),?_⟩
  intro v
  rw [((iso n).hasFDerivAt.comp _ hf).fderiv, ← eq]
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨w,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,rfl⟩

private theorem horizontal {a : A.carrier} (hc : c ∈ S.smoothStructure.val)
    (hx : a.val ∈ c.source) {F : H n → Euclidean A.dim × H r}
    (hf : ContDiffAt ℝ ∞ F (coords c a.val))
    (h : ∀ᶠ y in 𝓝 a, F (coords c y.val) = ((chosen A a y).val,0)) :
    ∀ u, ∃ w ∈ tangentPlane c A a, fderiv ℝ F (coords c a.val) w = (u,0) := by
  obtain ⟨I,hi,he,ht⟩ := inclusion A a hc hx
  obtain ⟨hd,ha⟩ := chosen_mem A a
  let L := ContinuousLinearMap.inl ℝ (Euclidean A.dim) (H r)
  have hg : F ∘ I =ᶠ[𝓝 (chosen A a a).val] L := by
    apply transfer A.noBoundary hd ha
    filter_upwards [he,h] with y hy hy'
    exact (congrArg F hy).trans hy'
  have hfi := (hf.differentiableAt (by simp)).hasFDerivAt
  rw [← he.self_of_nhds] at hfi
  have eq := (hfi.comp _ (hi.differentiableAt (by simp)).hasFDerivAt).unique
    (L.hasFDerivAt.congr_of_eventuallyEq hg)
  rw [he.self_of_nhds] at eq
  exact fun u => ⟨_,(ht _).mpr ⟨u,rfl⟩, DFunLike.congr_fun eq u⟩


/-- Whitney (a) supplies horizontal lifts and (b) supplies a lift of the limiting vertical direction. -/
private theorem localRank {a : A.carrier} (hc : c ∈ S.smoothStructure.val)
    (hx : a.val ∈ c.source) (hw : ConditionA c A B a ∧ ConditionB c A B a)
    {F : H n → Euclidean A.dim × H r} (p : M → A.carrier)
    (hp : Tendsto p (𝓝 a.val) (𝓝 a))
    (hf : ∀ᶠ y in 𝓝 a.val, ContDiffAt ℝ ∞ F (coords c y))
    (hi : Function.Injective (fderiv ℝ F (coords c a.val)))
    (h : ∀ᶠ y in 𝓝 a, F (coords c y.val) = ((chosen A a y).val,0))
    (he : ∀ᶠ y in 𝓝 a.val, y ∈ B.carrier →
      (F (coords c y)).1 = (chosen A a (p y)).val ∧ (F (coords c y)).2 ≠ 0) :
    ∀ᶠ y in 𝓝 a.val, ∀ hy : y ∈ B.carrier,
      Onto (tangentPlane c B ⟨y,hy⟩) (fderiv ℝ (radial F) (coords c y)) := by
  let := S.topologicalManifold.secondCountable
  by_contra hn
  obtain ⟨b,hb,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  simp only [not_forall] at hbad
  choose hB bad using hbad
  let z : ℕ → B.carrier := fun i => ⟨b i,hB i⟩
  obtain ⟨T,hT,ψ,hψ,hlim⟩ := (allCompact n).tendsto_subseq
    (x := fun i => (tangentPlane c B (z i)).starProjection)
    (fun _ => isStarProjection_starProjection)
  obtain ⟨Q,_,rfl⟩ := isStarProjection_iff_eq_starProjection.mp hT
  have hq : TangentLimit c B a.val (z ∘ ψ) Q := ⟨hb.comp hψ.tendsto_atTop,hlim⟩
  have hpa := hp.comp hq.1
  have hpy := (continuous_subtype_val.tendsto a).comp hpa
  have ht := (coords_continuousAt hx).tendsto
  obtain ⟨φ,s,v,e,hφ,hv,het,hne,ev⟩ :=
    extractVertical (ht.comp hq.1) (ht.comp hpy) hf.self_of_nhds hi (by
      filter_upwards [hpa.eventually h,hq.1.eventually he] with i h1 h2
      obtain ⟨h3,h4⟩ := h2 ((z ∘ ψ) i).property
      exact ⟨h1.trans (congrArg (fun u => (u, (0 : H r))) h3.symm),h4⟩)
  have hq' : TangentLimit c B a.val (z ∘ ψ ∘ φ) Q :=
    ⟨hq.1.comp hφ.tendsto_atTop, Tendsto.comp hq.2 hφ.tendsto_atTop⟩
  have hvq : v ∈ Q := scaledSecants hw.2 hq'
    (p := fun i => p ((z ∘ ψ ∘ φ) i).val) (hpy.comp hφ.tendsto_atTop) s hv
  have hor := horizontal hc hx hf.self_of_nhds h
  have hl := radialLimit hq'.2 (ht.comp hq'.1) hf.self_of_nhds
    (hq'.1.eventually hf) het hne ⟨v,hvq,ev⟩ (fun u => by
      obtain ⟨w,hw',ew⟩ := hor u
      exact ⟨w,hw.1 _ _ hq' hw',ew⟩)
  obtain ⟨i,hi'⟩ := hl.exists
  exact bad (ψ (φ i)) hi'

variable {ι : Type w} {E : A.carrier → Type z}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {D : BundleData.SmoothVectorBundle A.smooth r ι E} {g : SmoothFiberMetric D}
    (t : Tube A.smooth S Subtype.val g)

private theorem submersion {b : B.carrier} (hb : b.val ∈ t.domain)
    (hc : c ∈ S.smoothStructure.val) (hx : b.val ∈ c.source)
    (d : ModelData.ModelChart A.dim A.kind A.carrier) (hd : d ∈ A.smooth.smoothStructure.val)
    {F : H n → Euclidean A.dim × H r} (hf : ContDiffAt ℝ ∞ F (coords c b.val))
    (he : ∀ᶠ y in 𝓝 b.val, ∃ h : y ∈ t.domain, t.pi ⟨y,h⟩ ∈ d.source ∧
      radial F (coords c y) = ((d (t.pi ⟨y,h⟩)).val,t.rho ⟨y,h⟩))
    (hpos : 0 < t.rho ⟨b.val,hb⟩)
    (ho : Onto (tangentPlane c B b) (fderiv ℝ (radial F) (coords c b.val))) :
    TubeSubmersionAt A B t b hb := by
  obtain ⟨I,hi,ei,ht⟩ := inclusion B b hc hx
  obtain ⟨hd',hb'⟩ := chosen_mem B b
  obtain ⟨_,hs,_⟩ := he.self_of_nhds
  have hr : ContDiffAt ℝ ∞ (radial F) (I (chosen B b b).val) := by
    rw [ei.self_of_nhds]
    exact hf.fst.prodMk (hf.snd.norm_sq ℝ)
  refine ⟨hpos,_,hd',hb',d,hd,hs,radial F ∘ I,hr.comp _ hi,?_,?_⟩
  · rw [fderiv_comp _ (hr.differentiableAt (by simp)) (hi.differentiableAt (by simp)),
      ei.self_of_nhds]
    intro y
    obtain ⟨v,hv,ev⟩ := ho y
    obtain ⟨w,rfl⟩ := (ht v).mp hv
    exact ⟨w,ev⟩
  · filter_upwards [ei,(continuous_subtype_val.tendsto b).eventually he] with y hy hy'
    simpa only [Function.comp_apply, hy] using hy'


private theorem basisNorm {V : Type z} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin r) ℝ V) (G : LinearMap.BilinForm ℝ V)
    (h : ∀ j k, G (b j) (b k) = if j = k then 1 else 0) (v : V) :
    ‖iso r (b.equivFun v)‖ ^ 2 = G v v := by
  let x := b.equivFun v
  have he : G v v = G (b.equivFun.symm x) (b.equivFun.symm x) := by simp [x]
  rw [he,Module.Basis.equivFun_symm_apply,EuclideanSpace.real_norm_sq_eq]
  change ∑ j, (x j)^2 = _
  simp [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,h,sq]

/-- The columns of L are the orthonormal frame expressed in the given trivialization. -/
private theorem frameMap (a : A.carrier) (i : ι) (ha : a ∈ D.baseSet i)
    (g : SmoothFiberMetric D) :
    ∃ L : Euclidean A.dim → Euclidean r →L[ℝ] Euclidean r,
      ∀ᶠ y in 𝓝 a, y ∈ D.baseSet i ∧ y ∈ (chosen A a).source ∧
        ContDiffAt ℝ ∞ L (chosen A a y).val ∧
        ∃ e : Euclidean r ≃L[ℝ] Euclidean r,
          L (chosen A a y).val = e.toContinuousLinearMap ∧
          ∀ v : E y, ‖iso r (e.symm (D.trivialization i ⟨y,v⟩).2)‖ ^ 2 = g.form y v v := by
  let d := chosen A a
  obtain ⟨hd,hda⟩ := chosen_mem A a
  obtain ⟨f,hs,hb⟩ := STubeShrink.frames g i
  have hcol (j : Fin r) : ∃ G : Euclidean A.dim → Euclidean r,
      ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ G (d y).val ∧ G (d y).val =
        (D.trivialization i ⟨y,f j y⟩).2 := by
    obtain ⟨U,hU,hu,G,hG,he⟩ := (hs j a ha).2 d hd hda
    have ht : ContinuousAt (fun y => (d y).val) a :=
      continuous_subtype_val.continuousAt.comp (d.continuousAt hda)
    refine ⟨G,?_⟩
    filter_upwards [he, ht.eventually (hU.eventually_mem hu)] with y hy hy'
    exact ⟨hG.contDiffAt (hU.mem_nhds hy'),hy⟩
  choose G hG using hcol
  let R (j : Fin r) := ContinuousLinearMap.smulRightL ℝ (Euclidean r) (Euclidean r)
    (ContinuousLinearMap.proj j)
  let L := fun x => ∑ j, R j (G j x)
  refine ⟨L,?_⟩
  filter_upwards [eventually_all.mpr hG,(STubeShrink.baseOpen D i).eventually_mem ha,
    d.open_source.eventually_mem hda] with y hy hyi hyd
  obtain ⟨⟨b,eb⟩,hg⟩ := hb y hyi
  let C := D.fiberCoordinates i y hyi
  let e := (b.equivFun.symm.trans C).toContinuousLinearEquiv
  refine ⟨hyi,hyd,?_,e,?_,?_⟩
  · unfold L
    exact ContDiffAt.sum (fun j _ => (R j).contDiff.contDiffAt.comp _ (hy j).1)
  · apply ContinuousLinearMap.ext
    intro v
    change (∑ j, R j (G j (d y).val)) v = C (b.equivFun.symm v)
    rw [Module.Basis.equivFun_symm_apply,map_sum,sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,eb,(hy j).2]
    rfl
  · intro v
    change ‖iso r (b.equivFun (C.symm (C v)))‖ ^ 2 = _
    rw [C.symm_apply_apply]
    exact basisNorm b _ (by intro j k; rw [eb,eb]; exact hg _ _) v


private theorem injective_of_inverse {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : M} (hs : IsBoundaryless S) (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source)
    {F : H n → Y} {G : Y → Euclidean n} (hf : ContDiffAt ℝ ∞ F (coords c x))
    (hg : ContDiffAt ℝ ∞ G (F (coords c x)))
    (h : ∀ᶠ y in 𝓝 x, G (F (coords c y)) = (c y).val) :
    Function.Injective (fderiv ℝ F (coords c x)) := by
  have he : (G ∘ F) ∘ iso n =ᶠ[𝓝 (c x).val] id :=
    transfer hs hc hx h
  have hh := ((hg.differentiableAt (by simp)).hasFDerivAt.comp _
      (hf.differentiableAt (by simp)).hasFDerivAt)
  have eq := (hh.comp (c x).val (iso n).hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq he)
  intro v w hv
  have h' (v : H n) :
      fderiv ℝ G (F (coords c x)) (fderiv ℝ F (coords c x) v) = (iso n).symm v :=
    DFunLike.congr_fun eq ((iso n).symm v)
  apply (iso n).symm.injective
  rw [← h',← h',hv]

/-- Compose the inverse tube map with the bundle chart and the inverse frame matrix. The forward tube map gives a smooth left inverse in ambient coordinates. -/
private theorem tubeCoords (a : A.carrier) (hc : c ∈ S.smoothStructure.val)
    (hx : a.val ∈ c.source) :
    ∃ (F : H n → Euclidean A.dim × H r) (p : M → A.carrier),
      Tendsto p (𝓝 a.val) (𝓝 a) ∧
      Function.Injective (fderiv ℝ F (coords c a.val)) ∧
      ∀ᶠ y in 𝓝 a.val, ContDiffAt ℝ ∞ F (coords c y) ∧
        ∃ h : y ∈ t.domain, p y = t.pi ⟨y,h⟩ ∧ p y ∈ (chosen A a).source ∧
          radial F (coords c y) = ((chosen A a (p y)).val,t.rho ⟨y,h⟩) := by
  let d := chosen A a
  obtain ⟨hd,hda⟩ := chosen_mem A a
  obtain ⟨i,hi⟩ := D.covers a
  obtain ⟨L,hL⟩ := frameMap a i hi g
  let C := D.coordinates.linearEquiv
  let b := bundleChart D.coordinates (D.trivialization i) d
  have hb := D.chart_mem i d hd
  have ha := (STube.containsCenter t).1 (show a.val ∈ Set.range (Subtype.val : A.carrier → M)
    from ⟨a,rfl⟩)
  let q := t.chart.symm ⟨a.val,ha⟩
  obtain ⟨U,hu,eu⟩ := t.backward ⟨a.val,ha⟩
  obtain ⟨V,hv,ev⟩ := t.forward q
  have eq : U a.val = q.val := eu ⟨a.val,ha⟩
  have eqv : V q.val = a.val := by
    rw [ev q]
    simp [q]
  let p : M → A.carrier := fun y => (U y).proj
  have ep : p a.val = a := (congrArg TotalSpace.proj eq).trans
    ((STube.containsCenter t).2 a ha).1
  have hp : Tendsto p (𝓝 a.val) (𝓝 a) := by
    have h : ContinuousAt p a.val := (STubeShrink.projCont D).continuousAt.comp hu.1
    have ht := h.tendsto
    rw [ep] at ht
    exact ht
  have hba : U a.val ∈ b.source := by
    rw [mem_bundleChart_source,D.trivialization_baseSet i]
    change p a.val ∈ _ ∧ p a.val ∈ _
    rw [ep]
    exact ⟨hi,hda⟩
  obtain ⟨W,hW,hw,R,hR,eR⟩ := hu.2 c hc b hb hx hba
  obtain ⟨Z,hZ,hz,J,hJ,eJ⟩ := hv.2 b hb c hc (eq ▸ hba) (eqv.symm ▸ hx)
  let K := C.symm ∘ R ∘ (iso n).symm
  let F : H n → Euclidean A.dim × H r := fun x =>
    ((K x).1, iso r ((L (K x).1).inverse (K x).2))
  let G : Euclidean A.dim × H r → Euclidean n := fun x =>
    J (C (x.1, L x.1 ((iso r).symm x.2)))
  have ht : ContinuousAt (fun y => (c y).val) a.val :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  have aux : ∀ᶠ y in 𝓝 a.val, ContDiffAt ℝ ∞ F (coords c y) ∧
      G (F (coords c y)) = J (b (U y)).val ∧
      ∃ h : y ∈ t.domain, p y = t.pi ⟨y,h⟩ ∧ p y ∈ d.source ∧
        radial F (coords c y) = ((d (p y)).val,t.rho ⟨y,h⟩) := by
    filter_upwards [eR,ht.eventually (hW.eventually_mem hw),hp.eventually hL,
      t.open_domain.eventually_mem ha] with y hy hyw hyl hyt
    obtain ⟨hyi,hyd,hl,e,ee,hen⟩ := hyl
    have hyb : (U y).proj ∈ (D.trivialization i).baseSet := by
      rw [D.trivialization_baseSet]; exact hyi
    have eB : (b (U y)).val = C ((d (p y)).val,(D.trivialization i (U y)).2) :=
      bundleChart_val _ _ _ _ hyb
    have ek : K (coords c y) = ((d (p y)).val,(D.trivialization i (U y)).2) := by
      change C.symm (R (c y).val) = _
      rw [show R (c y).val = (b (U y)).val from hy,eB,C.symm_apply_apply]
    have hk : ContDiffAt ℝ ∞ K (coords c y) :=
      C.symm.contDiff.contDiffAt.comp _ ((hR.contDiffAt (hW.mem_nhds hyw)).comp
        (f := ⇑(iso n).symm) _ (iso n).symm.contDiff.contDiffAt)
    have el : L (K (coords c y)).1 = e.toContinuousLinearMap := by rw [ek]; exact ee
    have hl' : ContDiffAt ℝ ∞ L (K (coords c y)).1 := by rw [ek]; exact hl
    have hinv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (L (K (coords c y)).1) := by
      rw [el]; exact contDiffAt_map_inverse e
    have ef : F (coords c y) = ((d (p y)).val,iso r (e.symm (D.trivialization i (U y)).2)) := by
      unfold F
      rw [el,ContinuousLinearMap.inverse_equiv,ek]
      rfl
    refine ⟨hk.fst.prodMk ((iso r).contDiff.contDiffAt.comp _
      ((hinv.comp (f := fun z => L (K z).1) (coords c y)
        (hl'.comp (f := fun z => (K z).1) (coords c y) hk.fst)).clm_apply hk.snd)),?_,hyt,
      congrArg TotalSpace.proj (eu ⟨y,hyt⟩),hyd,?_⟩
    · rw [ef,eB]
      change J (C ((d (p y)).val,L (d (p y)).val ((iso r).symm (iso r
        (e.symm (D.trivialization i (U y)).2))))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply,show L (d (p y)).val = _ from ee]
      simp
    · unfold radial
      rw [ef]
      refine Prod.ext rfl ?_
      change ‖iso r (e.symm (D.trivialization i (U y)).2)‖ ^ 2 = normSq g _
      exact (hen (U y).2).trans (congrArg (normSq g) (eu ⟨y,hyt⟩))
  refine ⟨F,p,hp,?_,aux.mono (fun _ h => ⟨h.1,h.2.2⟩)⟩
  have htU : Tendsto U (𝓝 a.val) (𝓝 q.val) := eq ▸ hu.1.tendsto
  apply injective_of_inverse t.ambient hc hx aux.self_of_nhds.1 (G := G)
  · obtain ⟨_,_,hl,e,ee,_⟩ := hL.self_of_nhds
    have hfst : (F (coords c a.val)).1 = (d a).val := by
      obtain ⟨_,_,_,he⟩ := aux.self_of_nhds.2.2
      rw [ep] at he
      exact congrArg Prod.fst he
    have hj : ContDiffAt ℝ ∞ J (C ((F (coords c a.val)).1,
        L (F (coords c a.val)).1 ((iso r).symm (F (coords c a.val)).2))) := by
      have er : R (c a.val).val = (b q.val).val := by
        rw [← eq]; exact eR.self_of_nhds
      have ek : K (coords c a.val) = C.symm (b q.val).val := congrArg C.symm er
      have el : L (K (coords c a.val)).1 = e.toContinuousLinearMap := by
        change L (F (coords c a.val)).1 = _
        rw [hfst]; exact ee
      unfold F
      simp only [el,ContinuousLinearMap.inverse_equiv,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.apply_symm_apply,
        Prod.mk.eta]
      rw [ek,C.apply_symm_apply]
      exact hJ.contDiffAt (hZ.mem_nhds hz)
    have hl' : ContDiffAt ℝ ∞ L (F (coords c a.val)).1 := by rw [hfst]; exact hl
    have hm : ContDiffAt ℝ ∞ (fun x : Euclidean A.dim × H r =>
        (x.1,L x.1 ((iso r).symm x.2))) (F (coords c a.val)) :=
      contDiffAt_fst.prodMk ((hl'.comp (f := Prod.fst) _ contDiffAt_fst).clm_apply
        ((iso r).symm.contDiff.contDiffAt.comp _ contDiffAt_snd))
    exact hj.comp (F (coords c a.val)) (C.contDiff.contDiffAt.comp _ hm)
  · filter_upwards [aux,htU.eventually eJ,t.open_domain.eventually_mem ha] with y hy hj hyt
    rw [hy.2.1]
    have ey : V (U y) = y := by
      rw [show U y = _ from eu ⟨y,hyt⟩,ev (t.chart.symm ⟨y,hyt⟩)]
      exact congrArg Subtype.val (t.chart.apply_symm_apply ⟨y,hyt⟩)
    exact hj.trans (congrArg (fun x => (c x).val) ey)

private theorem offCenter (hAB : Disjoint A.carrier B.carrier)
    {y : M} (hy : y ∈ B.carrier) (h : y ∈ t.domain) : 0 < t.rho ⟨y,h⟩ := by
  have aux (q : disk g t.radius) (hq : (t.chart q).val ∈ B.carrier) :
      0 < normSq g q.val := by
    rcases q with ⟨⟨x,v⟩,hv⟩
    apply g.positive x v
    intro he
    subst v
    rw [t.zero] at hq
    exact Set.disjoint_left.mp hAB x.property hq
  apply aux (t.chart.symm ⟨y,h⟩)
  rwa [t.chart.apply_symm_apply]

private theorem goodNear (hAB : Disjoint A.carrier B.carrier)
    (a : A.carrier) (hw : ∀ c ∈ S.smoothStructure.val, a.val ∈ c.source →
      ConditionA c A B a ∧ ConditionB c A B a) :
    ∀ᶠ y in 𝓝 a.val, ∀ (hy : y ∈ B.carrier) (h : y ∈ t.domain),
      TubeSubmersionAt A B t ⟨y,hy⟩ h := by
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 a.val
  obtain ⟨F,p,hp,hi,he⟩ := tubeCoords t a hc hx
  have hl : ∀ᶠ y in 𝓝 a, F (coords c y.val) = ((chosen A a y).val,0) := by
    filter_upwards [(continuous_subtype_val.tendsto a).eventually he] with y hy
    obtain ⟨_,h,ep,_,eq⟩ := hy
    obtain ⟨e1,e2⟩ := (STube.containsCenter t).2 y h
    rw [ep,e1,e2] at eq
    have h1 := congrArg Prod.fst eq
    have h2 : ‖(F (coords c y.val)).2‖ ^ 2 = 0 := congrArg Prod.snd eq
    exact Prod.ext h1 (by simpa using h2)
  have ho := localRank hc hx (hw c hc hx) p hp (he.mono (fun _ h => h.1)) hi hl (by
    filter_upwards [he] with y hy
    intro hyb
    obtain ⟨_,h,_,_,eq⟩ := hy
    have h1 := congrArg Prod.fst eq
    have h2 : ‖(F (coords c y)).2‖ ^ 2 = t.rho ⟨y,h⟩ := congrArg Prod.snd eq
    refine ⟨h1,fun hn => (offCenter t hAB hyb h).ne' ?_⟩
    rw [← h2,hn]; simp)
  filter_upwards [ho,he.eventually_nhds,c.open_source.eventually_mem hx] with y hy hey hyc
  intro hyb h
  refine submersion t (b := ⟨y,hyb⟩) h hc hyc _ (chosen_mem A a).1
    hey.self_of_nhds.1 ?_ (offCenter t hAB hyb h) (hy hyb)
  filter_upwards [hey] with z hz
  obtain ⟨_,hz',ep,hd,eq⟩ := hz
  exact ⟨hz',ep ▸ hd,by rw [← ep]; exact eq⟩

theorem tubeRank : tubeRankType := by
  intro n r k M _ S A B hAB hw ι E _ _ _ D g t
  let V := {y : M | ∀ (hy : y ∈ B.carrier) (h : y ∈ t.domain),
    TubeSubmersionAt A B t ⟨y,hy⟩ h}
  have hV : Set.range (Subtype.val : A.carrier → M) ⊆ interior V := by
    rintro _ ⟨a,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (goodNear t hAB a (hw a))
  obtain ⟨q,hq,hv,ht,eq⟩ := STubeShrink.tubeShrink t _ isOpen_interior hV
  refine ⟨q,hq,ht,eq,?_⟩
  intro b hb
  have hgood : TubeSubmersionAt A B t b (ht hb) :=
    (show b.val ∈ V from interior_subset (hv hb)) b.property (ht hb)
  obtain ⟨hpos,c,hc,hbc,d,hd,hbd,F,hf,hs,he⟩ := hgood
  have epi (y : M) (h : y ∈ q.domain) : q.pi ⟨y,h⟩ = t.pi ⟨y,ht h⟩ :=
    congrArg TotalSpace.proj (eq ⟨y,h⟩ (ht h))
  have erho (y : M) (h : y ∈ q.domain) : q.rho ⟨y,h⟩ = t.rho ⟨y,ht h⟩ :=
    congrArg (normSq g) (eq ⟨y,h⟩ (ht h))
  refine ⟨by rwa [erho],c,hc,hbc,d,hd,by rwa [epi],F,hf,hs,?_⟩
  filter_upwards [he,(continuous_subtype_val.tendsto b).eventually
    (q.open_domain.eventually_mem hb)] with y hy h
  obtain ⟨_,hy',ey⟩ := hy
  refine ⟨h,?_⟩
  rw [epi,erho]
  exact ⟨hy',ey⟩

end
end JointTopology.Whitney

