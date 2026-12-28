import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Parametric

namespace JointTopology.Differential
open SmoothManifolds SmoothManifolds.ParametricTransversalityData
  SmoothManifolds.ProductData SmoothManifolds.ParametricTransversality
  SmoothManifolds.FiniteRegularity SmoothManifolds.DifferentialData
  Set Filter Topology MeasureTheory
open scoped ContDiff
universe u v
noncomputable section
set_option maxHeartbeats 1200000
local notation "D" => SmoothManifolds.FiniteRegularityData.chartDerivative
variable {m n k l d : ℕ} {a b c q : ModelKind} {M N X : Type u}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  {S : Manifold m a M} {T : Manifold n b N} {A : Manifold l q X}
  {s : Set N} {R : Manifold k c s}

private theorem viaMap {f : M → N} (hf : IsSmooth S T f)
    (hi : IsSmoothEmbedding R T Subtype.val) {j : X → M} (hj : IsSmooth A S j)
    (x : X) (ht : IsTransverseAt A T R (f ∘ j) x) :
    IsTransverseAt S T R f (j x) := by
  by_cases h : f (j x) ∈ s
  · obtain ⟨e,he,hx⟩ := A.smoothStructure.property.1.1 x
    obtain ⟨w,hw,hy⟩ := S.smoothStructure.property.1.1 (j x)
    obtain ⟨z,hz,hu⟩ := T.smoothStructure.property.1.1 (f (j x))
    obtain ⟨r,hr,hv⟩ := R.smoothStructure.property.1.1 ⟨_,h⟩
    have hg : IsSmooth A T (f ∘ j) :=
      manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hj hf
    have H := (DTransversality.chartTest A T R _ hg hi x h e z r he hz hr hx hu hv).1.mp ht
    apply (DTransversality.chartTest S T R _ hf hi _ h w z r hw hz hr hy hu hv).1.mpr
    rw [chartDerivative_comp ⊤ le_top e w z j f x hx (hj x).1
      ((hj x).2 e he w hw hx hy) ((hf _).2 w hw z hz hy hu)] at H
    apply top_unique
    rw [← H]
    refine sup_le_sup ?_ le_rfl
    rintro _ ⟨y,rfl⟩
    exact ⟨D e w j x y,rfl⟩
  · exact fun hh => (h hh).elim

private theorem derivativeOfExtension {f : M → N} {x : M}
    {w : ModelChart m a M} {z : ModelChart n b N} (hx : x ∈ w.source)
    {G} (h : ChartExtension w z f x G) :
    D w z f x = fderiv ℝ G (w x).val := by
  obtain ⟨U,ho,hu,hg,he⟩ := h
  exact coordinateDerivative_eq w _ x hx _ ⟨G,
    ((hg.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt,he⟩

private theorem transfer {f g : M → N} (hf : IsSmooth S T f) (hg : IsSmooth S T g)
    (hi : IsSmoothEmbedding R T Subtype.val) {j : X → M} (hj : IsSmooth A S j)
    (x : X) (ht : IsTransverseAt A T R (f ∘ j) x)
    (eq : g (j x) = f (j x))
    (de : ∀ w ∈ S.smoothStructure.val, ∀ z ∈ T.smoothStructure.val,
      j x ∈ w.source → f (j x) ∈ z.source → D w z g (j x) = D w z f (j x)) :
    IsTransverseAt A T R (g ∘ j) x := by
  by_cases h : g (j x) ∈ s
  · have h' : f (j x) ∈ s := eq ▸ h
    obtain ⟨e,he,hx⟩ := A.smoothStructure.property.1.1 x
    obtain ⟨w,hw,hy⟩ := S.smoothStructure.property.1.1 (j x)
    obtain ⟨z,hz,hu⟩ := T.smoothStructure.property.1.1 (f (j x))
    obtain ⟨r,hr,hv⟩ := R.smoothStructure.property.1.1 ⟨_,h'⟩
    have hu' : g (j x) ∈ z.source := eq.symm ▸ hu
    have sub : (⟨g (j x),h⟩ : s) = ⟨_,h'⟩ := Subtype.ext eq
    have H := (DTransversality.chartTest A T R (f ∘ j)
      (manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hj hf)
      hi x h' e z r he hz hr hx hu hv).1.mp ht
    apply (DTransversality.chartTest A T R (g ∘ j)
      (manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hj hg)
      hi x h e z r he hz hr hx hu' (sub.symm ▸ hv)).1.mpr
    have key : D e z (g ∘ j) x = D e z (f ∘ j) x := by
      rw [chartDerivative_comp ⊤ le_top e w z j g x hx (hj x).1
        ((hj x).2 e he w hw hx hy) ((hg _).2 w hw z hz hy hu'),
        chartDerivative_comp ⊤ le_top e w z j f x hx (hj x).1
        ((hj x).2 e he w hw hx hy) ((hf _).2 w hw z hz hy hu), de w hw z hz hy hu]
    change LinearMap.range (D e z (g ∘ j) x).toLinearMap ⊔
      LinearMap.range (D r z Subtype.val ⟨g (j x),h⟩).toLinearMap = ⊤
    rw [key,sub]
    exact H
  · exact fun hh => (h hh).elim

open private RegularAt from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_4
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type u} [TopologicalSpace P] {B : Manifold d .euclidean P}
  {p : ModelChart d .euclidean P} {F : E × M → N}

private theorem productSmooth (L : Euclidean d ≃L[ℝ] E)
    (hp : p ∈ B.smoothStructure.val) (hu : p.source = univ)
    (reg : ∀ y x, RegularAt S T F (L (p y).val,x))
    (C : ProductCoordinates d .euclidean m a q) (Q : Manifold (d+m) q (P × M))
    (hQ : Q.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C B.smoothStructure.val S.smoothStructure.val)) :
    IsSmooth Q T (fun z => F (L (p z.1).val,z.2)) := by
  let j := fun z : P × M => (L (p z.1).val,z.2)
  have hj : Continuous j :=
    (L.continuous.comp (continuous_subtype_val.comp
      ((continuous_iff_continuousAt.mpr fun y => p.continuousAt (by rw [hu]; trivial)).comp
        continuous_fst))).prodMk continuous_snd
  intro z
  obtain ⟨w,hw,hx⟩ := S.smoothStructure.property.1.1 z.2
  obtain ⟨e,he,hy⟩ := T.smoothStructure.property.1.1 (F (j z))
  let t := productChart C p w
  have ht : t ∈ Q.smoothStructure.val := by
    rw [hQ]
    exact subset_maximalExtension (productAtlas_isContDiffAtlas C _ _ _
      B.smoothStructure.property.1 S.smoothStructure.property.1) ⟨p,hp,w,hw,rfl⟩
  apply (manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    Q.smoothStructure.property.1 T.smoothStructure.property.1 (F ∘ j) z).mpr
  refine ⟨(reg z.1 z.2).1.comp (f := j) hj.continuousAt,t,ht,e,he,?_,hy,?_⟩
  · rw [productChart_source]; exact ⟨by rw [hu]; trivial,hx⟩
  obtain ⟨U,ho,hz,G,hG,eq⟩ := (reg z.1 z.2).2 w hw e he hx hy
  let K := (L.prodCongr (ContinuousLinearEquiv.refl ℝ (Euclidean m)))
  let J := C.linearEquiv.symm.trans K
  have val (y) : J (t y).val = (L (p y.1).val,(w y.2).val) := by
    simp [J,t,productChart_val,K]
  refine ⟨J ⁻¹' U,ho.preimage J.continuous,?_,G ∘ J,
    hG.comp J.contDiff.contDiffOn (mapsTo_preimage _ _),?_⟩
  · rw [mem_preimage,val]; exact hz
  filter_upwards [eq.comp_tendsto (hj.continuousAt (x := z))] with y h
  simp only [Function.comp_apply,val]
  exact h

private theorem positive (L : Euclidean d ≃L[ℝ] E)
    (hp : p ∈ B.smoothStructure.val) (hu : p.source = univ)
    (hi : IsSmoothEmbedding R T Subtype.val)
    (g : E → N) (hg : IsSmooth B T (fun y => g (L (p y).val))) (y : P)
    (onto : ∃ z ∈ T.smoothStructure.val, g (L (p y).val) ∈ z.source ∧
      Function.Surjective (fderiv ℝ (fun t => (z (g t)).val) (L (p y).val))) :
    IsTransverseAt B T R (fun y => g (L (p y).val)) y := by
  by_cases h : g (L (p y).val) ∈ s
  · obtain ⟨z,hz,hy,ho⟩ := onto
    obtain ⟨r,hr,hv⟩ := R.smoothStructure.property.1.1 ⟨_,h⟩
    have hx : y ∈ p.source := by rw [hu]; trivial
    apply (DTransversality.chartTest B T R _ hg hi y h p z r hp hz hr hx hy hv).1.mpr
    suffices H : Function.Surjective (D p z (fun y => g (L (p y).val)) y) by
      rw [LinearMap.range_eq_top.mpr H,top_sup_eq]
    let G := fun t => (z (g t)).val
    by_cases hd : DifferentiableAt ℝ G (L (p y).val)
    · have H : D p z (fun y => g (L (p y).val)) y =
          (fderiv ℝ G (L (p y).val)).comp L.toContinuousLinearMap :=
        coordinateDerivative_eq p _ y hx _ ⟨G ∘ L,
          hd.hasFDerivAt.comp _ L.hasFDerivAt,Eventually.of_forall fun _ => rfl⟩
      rw [H]
      exact ho.comp L.surjective
    · change Function.Surjective (fderiv ℝ G _) at ho
      rw [fderiv_zero_of_not_differentiableAt hd] at ho
      intro v
      obtain ⟨t,ht⟩ := ho v
      exact ⟨0,(map_zero _).trans ht⟩
  · exact fun hh => (h hh).elim

private theorem productTest {b' : ModelKind} (L : Euclidean d ≃L[ℝ] E)
    (hp : p ∈ B.smoothStructure.val) (hu : p.source = univ)
    (hi : IsSmoothEmbedding R T Subtype.val)
    (C : ProductCoordinates d .euclidean l q b') (Q : Manifold (d+l) b' (P × X))
    (hQ : Q.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C B.smoothStructure.val A.smoothStructure.val))
    {f : M → N} (hf : IsSmooth S T f) {j : X → M} (hj : IsSmooth A S j)
    (hg : IsSmooth Q T (fun z => F (L (p z.1).val,j z.2)))
    (hs : ∀ y, IsSmooth S T (fun x => F (L (p y).val,x)))
    (cases : ∀ y x, let t := L (p y).val
      (∃ z ∈ T.smoothStructure.val, F (t,j x) ∈ z.source ∧
        Function.Surjective (fderiv ℝ (fun u => (z (F (u,j x))).val) t)) ∨
      (IsTransverseAt A T R (f ∘ j) x ∧ F (t,j x) = f (j x) ∧
       ∀ w ∈ S.smoothStructure.val, ∀ z ∈ T.smoothStructure.val,
         j x ∈ w.source → f (j x) ∈ z.source →
         D w z (fun a => F (t,a)) (j x) = D w z f (j x))) :
    IsTransverse Q T R (fun z => F (L (p z.1).val,j z.2)) := by
  rintro ⟨y,x⟩
  rcases cases y x with h|⟨h,e,hd⟩
  · have hm : IsSmooth B Q (fun u => (u,x)) :=
      (differential_pair B A B C Q hQ id (fun _ => x)
        (manifoldContDiff_id _ _ B.smoothStructure.property.1) (smooth_constant B A x)).1
    exact viaMap hg hi hm y (positive L hp hu hi (fun u => F (u,j x))
      (manifoldContDiff_comp _ _ _ _ Q.smoothStructure.property.1.1 _ _ hm hg) y h)
  · exact viaMap hg hi (smooth_slice B A C Q hQ y) x (transfer hf (hs y) hi hj x h e hd)

private theorem radialSmooth {u : E}
    (h : ∀ t : unitInterval, ∀ x, RegularAt S T F (t.val • u,x)) :
    IsSmoothPathFamily S T (fun z => F (z.1.val • u,z.2)) := by
  let j := fun z : unitInterval × M => (z.1.val • u,z.2)
  have hj : Continuous j :=
    ((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk continuous_snd
  refine ⟨continuous_iff_continuousAt.mpr fun z =>
    (h z.1 z.2).1.comp (f := j) hj.continuousAt,?_⟩
  intro z w hw e he hx hy
  obtain ⟨U,ho,hz,G,hG,eq⟩ := (h z.1 z.2).2 w hw e he hx hy
  let J := fun t : ℝ × Euclidean m => (t.1 • u,t.2)
  have hJ : ContDiff ℝ (⊤ : ℕ∞) J :=
    (contDiff_fst.smul contDiff_const).prodMk contDiff_snd
  exact ⟨J ⁻¹' U,ho.preimage hJ.continuous,hz,G ∘ J,
    hG.comp hJ.contDiffOn (mapsTo_preimage _ _),eq.comp_tendsto (hj.tendsto z)⟩

open private smoothSection from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_4

private theorem nullFailures (L : Euclidean d ≃L[ℝ] E)
    (U : Set (Euclidean d)) (ho : IsOpen U) (h0 : 0 ∈ U)
    (hT : IsBoundaryless T) (hR : IsBoundaryless R)
    (hi : IsSmoothEmbedding R T Subtype.val)
    {f : M → N} (hf : IsSmooth S T f)
    (reg : ∀ y ∈ U, ∀ x, RegularAt S T F (L y,x))
    (tests : ∀ y ∈ U, ∀ x, let t := L y
      (∃ z ∈ T.smoothStructure.val, F (t,x) ∈ z.source ∧
        Function.Surjective (fderiv ℝ (fun u => (z (F (u,x))).val) t)) ∨
      (IsTransverseAt S T R f x ∧ IsBoundaryTransverseAt S T R f x ∧ F (t,x) = f x ∧
       ∀ w ∈ S.smoothStructure.val, ∀ z ∈ T.smoothStructure.val,
         x ∈ w.source → f x ∈ z.source →
         D w z (fun a => F (t,a)) x = D w z f x)) :
    volume {y ∈ U | ¬ (IsTransverse S T R (fun x => F (L y,x)) ∧
      IsBoundaryTransverse S T R (fun x => F (L y,x)))} = 0 := by
  let V := (fun x : ULift.{u} (Euclidean d) => x.down) ⁻¹' U
  have hv : IsOpen V := ho.preimage Homeomorph.ulift.continuous
  let e := (liftedEuclideanChart.{u} d).subtypeRestr (s := ⟨V,hv⟩) ⟨⟨ULift.up 0,h0⟩⟩
  have he : e.source = univ := by ext; simp [e]
  let B := RegularLevels.singleChartManifold e he
  have hp : e ∈ B.smoothStructure.val := RegularLevels.singleChartManifold_chart_mem e he
  have hy (y : V) : (e y).val ∈ U := y.property
  obtain ⟨A,hA,_,_⟩ := DCoordinates.boundary.{u,u} S
  obtain ⟨C,Q,_,hQ⟩ := exists_ordinaryProduct_smoothManifold B S (Or.inl rfl)
  have hb := exists_ordinaryProduct_smoothManifold B A (Or.inl rfl)
  have hk : productKind d .euclidean (m-1) .euclidean = .euclidean := by simp [productKind]
  rw [hk] at hb
  obtain ⟨C',Q',_,hQ'⟩ := hb
  have hg := productSmooth L hp he (fun y => reg _ (hy y)) C Q hQ
  have hj := smooth_boundary_product_inclusion B S A hA C Q hQ C' Q' hQ'
  have hg' : IsSmooth Q' T (fun z => F (L (e z.1).val,z.2.val)) :=
    manifoldContDiff_comp _ _ _ _ Q.smoothStructure.property.1.1 _ _ hj hg
  have hs (y : V) := smoothSection (reg _ (hy y))
  have hid := manifoldContDiff_id ⊤ _ S.smoothStructure.property.1
  have ht : IsTransverse Q T R (fun z => F (L (e z.1).val,z.2)) := by
    apply productTest (F := F) L hp he hi C Q hQ hf (j := id) hid hg hs
    intro y x
    rcases tests _ (hy y) x with h|⟨h,_,h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h,h'⟩
  have ht' : IsTransverse Q' T R (fun z => F (L (e z.1).val,z.2.val)) := by
    apply productTest (F := F) L hp he hi C' Q' hQ' hf hA.1 hg' hs
    intro y x
    rcases tests _ (hy y) x.val with h|⟨_,h,h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h x.property A hA,h'⟩
  have hB := manifoldContDiff_id ⊤ _ B.smoothStructure.property.1
  obtain ⟨bad,hn,_,good⟩ := Parametric.slices B B S T R A C Q C' Q' _
    (intrinsicBoundary_euclidean B) hB hB hA hQ hQ' hT hR hi hg ht ht'
  apply measure_mono_null _ (Parametric.coordinates B e hp he bad hn)
  rintro y ⟨h,fail⟩
  let z : V := ⟨ULift.up y,h⟩
  refine ⟨z,?_,rfl⟩
  by_contra hz
  exact fail (good z hz).2

/-- One parameter works simultaneously for the finite family and both tangent tests. -/
theorem finiteRelative : Contracts.finiteRelativeType.{u,v} := by
  intro m n a b M N _ _ S T hM hT f hf C hC ι _ k c s R hR W hW
  let O := fun i => {x | ¬ IsTransverseAt S T (R i) f x}ᶜ ∩
    {x | ¬ IsBoundaryTransverseAt S T (R i) f x}ᶜ
  have ho (i) : IsOpen (O i) := by
    obtain ⟨hc,hb,hi,_⟩ := hR i
    obtain ⟨h,h'⟩ := closedFailures S T (R i) f hf hc hb hi
    exact h.isOpen_compl.inter h'.isOpen_compl
  have sub : C ⊆ ⋂ i, O i := by
    intro x hx
    apply mem_iInter.mpr
    intro i
    obtain ⟨_,_,_,ht,hb⟩ := hR i
    exact ⟨not_not.mpr (ht x hx),not_not.mpr (hb x hx)⟩
  obtain ⟨d,_,r,hr,ρ,_,bounds,zeros,F,f0,reg,onto,flat,⟨V,hV,hCV,fixed⟩,g,eq,_,lim⟩ :=
    compactParameters S T hM hT f hf C _ hC (isOpen_iInter_of_finite ho) sub
  let L := (EuclideanSpace.equiv (Fin d) ℝ).symm
  let U := L ⁻¹' Metric.ball 0 r
  have hu : IsOpen U := Metric.isOpen_ball.preimage L.continuous
  have h0 : 0 ∈ U := by unfold U; rw [mem_preimage,map_zero]; exact Metric.mem_ball_self hr
  let good := fun i y => IsTransverse S T (R i) (fun x => F (L y,x)) ∧
    IsBoundaryTransverse S T (R i) (fun x => F (L y,x))
  have hn (i) : volume {y ∈ U | ¬ good i y} = 0 := by
    obtain ⟨_,hb,hi,_⟩ := hR i
    apply nullFailures (F := F) L U hu h0 hT hb hi hf (fun y hy x => reg (L y,x) hy)
    intro y hy x
    rcases (bounds x).1.eq_or_lt with h|h
    · have hx := mem_iInter.mp (zeros x h.symm) i
      obtain ⟨he,hd⟩ := flat (L y) hy x h.symm
      refine Or.inr ⟨not_not.mp hx.1,not_not.mp hx.2,he,?_⟩
      intro w hw z hz h1 h2
      obtain ⟨G,H,hG,hH,hD,_⟩ := hd w hw z hz h1 h2
      exact (derivativeOfExtension h1 hG).trans (hD.trans (derivativeOfExtension h1 hH).symm)
    · exact Or.inl (onto (L y) hy x h)
  have near := (L.continuous.tendsto 0)
  rw [map_zero] at near
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp (near (lim W hW))
  obtain ⟨y,hy,hclose,ht⟩ := Parametric.simultaneous U hu 0 h0 good hn δ hδ
  let u := L y
  have small : ∀ t : unitInterval, t.val • u ∈ Metric.ball 0 r ∧ g (t.val • u) ∈ W :=
    hsmall (show y ∈ Metric.ball 0 δ from hclose)
  have e : (g u).val = fun x => F (u,x) := funext (eq u hy)
  refine ⟨g u,by simpa using (small 1).2,?_,V,hV,hCV,?_,
    fun z => F (z.1.val • u,z.2),⟨radialSmooth (fun t x => reg _ (small t).1),?_,?_⟩,?_,?_⟩
  · rw [e]; exact ht
  · intro x hx
    exact (eq u hy x).trans ((fixed x hx).2 u hy).1
  · intro x
    simpa using f0 x
  · intro x
    simpa using (eq u hy x).symm
  · intro t x hx
    exact (((fixed x hx).2 u hy).2 t).2
  · intro t
    exact ⟨_,(small t).2,eq _ (small t).1⟩

end
end JointTopology.Differential
