import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Parametric

namespace JointTopology.Differential
open SmoothManifolds
  SmoothManifolds.ProductData SmoothManifolds.BoundaryRegularLevelData
  SmoothManifolds.ParametricTransversality SmoothManifolds.DifferentialData
  SmoothManifolds.FiniteRegularityData SmoothManifolds.ParametricTransversalityData
  Set Filter Topology MeasureTheory
open private pull from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
noncomputable section
universe u
set_option maxHeartbeats 800000

local notation "CD" => SmoothManifolds.FiniteRegularityData.chartDerivative

variable {m n k l d : ℕ} {a b c q : ModelKind}
  {M N X P : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace X] [TopologicalSpace P]
  {S : Manifold m a M} {T : Manifold n b N} {s : Set N} {R : Manifold k c s}
  {A : Manifold l q X}

private theorem viaMap (hi : IsSmoothEmbedding R T Subtype.val)
    {i : X → M} {f : M → N} (hi' : IsSmooth A S i) (hf : IsSmooth S T f)
    (x : X) (ht : IsTransverseAt A T R (f ∘ i) x) :
    IsTransverseAt S T R f (i x) := by
  by_cases h : f (i x) ∈ s
  · obtain ⟨e,he,hx⟩ := A.smoothStructure.property.1.1 x
    obtain ⟨j,hj,hy⟩ := S.smoothStructure.property.1.1 (i x)
    obtain ⟨t,ht',hz⟩ := T.smoothStructure.property.1.1 (f (i x))
    obtain ⟨r,hr,hw⟩ := R.smoothStructure.property.1.1 ⟨_,h⟩
    have hc : IsSmooth A T (f ∘ i) :=
      manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hi' hf
    have hh := (DTransversality.chartTest A T R _ hc hi x h e t r he ht' hr hx hz hw).1.mp ht
    apply (DTransversality.chartTest S T R _ hf hi _ h j t r hj ht' hr hy hz hw).1.mpr
    rw [FiniteRegularity.chartDerivative_comp ⊤ (by simp) e j t i f x hx (hi' x).1
      ((hi' x).2 e he j hj hx hy) ((hf _).2 j hj t ht' hy hz)] at hh
    apply top_unique
    rw [← hh]
    refine sup_le_sup ?_ le_rfl
    rintro _ ⟨v,rfl⟩
    exact ⟨CD e j i x v,rfl⟩
  · exact fun hh => (h hh).elim

private theorem transfer (hi : IsSmoothEmbedding R T Subtype.val)
    {f g : M → N} (hf : IsSmooth S T f) (hg : IsSmooth S T g)
    {i : X → M} (hi' : IsSmooth A S i) (x : X)
    (ht : IsTransverseAt A T R (f ∘ i) x)
    (eq : g (i x) = f (i x))
    (de : ∀ j ∈ S.smoothStructure.val, ∀ t ∈ T.smoothStructure.val,
      i x ∈ j.source → f (i x) ∈ t.source →
      CD j t g (i x) = CD j t f (i x)) :
    IsTransverseAt A T R (g ∘ i) x := by
  by_cases h : f (i x) ∈ s
  · obtain ⟨e,he,hx⟩ := A.smoothStructure.property.1.1 x
    obtain ⟨j,hj,hy⟩ := S.smoothStructure.property.1.1 (i x)
    obtain ⟨t,ht',hz⟩ := T.smoothStructure.property.1.1 (f (i x))
    obtain ⟨r,hr,hw⟩ := R.smoothStructure.property.1.1 ⟨_,h⟩
    have hc : IsSmooth A T (f ∘ i) :=
      manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hi' hf
    have hd : IsSmooth A T (g ∘ i) :=
      manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hi' hg
    have h' : g (i x) ∈ s := eq ▸ h
    have hz' : g (i x) ∈ t.source := eq ▸ hz
    have ee : (⟨g (i x),h'⟩ : s) = ⟨_,h⟩ := Subtype.ext eq
    have hw' : (⟨g (i x),h'⟩ : s) ∈ r.source := ee ▸ hw
    have hh := (DTransversality.chartTest A T R _ hc hi x h e t r he ht' hr hx hz hw).1.mp ht
    apply (DTransversality.chartTest A T R _ hd hi x h' e t r he ht' hr hx hz' hw').1.mpr
    have D := (hi' x).2 e he j hj hx hy
    rw [FiniteRegularity.chartDerivative_comp ⊤ (by simp) e j t i f x hx (hi' x).1 D
      ((hf _).2 j hj t ht' hy hz)] at hh
    simp only [Function.comp_apply] at ee ⊢
    rw [ee]
    rw [FiniteRegularity.chartDerivative_comp ⊤ (by simp) e j t i g x hx (hi' x).1 D
      ((hg _).2 j hj t ht' hy hz'), de j hj t ht' hy hz]
    exact hh
  · exact fun hh => (h (eq ▸ (show g (i x) ∈ s from hh))).elim


private theorem domainChart (U : Set (ULift.{u} (Euclidean d))) (ho : IsOpen U)
    (hne : Nonempty U) :
    ∃ (D : Manifold d .euclidean U) (e : ModelChart d .euclidean U),
      e ∈ D.smoothStructure.val ∧ e.source = univ ∧ ∀ p, (e p).val = p.val.down := by
  let j := liftedEuclideanChart.{u} d
  have ha : IsContDiffAtlas (⊤ : ℕ∞) {j} := by
    constructor
    · intro p
      exact ⟨j,rfl,mem_univ _⟩
    · rintro e (rfl : e = j) t (rfl : t = _)
      constructor <;> intro x hx
      all_goals
        refine ⟨univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,?_⟩
        intro y hy hyU
        rfl
  let L : Manifold d .euclidean (ULift.{u} (Euclidean d)) :=
    ⟨⟨inferInstance,inferInstance,{j},ha.1⟩,⟨_,maximalExtension_isMaximal ha⟩⟩
  obtain ⟨D,_,hD,_⟩ := exists_openSubset_smoothManifold L U ho
  refine ⟨D,j.subtypeRestr (s := ⟨U,ho⟩) hne,?_,?_,fun _ => rfl⟩
  · rw [hD]
    exact subset_maximalExtension
      (openSubsetAtlas_isContDiffAtlas _ _ L.smoothStructure.property.1 U ho)
      ⟨hne,j,subset_maximalExtension ha rfl,rfl⟩
  · ext p
    simp [j]


private theorem parameterTest (hi : IsSmoothEmbedding R T Subtype.val)
    {D : Manifold d .euclidean P} {e : ModelChart d .euclidean P}
    (he : e ∈ D.smoothStructure.val) (hs : e.source = univ)
    (L : Euclidean d ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → N)
    (hf : IsSmooth D T (fun p => F (L (e p).val))) (p : P)
    (h : ∃ t ∈ T.smoothStructure.val, F (L (e p).val) ∈ t.source ∧
      Function.Surjective (fderiv ℝ (fun y => (t (F y)).val) (L (e p).val))) :
    IsTransverseAt D T R (fun p => F (L (e p).val)) p := by
  let g := fun p => F (L (e p).val)
  by_cases hy : g p ∈ s
  · obtain ⟨t,ht,hz,honto⟩ := h
    obtain ⟨r,hr,hw⟩ := R.smoothStructure.property.1.1 ⟨_,hy⟩
    have hp : p ∈ e.source := hs.symm ▸ mem_univ _
    obtain ⟨G,hG,hrep⟩ := FiniteRegularity.chartDerivative_exists ⊤ (by simp) e t g p
      ((hf p).2 e he t ht hp hz)
    let j : EuclideanSpace ℝ (Fin d) → SmoothManifolds.ModelData.ModelSpace d .euclidean := fun y => ⟨L.symm y,mem_univ _⟩
    have hj : Continuous j := L.symm.continuous.subtype_mk _
    have hjp : j (L (e p).val) = e p := Subtype.ext (L.symm_apply_apply _)
    have htend : Tendsto j (𝓝 (L (e p).val)) (𝓝 (e p)) := by
      simpa only [hjp] using (show Tendsto j (𝓝 (L (e p).val)) (𝓝 (j (L (e p).val))) from hj.continuousAt)
    have htend' : Tendsto (e.symm ∘ j) (𝓝 (L (e p).val)) (𝓝 p) :=
      (e.tendsto_symm hp).comp htend
    have hder : HasFDerivAt (fun y => (t (F y)).val)
        ((CD e t g p).comp L.symm.toContinuousLinearMap) (L (e p).val) := by
      have hg : HasFDerivAt G (CD e t g p) (L.symm (L (e p).val)) := by simpa using hG
      apply (hg.comp _ L.symm.toContinuousLinearMap.hasFDerivAt).congr_of_eventuallyEq
      filter_upwards [hrep.comp_tendsto htend',htend.eventually
        (e.open_target.mem_nhds (e.map_source hp))] with y hy' hyt
      change G (e (e.symm (j y))).val = (t (F (L (e (e.symm (j y))).val))).val at hy'
      rw [e.right_inv hyt] at hy'
      simpa [j] using hy'.symm
    rw [hder.fderiv] at honto
    apply (DTransversality.chartTest D T R g hf hi p hy e t r he ht hr hp hz hw).1.mpr
    apply top_unique
    intro y _
    obtain ⟨v,hv⟩ := honto y
    exact le_sup_left (a := LinearMap.range (CD e t g p).toLinearMap)
      (show y ∈ LinearMap.range (CD e t g p).toLinearMap from ⟨L.symm v,hv⟩)
  · exact fun hh => (hy hh).elim


private abbrev Joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Manifold m a M) (T : Manifold n b N) (F : E × M → N) (z : E × M) :=
  ContinuousAt F z ∧ ∀ j ∈ S.smoothStructure.val, ∀ t ∈ T.smoothStructure.val,
    z.2 ∈ j.source → F z ∈ t.source →
      JointExtension (fun w => (w.1,(j w.2).val)) (fun w => (t (F w)).val) z

private theorem smoothProduct {D : Manifold d .euclidean P} {e : ModelChart d .euclidean P}
    (he : e ∈ D.smoothStructure.val) (hs : e.source = univ)
    (L : Euclidean d ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (C : ProductCoordinates d .euclidean m a q) (Q : Manifold (d+m) q (P × M))
    (hQ : Q.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C D.smoothStructure.val S.smoothStructure.val))
    (F : EuclideanSpace ℝ (Fin d) × M → N)
    (hf : ∀ p x, Joint S T F (L (e p).val,x)) :
    IsSmooth Q T (fun z => F (L (e z.1).val,z.2)) := by
  let i := fun z : P × M => (L (e z.1).val,z.2)
  have hc : Continuous i :=
    (L.continuous.comp (continuous_subtype_val.comp
      ((continuous_iff_continuousAt.mpr fun p => e.continuousAt (by rw [hs]; trivial)).comp
        continuous_fst))).prodMk continuous_snd
  intro z
  obtain ⟨j,hj,hx⟩ := S.smoothStructure.property.1.1 z.2
  obtain ⟨t,ht,hy⟩ := T.smoothStructure.property.1.1 (F (i z))
  have ha := productAtlas_isContDiffAtlas C ⊤ _ _
    D.smoothStructure.property.1 S.smoothStructure.property.1
  have hm : productChart C e j ∈ Q.smoothStructure.val := by
    rw [hQ]
    exact subset_maximalExtension ha ⟨e,he,j,hj,rfl⟩
  apply (manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    Q.smoothStructure.property.1 T.smoothStructure.property.1 _ z).mpr
  refine ⟨(hf z.1 z.2).1.comp (f := i) hc.continuousAt,productChart C e j,hm,t,ht,
    by rw [productChart_source]; exact ⟨by rw [hs]; trivial,hx⟩,hy,?_⟩
  let J := fun y => (L (C.linearEquiv.symm y).1,(C.linearEquiv.symm y).2)
  exact pull (h := i) (y := z) ((hf z.1 z.2).2 j hj t ht hx hy) hc.continuousAt
    (fun w => (productChart C e j w).val) J (by unfold J; fun_prop)
    (by intro w; simp [J,i,productChart_val])

private theorem productTest (hi : IsSmoothEmbedding R T Subtype.val)
    (D : Manifold d .euclidean P) (S : Manifold m a M)
    (C : ProductCoordinates d .euclidean m a q) (Q : Manifold (d+m) q (P × M))
    (hQ : Q.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C D.smoothStructure.val S.smoothStructure.val))
    (G : P × M → N) (hg : IsSmooth Q T G)
    (test : ∀ p x, (IsSmooth D T (fun w => G (w,x)) →
        IsTransverseAt D T R (fun w => G (w,x)) p) ∨
      IsTransverseAt S T R (fun y => G (p,y)) x) :
    IsTransverse Q T R G := by
  rintro ⟨p,x⟩
  rcases test p x with h|h
  · have hj : IsSmooth D Q (fun w => (w,x)) :=
      (differential_pair D S D C Q hQ id (fun _ => x)
        (manifoldContDiff_id _ _ D.smoothStructure.property.1) (smooth_constant D S x)).1
    exact viaMap hi hj hg p (h (manifoldContDiff_comp _ _ _ _
      Q.smoothStructure.property.1.1 _ _ hj hg))
  · exact viaMap hi (smooth_slice D S C Q hQ p) hg x h


private theorem selectSlice (hT : IsBoundaryless T) (hR : IsBoundaryless R)
    (hi : IsSmoothEmbedding R T Subtype.val)
    (F : EuclideanSpace ℝ (Fin d) × M → N)
    (V : Set (EuclideanSpace ℝ (Fin d))) (ho : IsOpen V) (hz : 0 ∈ V)
    (hf : ∀ p ∈ V, ∀ x, Joint S T F (p,x))
    (test : ∀ p ∈ V, ∀ x,
      (∃ t ∈ T.smoothStructure.val, F (p,x) ∈ t.source ∧
        Function.Surjective (fderiv ℝ (fun y => (t (F (y,x))).val) p)) ∨
      (IsTransverseAt S T R (fun y => F (p,y)) x ∧
       IsBoundaryTransverseAt S T R (fun y => F (p,y)) x)) :
    ∃ p ∈ V, IsTransverse S T R (fun x => F (p,x)) ∧
      IsBoundaryTransverse S T R (fun x => F (p,x)) := by
  obtain ⟨L,_⟩ := DCoordinates.euclidean d
  let U := (fun y : ULift.{u} (Euclidean d) => L y.down) ⁻¹' V
  have hu : IsOpen U := ho.preimage (L.continuous.comp Homeomorph.ulift.continuous)
  have hzero : L 0 ∈ V := by simpa using hz
  obtain ⟨D,e,he,hs,hval⟩ := domainChart U hu ⟨⟨ULift.up 0,hzero⟩⟩
  have hm (p : U) : L (e p).val ∈ V := by rw [hval]; exact p.property
  obtain ⟨B,hB⟩ := BoundaryRegularLevels.natural_boundary_exists S
  obtain ⟨C,Q,_,hQ⟩ := exists_ordinaryProduct_smoothManifold D S (Or.inl rfl)
  have hb := exists_ordinaryProduct_smoothManifold D B (Or.inl rfl)
  rw [show productKind d .euclidean (m-1) .euclidean = .euclidean by simp [productKind]] at hb
  obtain ⟨CB,QB,_,hQB⟩ := hb
  let G := fun z : U × M => F (L (e z.1).val,z.2)
  have hg : IsSmooth Q T G := smoothProduct he hs L C Q hQ F (fun p => hf _ (hm p))
  have ht : IsTransverse Q T R G := by
    apply productTest hi D S C Q hQ G hg
    intro p x
    rcases test _ (hm p) x with h|h
    · exact Or.inl fun hh => parameterTest hi he hs L (fun y => F (y,x)) hh p h
    · exact Or.inr h.1
  have hj := smooth_boundary_product_inclusion D S B hB C Q hQ CB QB hQB
  have hgb : IsSmooth QB T (fun z => G (z.1,z.2.val)) :=
    manifoldContDiff_comp _ _ _ _ Q.smoothStructure.property.1.1 _ _ hj hg
  have htb : IsTransverse QB T R (fun z => G (z.1,z.2.val)) := by
    apply productTest hi D B CB QB hQB _ hgb
    intro p x
    rcases test _ (hm p) x.val with h|h
    · exact Or.inl fun hh => parameterTest hi he hs L (fun y => F (y,x.val)) hh p h
    · exact Or.inr (h.2 x.property B hB)
  have hid : IsSmooth D D id := manifoldContDiff_id _ _ D.smoothStructure.property.1
  obtain ⟨bad,hn,_,good⟩ := Parametric.slices D D S T R B C Q CB QB G
    (intrinsicBoundary_euclidean D) hid hid hB hQ hQB hT hR hi hg ht htb
  have null := Parametric.coordinates D e he hs bad hn
  by_contra hnone
  apply (ho.preimage L.continuous).measure_pos (μ := volume) ⟨0,hzero⟩ |>.ne'
  apply measure_mono_null _ null
  intro y hy
  let p : U := ⟨ULift.up y,hy⟩
  refine ⟨p,?_,hval p⟩
  by_contra hp
  exact hnone ⟨_,hm p,(good p hp).2⟩

private theorem radialSmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E × M → N) (p : E)
    (hf : ∀ (t : unitInterval) x, Joint S T F (t.val • p,x)) :
    IsSmoothPathFamily S T (fun z => F (z.1.val • p,z.2)) := by
  let i := fun z : unitInterval × M => (z.1.val • p,z.2)
  have hc : Continuous i := by unfold i; fun_prop
  constructor
  · exact continuous_iff_continuousAt.mpr fun z => (hf z.1 z.2).1.comp (f := i) hc.continuousAt
  intro z j hj t ht hx hy
  exact pull (h := i) (y := z) ((hf z.1 z.2).2 j hj t ht hx hy) hc.continuousAt
    (fun w => (w.1.val,(j w.2).val)) (fun y => (y.1 • p,y.2)) (by fun_prop) (fun _ => rfl)


private theorem extensionCD {j : ModelChart m a M} {t : ModelChart n b N}
    {f : M → N} {x : M} {G : Euclidean m → Euclidean n}
    (hx : x ∈ j.source) (h : ChartExtension j t f x G) :
    CD j t f x = fderiv ℝ G (j x).val := by
  obtain ⟨U,ho,hu,hG,heq⟩ := h
  exact FiniteRegularity.coordinateDerivative_eq j _ x hx _
    ⟨G,((hG.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt,heq⟩

/-- Relative transversality on a compact manifold, with a common fixed open
set for the endpoint and the entire small smooth homotopy. -/
theorem relativeTransversality : relativeTransversalityType.{u} := by
  intro m n k a b c M N _ _ S T s R hM hT hs hR hi f hf C hC ht hb W hW
  obtain ⟨h₁,h₂⟩ := closedFailures S T R f hf hs hR hi
  let U := {x | ¬ IsTransverseAt S T R f x}ᶜ ∩ {x | ¬ IsBoundaryTransverseAt S T R f x}ᶜ
  have ho : IsOpen U := h₁.isOpen_compl.inter h₂.isOpen_compl
  have hsub : C ⊆ U := fun x hx => ⟨fun h => h (ht x hx),fun h => h (hb x hx)⟩
  obtain ⟨d,_,r,hr,ρ,_,bounds,zeros,F,h0,joint,onto,flat,⟨V,hV,hCV,fixed⟩,
    g,hg,_,radial⟩ := compactParameters S T hM hT f hf C U hC ho hsub
  let D := EuclideanSpace ℝ (Fin d)
  obtain ⟨O,hO,openO,hz⟩ := mem_nhds_iff.mp (radial W hW)
  have path (p : D) (hp : p ∈ O) (t : unitInterval) :
      t.val • p ∈ Metric.ball (0:D) r ∧ g (t.val • p) ∈ W := hO hp t
  have endpt (p : D) (hp : p ∈ O) : p ∈ Metric.ball (0:D) r ∧ g p ∈ W := by
    simpa using path p hp 1
  have sel := selectSlice (S := S) hT hR hi F O openO hz
    (fun p hp x => joint (p,x) (endpt p hp).1)
  have good : ∃ p ∈ O, IsTransverse S T R (fun x => F (p,x)) ∧
      IsBoundaryTransverse S T R (fun x => F (p,x)) := by
    apply sel
    intro p hp x
    have hpr := (endpt p hp).1
    rcases (bounds x).1.eq_or_lt with h|h
    · right
      obtain ⟨eq,der⟩ := flat p hpr x h.symm
      have hu := zeros x h.symm
      have hfull : IsTransverseAt S T R f x := not_not.mp hu.1
      have hbd : IsBoundaryTransverseAt S T R f x := not_not.mp hu.2
      have hsm : IsSmooth S T (fun y => F (p,y)) := by
        rw [← funext (hg p hpr)]
        exact (g p).property
      have de : ∀ j ∈ S.smoothStructure.val, ∀ t ∈ T.smoothStructure.val,
          x ∈ j.source → f x ∈ t.source →
          CD j t (fun y => F (p,y)) x = CD j t f x := by
        intro j hj t hT' hx hy
        obtain ⟨G,H,hG,hH,hD,_⟩ := der j hj t hT' hx hy
        exact (extensionCD hx hG).trans (hD.trans (extensionCD hx hH).symm)
      constructor
      · have hid : IsSmooth S S id := manifoldContDiff_id _ _ S.smoothStructure.property.1
        exact transfer hi hf hsm hid x hfull eq de
      · intro hx B hB
        exact transfer hi hf hsm hB.1 ⟨x,hx⟩ (hbd hx B hB) eq de
    · exact Or.inl (onto p hpr x h)
  obtain ⟨p,hp,hm,hb'⟩ := good
  obtain ⟨hpr,hpw⟩ := endpt p hp
  have eg : (g p).val = fun x => F (p,x) := funext (hg p hpr)
  refine ⟨g p,hpw,by rw [eg]; exact hm,by rw [eg]; exact hb',V,hV,hCV,?_,
    fun z => F (z.1.val • p,z.2),⟨radialSmooth F p (fun t x => joint _ (path p hp t).1),
      ?_,?_⟩,?_,?_⟩
  · intro x hx
    exact (hg p hpr x).trans ((fixed x hx).2 p hpr).1
  · intro x
    simpa using h0 x
  · intro x
    simpa using (hg p hpr x).symm
  · intro t x hx
    exact (((fixed x hx).2 p hpr).2 t).2
  · intro t
    exact ⟨_,(path p hp t).2,hg _ (path p hp t).1⟩

end
end JointTopology.Differential
