import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C7_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels

namespace JointTopology.StableIsotopy
open SmoothManifolds BundleData FiniteRegularityData RegularLevels
  Set Filter Topology
noncomputable section

variable {m a b : ℕ} {k : ModelKind} {M : Type*} [TopologicalSpace M]

private theorem descend {V X Y : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (p : V →ₗ[ℝ] X) (q : V →ₗ[ℝ] Y) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (D R : V →ₗ[ℝ] V)
    (hr : ∀ v, R (D v) = v) (hd : ∀ v, D (R v) = v)
    (h : LinearMap.ker p ≤ LinearMap.ker (q.comp D))
    (k : LinearMap.ker q ≤ LinearMap.ker (p.comp R)) :
    ∃ L : X ≃ₗ[ℝ] Y, (∀ v, L (p v) = q (D v)) ∧ ∀ w, L.symm (q w) = p (R w) := by
  let F := p.liftOfSurjective hp ⟨q.comp D,h⟩
  let G := q.liftOfSurjective hq ⟨p.comp R,k⟩
  have f (v) : F (p v) = q (D v) := LinearMap.equivOfSurjective_apply hp h
  have g (v) : G (q v) = p (R v) := LinearMap.equivOfSurjective_apply hq k
  refine ⟨LinearEquiv.ofLinearMap F G ?_ ?_, f, g⟩
  · apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := hq y
    change F (G (q v)) = q v
    rw [g,f,hd]
  · apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := hp x
    change G (F (p v)) = p v
    rw [f,g,hr]

private theorem standard_mem {T : Standard a}
    (h : T.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {fiberChart a}) :
    fiberChart a ∈ T.smoothStructure.val := by
  rw [h]
  exact singleChartManifold_chart_mem (fiberChart a) rfl

private theorem regular {T : Standard a} (h : fiberChart a ∈ T.smoothStructure.val)
    {f : Euclidean a → Euclidean a} (hf : IsSmooth T T f) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨U,ho,hx,F,hF,he⟩ := (hf x).2 _ h _ h (mem_univ _) (mem_univ _)
  exact (hF.contDiffAt (ho.mem_nhds hx)).congr_of_eventuallyEq
    (show F =ᶠ[𝓝 x] f from he).symm

variable {S : Manifold m k M} {A : Standard a} {B : Standard b}
    {i : M → Euclidean a} {j : M → Euclidean b}

private theorem injCoord (ha : fiberChart a ∈ A.smoothStructure.val)
    (hi : IsSmoothEmbedding S A i) (x : M) (c : ModelChart m k M)
    (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source) :
    Function.Injective (coordinateDerivative c i x) := by
  obtain ⟨F,G,L,hL,h⟩ := (hi.2.2.1 x).2
  let := F.group
  let := F.module
  let := G.group
  let := G.module
  intro v w he
  obtain ⟨v,rfl⟩ := (F.coordinates c hc hx).surjective v
  obtain ⟨w,rfl⟩ := (F.coordinates c hc hx).surjective w
  apply congrArg (F.coordinates c hc hx)
  apply h
  apply (G.coordinates _ ha (mem_univ _)).injective
  erw [hL c _ hc ha hx, hL c _ hc ha hx]
  exact he

private theorem smoothImage (ha : fiberChart a ∈ A.smoothStructure.val)
    (hi : IsSmoothEmbedding S A i)
    (c : M → ModelChart m k M) (hc : ∀ x, c x ∈ S.smoothStructure.val ∧ x ∈ (c x).source) :
    SmoothImage S c i := by
  intro x d hd hx
  obtain ⟨U,ho,hxU,F,hF,e⟩ := (hi.1 x).2 d hd _ ha hx (mem_univ _)
  have he : (fun y => F (d y).val) =ᶠ[𝓝 x] i := e
  have ct : ContinuousAt (fun y => (d y).val) x :=
    continuous_subtype_val.continuousAt.comp (d.continuousAt hx)
  refine ⟨U,fderiv ℝ F,ho,hxU,hF.fderiv_of_isOpen ho (by simp),?_⟩
  filter_upwards [d.open_source.mem_nhds hx,ct (ho.mem_nhds hxU),
    eventually_eventually_nhds.mpr he] with y hy hyU ey
  have eq := FiniteRegularity.coordinateDerivative_eq d i y hy _
    ⟨F,((hF.contDiffAt (ho.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt,ey⟩
  refine ⟨hyU,?_,?_⟩
  · rw [← eq]
    exact injCoord ha hi y d hd hy
  rw [← eq]
  obtain ⟨P,Q,L,hL,_⟩ := (hi.2.2.1 y).2
  let := P.group
  let := P.module
  let := Q.group
  let := Q.module
  have aux (r : ModelChart m k M) (hr : r ∈ S.smoothStructure.val) (hyr : y ∈ r.source) :
      LinearMap.range (coordinateDerivative r i y).toLinearMap =
        LinearMap.range ((Q.coordinates _ ha (mem_univ _)).toLinearMap.comp L) := by
    apply SetLike.ext
    intro w
    constructor
    · rintro ⟨v,rfl⟩
      obtain ⟨u,rfl⟩ := (P.coordinates r hr hyr).surjective v
      exact ⟨u,hL r _ hr ha hyr (mem_univ _) u⟩
    · rintro ⟨u,rfl⟩
      exact ⟨P.coordinates r hr hyr u,(hL r _ hr ha hyr (mem_univ _) u).symm⟩
  exact (aux d hd hy).trans (aux _ (hc y).1 (hc y).2).symm

private theorem hasCoord (ha : fiberChart a ∈ A.smoothStructure.val)
    (hi : IsSmooth S A i) (x : M) (c : ModelChart m k M)
    (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source) :
    HasCoordinateDerivative c i x (coordinateDerivative c i x) :=
  FiniteRegularity.chartDerivative_exists (⊤ : ℕ∞) le_top c _ i x ((hi x).2 c hc _ ha hx (mem_univ _))

variable (E : (Euclidean a × Euclidean b) ≃L[ℝ] Euclidean (a+b))

private def path (i : M → Euclidean a) (j : M → Euclidean b)
    (z : unitInterval × M) := E ((1-z.1.val) • i z.2,z.1.val • j z.2)

private theorem smoothPath {T : Standard (a+b)}
    (ha : fiberChart a ∈ A.smoothStructure.val)
    (hb : fiberChart b ∈ B.smoothStructure.val)
    (ht : fiberChart (a+b) ∈ T.smoothStructure.val)
    (hi : IsSmooth S A i) (hj : IsSmooth S B j) :
    IsSmoothPathFamily S T (path E i j) := by
  have ci : Continuous i := continuous_iff_continuousAt.mpr fun x => (hi x).1
  have cj : Continuous j := continuous_iff_continuousAt.mpr fun x => (hj x).1
  have cont : Continuous (path E i j) := by unfold path; fun_prop
  refine ⟨cont,?_⟩
  intro z c hc d hd hx hy
  obtain ⟨U,hu,hu₀,F,hf,ef⟩ := (hi z.2).2 c hc _ ha hx (mem_univ _)
  obtain ⟨V,hv,hv₀,G,hg,eg⟩ := (hj z.2).2 c hc _ hb hx (mem_univ _)
  obtain ⟨W,hw,hw₀,H,hh,eh⟩ := chartContDiffAt_of_compatible
    (T.smoothStructure.property.1.2 _ ht d hd) (mem_univ _) hy
  let D : Set (ℝ × Euclidean m) := Prod.snd ⁻¹' (U ∩ V)
  let L := fun p : ℝ × Euclidean m => E ((1-p.1) • F p.2,p.1 • G p.2)
  have hl : ContDiffOn ℝ (⊤ : ℕ∞) L D :=
    E.contDiff.comp_contDiffOn (((contDiffOn_const.sub contDiffOn_fst).smul
      (hf.comp contDiffOn_snd (fun _ h => h.1))).prodMk
      (contDiffOn_fst.smul (hg.comp contDiffOn_snd (fun _ h => h.2))))
  have eq : (fun y : unitInterval × M => L (y.1.val,(c y.2).val)) =ᶠ[𝓝 z] path E i j := by
    filter_upwards [ef.comp_tendsto (continuousAt_snd (p := z)),
      eg.comp_tendsto (continuousAt_snd (p := z))] with y h₁ h₂
    exact congrArg E (Prod.ext (congrArg ((1-y.1.val) • ·) h₁) (congrArg (y.1.val • ·) h₂))
  refine ⟨D ∩ L ⁻¹' W,hl.continuousOn.isOpen_inter_preimage
    ((hu.inter hv).preimage continuous_snd) hw,⟨⟨hu₀,hv₀⟩,?_⟩,H ∘ L,
    hh.comp (hl.mono inter_subset_left) (fun _ h => h.2),?_⟩
  · change L (z.1.val,(c z.2).val) ∈ W
    rw [show L (z.1.val,(c z.2).val) = path E i j z from eq.eq_of_nhds]
    exact hw₀
  · exact (eq.fun_comp H).trans (eh.comp_tendsto cont.continuousAt)

private theorem pairInj {X : Type*} {u : X → Euclidean a} {v : X → Euclidean b}
    (hu : Function.Injective u) (hv : Function.Injective v) (t : ℝ) :
    Function.Injective (fun x => E ((1-t) • u x,t • v x)) := by
  intro x y h
  have e := E.injective h
  by_cases ht : t = 0
  · apply hu
    simpa [ht] using congrArg Prod.fst e
  · exact hv (smul_right_injective _ ht (congrArg Prod.snd e))

private theorem embeddingPath [CompactSpace M] {T : Standard (a+b)}
    (ha : fiberChart a ∈ A.smoothStructure.val)
    (hb : fiberChart b ∈ B.smoothStructure.val)
    (ht : fiberChart (a+b) ∈ T.smoothStructure.val)
    (hi : IsSmoothEmbedding S A i) (hj : IsSmoothEmbedding S B j) :
    IsEmbeddingIsotopy S T (path E i j) := by
  have hs := smoothPath E ha hb ht hi.1 hj.1
  refine ⟨hs,fun t => ?_⟩
  let f := fun x => path E i j (t,x)
  have hf : IsSmooth S T f := (DCoordinates.time.2 S T _ hs).1 t
  have hinj : Function.Injective f := pairInj E hi.2.1 hj.2.1 t.val
  have co : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1
  refine ⟨hf,hinj,?_,(co.isClosedEmbedding hinj).isEmbedding.toHomeomorph,fun _ => rfl⟩
  intro x
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨F⟩ := (DCoordinates.differential S T f hf x).1
  obtain ⟨G⟩ := (DCoordinates.differential T T id
    (manifoldContDiff_id _ _ T.smoothStructure.property.1) (f x)).1
  let := F.group
  let := F.module
  let := G.group
  let := G.module
  obtain ⟨L,hL,_⟩ := (DCoordinates.differential S T f hf x).2 F G
  refine ⟨hL.1,F,G,L,hL.2,?_⟩
  obtain ⟨U,hu,eu⟩ := hasCoord ha hi.1 x c hc hx
  obtain ⟨V,hv,ev⟩ := hasCoord hb hj.1 x c hc hx
  have hd := E.hasFDerivAt.comp (c x).val
    ((hu.const_smul (1-t.val)).prodMk (hv.const_smul t.val))
  have eq := FiniteRegularity.coordinateDerivative_eq c f x hx _ ⟨_,hd,by
    filter_upwards [eu,ev] with y h₁ h₂
    exact congrArg E (Prod.ext (congrArg ((1-t.val) • ·) h₁) (congrArg (t.val • ·) h₂))⟩
  intro v w e
  have h := congrArg (G.coordinates _ ht (mem_univ _)) e
  erw [hL.2 c _ hc ht hx,hL.2 c _ hc ht hx] at h
  change coordinateDerivative c f x _ = coordinateDerivative c f x _ at h
  rw [eq] at h
  exact (F.coordinates c hc hx).injective (pairInj E (injCoord ha hi x c hc hx)
    (injCoord hb hj x c hc hx) t.val h)

private theorem inverseD {n : ℕ} {f g : Euclidean n → Euclidean n}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (h : Function.LeftInverse g f) (x v : Euclidean n) :
    fderiv ℝ g (f x) (fderiv ℝ f x v) = v := by
  have he := ((hg.differentiable (by simp) (f x)).hasFDerivAt.comp x
    (hf.differentiable (by simp) x).hasFDerivAt)
  rw [show g ∘ f = id from funext h] at he
  exact DFunLike.congr_fun (he.unique (hasFDerivAt_id x)) v

private theorem tangentEq
    (ha : fiberChart a ∈ A.smoothStructure.val)
    (hb : fiberChart b ∈ B.smoothStructure.val)
    (hi : IsSmooth S A i) (hj : IsSmooth S B j)
    {f : Euclidean (a+b) → Euclidean (a+b)} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (he : ∀ x, f (E (i x,0)) = E (0,j x))
    (x : M) (c : ModelChart m k M) (hc : c ∈ S.smoothStructure.val)
    (hx : x ∈ c.source) (v : Euclidean m) :
    fderiv ℝ f (E (i x,0)) (E (coordinateDerivative c i x v,0)) =
      E (0,coordinateDerivative c j x v) := by
  obtain ⟨U,hu,eu⟩ := hasCoord ha hi x c hc hx
  obtain ⟨V,hv,ev⟩ := hasCoord hb hj x c hc hx
  let P := E.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euclidean a) (Euclidean b))
  let Q := E.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Euclidean a) (Euclidean b))
  have df := (hf.differentiable (by simp) (P (U (c x).val))).hasFDerivAt.comp (c x).val
    (P.hasFDerivAt.comp (c x).val hu)
  have dg := Q.hasFDerivAt.comp (c x).val hv
  have eq := FiniteRegularity.extension_independence c (Q ∘ j) x hx _ _
    ⟨_,df,by
      filter_upwards [eu] with y hy
      exact (congrArg (fun z => f (P z)) hy).trans (he y)⟩
    ⟨_,dg,ev.fun_comp Q⟩
  have h₀ : U (c x).val = i x := eu.eq_of_nhds
  rw [h₀] at eq
  exact DFunLike.congr_fun eq v

private theorem induced {T : Standard (a+b)}
    (ha : fiberChart a ∈ A.smoothStructure.val)
    (hb : fiberChart b ∈ B.smoothStructure.val)
    (ht : fiberChart (a+b) ∈ T.smoothStructure.val)
    (hi : IsSmooth S A i) (hj : IsSmooth S B j)
    {f : Euclidean (a+b) → Euclidean (a+b)} (hf : IsDiffeomorphism T T f)
    (he : ∀ x, f (E (i x,0)) = E (0,j x))
    (c : M → ModelChart m k M) (hc : ∀ x, c x ∈ S.smoothStructure.val ∧ x ∈ (c x).source) :
    Induces c i j E f := by
  obtain ⟨hf,g,hg,hgf,hfg⟩ := hf
  have sf := regular ht hf
  have sg := regular ht hg
  refine ⟨g,hgf,hfg,sf,sg,sf.fderiv_right (by simp),sg.fderiv_right (by simp),?_⟩
  intro x
  let D := (E.symm.toContinuousLinearMap.comp
    ((fderiv ℝ f (E (i x,0))).comp E.toContinuousLinearMap)).toLinearMap
  let R := (E.symm.toContinuousLinearMap.comp
    ((fderiv ℝ g (E (0,j x))).comp E.toContinuousLinearMap)).toLinearMap
  have hr (v) : R (D v) = v := by
    change E.symm (fderiv ℝ g (E (0,j x)) (E (E.symm (fderiv ℝ f (E (i x,0)) (E v))))) = v
    rw [E.apply_symm_apply,← he x,inverseD sf sg hgf,E.symm_apply_apply]
  have hd (v) : D (R v) = v := by
    change E.symm (fderiv ℝ f (E (i x,0)) (E (E.symm (fderiv ℝ g (E (0,j x)) (E v))))) = v
    rw [E.apply_symm_apply,← show g (E (0,j x)) = E (i x,0) by rw [← he x,hgf (E (i x,0))],
      inverseD sg sf hfg,E.symm_apply_apply]
  have tan (v) : D (coordinateDerivative (c x) i x v,0) =
      (0,coordinateDerivative (c x) j x v) :=
    E.symm_apply_eq.mpr (tangentEq E ha hb hi hj sf he x _ (hc x).1 (hc x).2 v)
  let p := (imageAt c i x).mkQ.prodMap (LinearMap.id : Euclidean b →ₗ[ℝ] Euclidean b)
  let q := (LinearMap.id : Euclidean a →ₗ[ℝ] Euclidean a).prodMap (imageAt c j x).mkQ
  refine descend p q ?_ ?_ D R hr hd ?_ ?_
  · rintro ⟨u,v⟩
    obtain ⟨w,rfl⟩ := (imageAt c i x).mkQ_surjective u
    exact ⟨(w,v),rfl⟩
  · rintro ⟨u,v⟩
    obtain ⟨w,rfl⟩ := (imageAt c j x).mkQ_surjective v
    exact ⟨(u,w),rfl⟩
  · rintro ⟨u,v⟩ h
    change ((imageAt c i x).mkQ u,v) = (0,0) at h
    obtain ⟨hu,rfl⟩ := Prod.mk.inj h
    obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero (imageAt c i x)).mp hu
    change coordinateDerivative (c x) i x w = u at hw
    change q (D (u,0)) = 0
    rw [← hw,tan]
    exact Prod.ext rfl ((Submodule.Quotient.mk_eq_zero _).mpr ⟨w,rfl⟩)
  · rintro ⟨u,v⟩ h
    change (u,(imageAt c j x).mkQ v) = (0,0) at h
    obtain ⟨rfl,hv⟩ := Prod.mk.inj h
    obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero (imageAt c j x)).mp hv
    change coordinateDerivative (c x) j x w = v at hw
    change p (R (0,v)) = 0
    rw [← hw,← tan,hr]
    exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨w,rfl⟩) rfl

theorem stable : stableType := by
  intro m a b k M _ S A B i j ha hb hM hi hj
  let := hM.1
  obtain ⟨E⟩ : Nonempty ((Euclidean a × Euclidean b) ≃L[ℝ] Euclidean (a+b)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      simp [Module.finrank_prod, SmoothManifolds.Euclidean, ModelData.Euclidean])
  let T := standardEuclideanManifold (a+b)
  have ht : fiberChart (a+b) ∈ T.smoothStructure.val := singleChartManifold_chart_mem _ rfl
  have hT : IsBoundaryless T := eq_empty_of_forall_notMem (by
    rintro x ⟨d,_,_,h⟩
    exact h)
  have h := embeddingPath E (standard_mem ha) (standard_mem hb) ht hi hj
  obtain ⟨Φ,hΦ,eq,K,hK,_,hs⟩ := Differential.isotopyExtension S T _ hM hT h
    univ isOpen_univ (subset_univ _)
  have he (x) : Φ (1,E (i x,0)) = E (0,j x) := by
    simpa [path] using eq 1 x
  exact ⟨E,T,Φ,rfl,hΦ,he,⟨K,hK,hs⟩,fun c hc => ⟨smoothImage (standard_mem ha) hi c hc,
    smoothImage (standard_mem hb) hj c hc,induced E (standard_mem ha) (standard_mem hb)
    ht hi.1 hj.1 (hΦ.2.1 1) he c hc⟩⟩

end
end JointTopology.StableIsotopy
