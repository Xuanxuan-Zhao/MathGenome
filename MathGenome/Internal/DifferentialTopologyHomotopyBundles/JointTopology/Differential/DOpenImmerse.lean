import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DOpenImmerse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C4_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C4_2

namespace JointTopology.OpenImmerse
open SmoothManifolds JetAtlas JetTest DJetAtlas DJetTest Filter Topology Set Module
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v
variable {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold n b N}

section
variable {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Any regular equations for a germ have at least as many components as
a submersion vanishing on that germ. -/
theorem dim_bound {D : E → V} {g : E → W} {p : E}
    (hd : Local D p) (hs : Function.Surjective (fderiv ℝ D p))
    (hg : Local g p) (ht : Function.Surjective (fderiv ℝ g p))
    (he : ∀ᶠ y in 𝓝 p, D y = D p → g y = 0) :
    finrank ℝ W ≤ finrank ℝ V := by
  let := FiniteDimensional.complete ℝ E
  let A := fderiv ℝ D p
  have hr : A.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have h : HasStrictFDerivAt D A p := hd.atPoint.hasStrictFDerivAt (by simp)
  let φ := h.implicitFunction D A hr (D p)
  have hφ : HasFDerivAt φ A.ker.subtypeL 0 := (h.to_implicitFunction hr).hasFDerivAt
  have e0 : φ 0 = p := h.implicitFunction_apply_image hr
  have hh : Tendsto (fun t : A.ker => (D p,t)) (𝓝 0) (𝓝 (D p,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have eq : g ∘ φ =ᶠ[𝓝 0] fun _ => 0 := by
    rw [← e0] at he
    filter_upwards [hφ.continuousAt.eventually he,hh.eventually (h.map_implicitFunction_eq hr)]
      with t ht' et
    exact ht' (et.trans (congrArg D e0.symm))
  have dg := (hg.atPoint.differentiableAt (by simp)).hasFDerivAt
  have dg' : HasFDerivAt g (fderiv ℝ g p) (φ 0) := e0.symm ▸ dg
  have ez := (dg'.comp 0 hφ).unique ((hasFDerivAt_const (0 : W) (0 : A.ker) (𝕜 := ℝ)).congr_of_eventuallyEq eq)
  have sub : A.ker ≤ (fderiv ℝ g p).ker := by
    intro x hx
    exact DFunLike.congr_fun ez (⟨x,hx⟩ : A.ker)
  have le := Submodule.finrank_mono sub
  have ha := A.toLinearMap.finrank_range_add_finrank_ker
  have hb := (fderiv ℝ g p).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at ha
  rw [LinearMap.range_eq_top.mpr ht,finrank_top] at hb
  change finrank ℝ (LinearMap.ker A.toLinearMap) ≤ finrank ℝ (LinearMap.ker (fderiv ℝ g p).toLinearMap) at le
  omega
end

theorem isolate_zero {l k : ℕ} {H : Base m 1 → Euclidean l} {p : Base m 1}
    (hH : Local H p) (hs : Function.Surjective (fderiv ℝ H p))
    (hn : n = 2*m-1) (hk : k < m) (low : (m-k)*(n-k) ≤ l) :
    k = m-1 ∧ ∀ᶠ y in 𝓝 p, H y = H p → y = p := by
  have hiDim := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ H p).toLinearMap) hs
  have hl : l ≤ m := by simpa [Base,Module.finrank_pi_fintype,ModelData.Euclidean] using hiDim
  have aux := Nat.mul_le_mul_right (n-k) (show 1 ≤ m-k by omega)
  rw [one_mul] at aux
  have ke : k = m-1 := by omega
  have dim : finrank ℝ (Base m 1) = finrank ℝ (Euclidean l) := by
    have el : l = m := by omega
    simp [Base,Module.finrank_pi_fintype,ModelData.Euclidean,el]
  have hin := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ H p).toLinearMap) dim).mpr hs
  let A := (LinearEquiv.ofBijective (fderiv ℝ H p).toLinearMap
    ⟨hin,hs⟩).toContinuousLinearEquiv
  have dh : HasStrictFDerivAt H A.toContinuousLinearMap p :=
    hH.atPoint.hasStrictFDerivAt (by simp)
  refine ⟨ke,?_⟩
  filter_upwards [dh.eventually_left_inverse] with y hy he
  rw [← hy,he,dh.localInverse_apply_image]

def stratum (S : Manifold m a M) (T : Manifold n b N) (k : ℕ) : Set (Power S T 1 1) :=
  {z | z 0 ∈ RankJets.locus S T k}

section
variable [TopologicalSpace (Jet S T 1)]
  {e : Index S T → OpenPartialHomeomorph (Jet S T 1) (JetCoordinates m n 1)}
  {i : Fin 1 → Index S T} {z : Power S T 1 1} {k : ℕ}

theorem equations (hS : IsBoundaryless S) (he : Compatible e)
    (hz : z ∈ stratum S T k) (hi : z ∈ (productChart e i).source) :
    RankJets.CodimAt ((productChart e i).symm ⁻¹' stratum S T k)
      (productChart e i z) ((m-k)*(n-k)) := by
  let P : Space m n 1 1 →L[ℝ] JetCoordinates m n 1 := ContinuousLinearMap.proj (0 : Fin 1)
  let w := productChart e i z
  have hr (y : Space m n 1 1) (hy : y ∈ (productChart e i).target) :
      (productChart e i).symm y ∈ stratum S T k ↔ RankJets.rank (P y) = k := by
    have hy' : y 0 ∈ (e (i 0)).target := hy 0 (mem_univ _)
    exact RankJets.locus_iff hS k (i 0).1 (i 0).2 _ _
      (((he (i 0)).2.2 _ _).mpr ⟨(e (i 0)).map_target hy',(e (i 0)).right_inv hy'⟩)
  have hw := (productChart e i).map_source hi
  have hk := (hr w hw).mp (by unfold w; rw [(productChart e i).left_inv hi]; exact hz)
  have hc := RankJets.coordinate_codim (P w)
  rw [hk] at hc
  obtain ⟨V,aV,bV,cV,hv,g,hg,hs,heq⟩ :=
    RankJets.codim_pre P w (fun x => ⟨fun _ => x,rfl⟩) hc
  refine ⟨V,aV,bV,cV,hv,g,hg,hs,?_⟩
  filter_upwards [heq,(productChart e i).open_target.eventually_mem hw] with y ey hy
  exact (hr y hy).trans ey

theorem embedded (hS : IsBoundaryless S) (he : Compatible e) (k : ℕ) :
    Embedded e (stratum S T k) := by
  intro z hz
  refine ⟨fun _ _ _ => Subsingleton.elim _ _,?_⟩
  intro i hi
  obtain ⟨V,aV,bV,cV,_,g,hg,hs,heq⟩ := equations hS he hz hi
  let A := DJetTest.coord V
  obtain ⟨hl,ho⟩ := linear_post A.toContinuousLinearMap A.surjective hg hs
  refine ⟨_,_,?_,hl,ho⟩
  filter_upwards [heq] with y hy
  exact hy.trans (show g y = 0 ↔ A (g y) = 0 by simp)

theorem isolated {f : SmoothMaps S T} {x : M}
    (hS : IsBoundaryless S) (he : Compatible e)
    (hf : f ∈ Multijet.transverseMaps e (stratum S T k))
    (hx : jetExtension 1 f x ∈ RankJets.locus S T k) (hn : n = 2*m-1) (hk : k < m) :
    k = m-1 ∧ ∀ᶠ y in 𝓝 x, jetExtension 1 f y ∈ RankJets.locus S T k → y = x := by
  let X : Fin 1 → M := fun _ => x
  have hz : jets 1 f X ∈ stratum S T k := hx
  obtain ⟨i,hi,l,D,hd,G,eg,_,hs⟩ := hf X (fun _ _ _ => Subsingleton.elim _ _) hz
  have h : Fits i (f,X) := (fits_iff he).mpr hi
  let w := productChart e i (jets 1 f X)
  have h0 : D w = 0 := hd.1.self_of_nhds.mp (by rw [(productChart e i).left_inv hi]; exact hz)
  obtain ⟨V,aV,bV,cV,hv,g,hg,ht,heq⟩ := equations hS he hz hi
  have low : (m-k)*(n-k) ≤ l := by
    have hdloc : Local D w := hd.2.1
    have hgloc : Local g w := hg
    have hb := dim_bound hdloc hd.2.2 hgloc ht (by
      filter_upwards [heq,hd.1] with y hy ey dy
      exact hy.mp (ey.mpr (dy.trans h0)))
    simpa [hv,ModelData.Euclidean] using hb
  let H := D ∘ expr 1 i (f,X)
  have eq : H =ᶠ[𝓝 (base i X)] G := by
    rw [← base_nhds hS h]
    apply eventually_map.mpr
    filter_upwards [expr_near hS he h,eg] with y hy hg
    exact (congrArg D hy).trans hg.symm
  rw [← eq.fderiv_eq] at hs
  have hD : Local D (expr 1 i (f,X) (base i X)) := by
    rw [(expr_near hS he h).self_of_nhds]; exact hd.2.1
  have hH : Local H (base i X) := Local.compose hD (expr_local h 1)
  obtain ⟨ke,hinv⟩ := isolate_zero hH hs hn hk low
  have htend := (base_cont he hi).tendsto
  have hnear : ∀ᶠ Y in 𝓝 X, jets 1 f Y ∈ stratum S T k → Y 0 = X 0 := by
    let := smoothTopology S T
    have ct : ContinuousAt (fun Y => jets 1 f Y) X :=
      (jets_cont (f := f) (X := X) hS he).comp (f := fun Y => (f,Y))
        (continuousAt_const.prodMk continuousAt_id)
    filter_upwards [htend.eventually hinv,expr_near hS he h,
      ct.eventually ((productChart e i).open_source.eventually_mem hi),
      ((productChart e i).continuousAt hi |>.comp ct).eventually hd.1] with Y ey ee cy dy hy
    have ez : H (base i Y) = 0 := by
      unfold H
      rw [Function.comp_apply,ee]
      exact dy.mp (by rw [Function.comp_apply,(productChart e i).left_inv cy]; exact hy)
    have ez' : H (base i X) = 0 := by
      unfold H
      rw [Function.comp_apply,(expr_near hS he h).self_of_nhds]; exact h0
    have eb : base i Y = base i X := by
      exact ey (ez.trans ez'.symm)
    have hy' : Fits i (f,Y) := (fits_iff he).mpr cy
    exact chart_inj (c := (i 0).1) (hy' 0).1 (h 0).1 (congrFun eb 0)
  exact ⟨ke,(show ContinuousAt (fun y : M => fun _ : Fin 1 => y) x from
    (continuous_pi fun _ => continuous_id).continuousAt).eventually hnear⟩

theorem generic (hS : IsBoundaryless S) (hT : IsBoundaryless T) (he : Compatible e) (y : N) :
    ∃ f : SmoothMaps S T, ∀ k, f ∈ Multijet.transverseMaps e (stratum S T k) := by
  let := smoothTopology S T
  have h (k : ℕ) := (C4_1.general hS hT (q := 1) le_rfl e he _ (embedded hS he k)).1
  unfold IsResidual at h
  choose U hu eq using h
  let W (j : ℕ) := U (Nat.unpair j).1 (Nat.unpair j).2
  have hd := (DBaire.completeTests S T hS hT).2 W
    (fun j => (hu _ _).1) (fun j => (hu _ _).2)
  have : Nonempty (SmoothMaps S T) := by
    refine ⟨⟨fun _ => y,fun x => ⟨continuousAt_const,?_⟩⟩⟩
    intro c hc d hd hx hy
    exact ⟨univ,isOpen_univ,mem_univ _,fun _ => (d y).val,contDiffOn_const,EventuallyEq.rfl⟩
  obtain ⟨f,hf⟩ := hd.nonempty
  refine ⟨f,fun k => ?_⟩
  rw [eq,mem_iInter]
  intro j
  simpa only [W,Nat.unpair_pair] using mem_iInter.mp hf (Nat.pair k j)
end

open MapClassData

theorem immersion_iff {f : SmoothMaps S T} {x : M} {c : Chart S} {d : Chart T}
    (hx : Valid c d (f,x)) :
    IsImmersionAt S T f.val x ↔
      Function.Injective (fderiv ℝ (rep c d (f,x)) (c.val x).val) := by
  have h := (MapClasses.chart_invariants S T f.val
    (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top f.property) x c.val d.val
    c.property d.property hx.1 hx.2).2.1
  obtain ⟨hl,he⟩ := unpack (rep_ok hx)
  have eq := FiniteRegularity.coordinateDerivative_eq c.val (fun y => (d.val (f.val y)).val)
    x hx.1 _ ⟨_,(hl.atPoint.differentiableAt (by simp)).hasFDerivAt,he⟩
  unfold FiniteRegularityData.chartDerivative at h
  rw [eq] at h
  exact h

theorem closed_bad (f : SmoothMaps S T) :
    IsClosed {x | ¬ IsImmersionAt S T f.val x} := by
  let := smoothTopology S T
  suffices IsOpen {x | IsImmersionAt S T f.val x} from this.isClosed_compl
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨⟨c,d⟩,hc,hd⟩ := base_cover S T x (f.val x)
  have hv : Valid c d (f,x) := ⟨hc,hd⟩
  have hi := (immersion_iff hv).mp hx
  have ht : Tendsto (fun y => (f,y)) (𝓝 x) (𝓝 (f,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  change ∀ᶠ y in 𝓝 x, IsImmersionAt S T f.val y
  refine ht.eventually (p := fun z => IsImmersionAt S T z.1.val z.2) ?_
  filter_upwards [valid_near hv,(first_cont hv).eventually
    (ContinuousLinearMap.isOpen_injective.eventually_mem hi)] with z hz hz'
  exact (immersion_iff (f := z.1) (x := z.2) hz).mpr hz'

theorem bad_rank (hS : IsBoundaryless S) (f : SmoothMaps S T) (x : M)
    (hx : ¬ IsImmersionAt S T f.val x) :
    ∃ k < m, jetExtension 1 f x ∈ RankJets.locus S T k := by
  obtain ⟨⟨c,d⟩,hc,hd⟩ := base_cover S T x (f.val x)
  have hv : Valid c d (f,x) := ⟨hc,hd⟩
  obtain ⟨p,hp⟩ := coordinates (z := jetExtension 1 f x) hS c d ⟨hc,hd⟩
  refine ⟨RankJets.rank p,?_,c,d,p,hp,rfl⟩
  have eq := RankJets.part_eq (c := c) (d := d) hp hS ⟨f.val,f.property x⟩ rfl (rep_ok hv)
  unfold RankJets.rank
  rw [eq]
  let A := (fderiv ℝ (rep c d (f,x)) (c.val x).val).toLinearMap
  have hker : finrank ℝ (LinearMap.ker A) ≠ 0 := fun he =>
    hx ((immersion_iff hv).mpr (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp he)))
  have e := A.finrank_range_add_finrank_ker
  rw [show finrank ℝ (Euclidean m) = m by simp] at e
  change finrank ℝ (LinearMap.range A) < m
  omega

theorem discrete_bad (hS : IsBoundaryless S) (hT : IsBoundaryless T) (hn : n = 2*m-1)
    (y : N) : ∃ f : SmoothMaps S T, IsDiscrete {x | ¬ IsImmersionAt S T f.val x} := by
  obtain ⟨t,_,_,_,_,_,e,_,he,_⟩ := atlasLaw S T hS hT 1
  obtain ⟨f,hf⟩ := generic hS hT (e := e) he y
  refine ⟨f,isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_⟩
  intro x hx
  obtain ⟨k,hk,hx'⟩ := bad_rank hS f x hx
  obtain ⟨ke,h⟩ := isolated hS he (hf k) hx' hn hk
  obtain ⟨U,hu,ho,hxu⟩ := mem_nhds_iff.mp h
  refine ⟨U,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hxu,hx⟩)⟩
  rintro z ⟨hz,hz'⟩
  obtain ⟨j,hj,hm⟩ := bad_rank hS f z hz'
  have je := (isolated hS he (hf j) hm hn hj).1
  exact hu hz ((je.trans ke.symm) ▸ hm : jetExtension 1 f z ∈ RankJets.locus S T k)

theorem comp_immersion (f : SmoothMaps S T) {φ : M → M} (hφ : IsSmoothEmbedding S S φ)
    (hf : ∀ x, IsImmersionAt S T f.val (φ x)) : IsSmoothImmersion S T (f.val ∘ φ) := by
  have h := manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hφ.1 f.property
  refine ⟨h,fun x => ?_⟩
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨d,hd,hy⟩ := S.smoothStructure.property.1.1 (φ x)
  obtain ⟨g,hg,hz⟩ := T.smoothStructure.property.1.1 (f.val (φ x))
  apply (MapClasses.chart_invariants S T _ (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top h)
    x c g hc hg hx hz).2.1.mpr
  rw [FiniteRegularity.chartDerivative_comp ⊤ le_top c d g φ f.val x hx (hφ.1 x).1
    ((hφ.1 x).2 c hc d hd hx hy) ((f.property (φ x)).2 d hd g hg hy hz)]
  exact ((MapClasses.chart_invariants S T _ (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top f.property)
    (φ x) d g hd hg hy hz).2.1.mp (hf x)).comp
    ((MapClasses.chart_invariants S S _ (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top hφ.1)
      x c d hc hd hx hy).2.1.mp (hφ.2.2.1 x))

end
end JointTopology.OpenImmerse

namespace JointTopology.Contracts
open SmoothManifolds OpenImmerse Set
universe u

theorem openImmerse_conditional (erase : eraseDiscreteType.{u}) : openImmerseType.{u} := by
  intro m a M _ _ S hS hm hnc
  let T := RegularLevels.standardEuclideanManifold (2*m-1)
  have hT : IsBoundaryless T := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨c,_,_,hx⟩
    exact hx
  obtain ⟨f,hf⟩ := discrete_bad hS hT rfl 0
  obtain ⟨φ,hφ,_,ho,_⟩ := erase S hS hm hnc {x | ¬ MapClassData.IsImmersionAt S T f.val x} ∅ (by simp)
    (by rw [union_empty]; exact closed_bad f) (by rw [union_empty]; exact hf)
  refine ⟨T,RegularLevels.singleChartManifold_chart_mem
    (RegularLevels.standardEuclideanChart _) rfl,f.val ∘ φ,comp_immersion f hφ ?_⟩
  intro x
  by_contra hx
  obtain ⟨U,_,hu,hd⟩ := ho (φ x) hx
  exact disjoint_left.mp hd hu (mem_range_self x)

end JointTopology.Contracts

section
universe manual_level0
theorem _root_.«JointTopology».«Contracts».«openImmerse» : _root_.«JointTopology».«Contracts».«openImmerseType».{manual_level0} :=
  @_root_.«JointTopology».«Contracts».«openImmerse_conditional».{manual_level0} (@_root_.«JointTopology».«Contracts».«eraseDiscrete».{manual_level0})
end
