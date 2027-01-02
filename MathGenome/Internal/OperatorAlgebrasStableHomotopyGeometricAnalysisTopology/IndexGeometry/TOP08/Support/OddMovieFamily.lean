import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.AtlasComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddMovieFamily
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.SmoothingHomotopies
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
namespace IndexGeometry.TOP08.OddMovieFamily
open IndexGeometry.TOP08.Geometry FramedSumSpec IntersectionSpec OddCoreUniquenessSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open Set Filter
open scoped Manifold ContDiff Topology unitInterval
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {P Q M : Space}

private def width (t : I) : I := t * unitInterval.symm t

private lemma width_zero (t : I) (h : width t = 0) : t = 0 ∨ t = 1 := by
  have e : t.val * (1 - t.val) = 0 := congrArg Subtype.val h
  exact (mul_eq_zero.mp e).imp (fun a => Subtype.ext a)
    (fun a => Subtype.ext (sub_eq_zero.mp a).symm)

private lemma compress {Y : Type} [TopologicalSpace Y] [CompactSpace P]
    (g : C(I × I × P,Y)) (fix : ∀ s t x, t = 0 ∨ t = 1 → g (s,t,x) = g (0,t,x)) :
    ∃ u : C(I × P,C(I,Y)), (∀ t x, u (0,x) t = g (0,t,x)) ∧
      ∀ t x, u (width t,x) t = g (1,t,x) := by
  let D := {z : I × I × P | z.1 ≤ width z.2.1}
  have cw : Continuous width := by unfold width; fun_prop
  let q : C(I × I × P,D) := ⟨fun z => ⟨(z.1 * width z.2.1,z.2),by
    change z.1.val * (width z.2.1).val ≤ (width z.2.1).val
    exact mul_le_of_le_one_left (width _).property.1 z.1.property.2⟩,by fun_prop⟩
  have sur : Function.Surjective q := by
    rintro ⟨⟨s,t,x⟩,hs⟩
    change s.val ≤ (width t).val at hs
    by_cases h : (width t).val = 0
    · have he : s = 0 := Subtype.ext (le_antisymm (hs.trans h.le) s.property.1)
      subst s
      exact ⟨(0,t,x),Subtype.ext (Prod.ext (zero_mul _) rfl)⟩
    have hp := lt_of_le_of_ne (width t).property.1 (Ne.symm h)
    refine ⟨(⟨s.val / (width t).val,div_nonneg s.property.1 hp.le,
      (div_le_one hp).mpr hs⟩,t,x),Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)⟩
    exact div_mul_cancel₀ _ h
  have hq := Topology.IsQuotientMap.of_surjective_continuous sur q.continuous
  have hg : Function.FactorsThrough g q := by
    rintro ⟨s,t,x⟩ ⟨r,u,y⟩ e
    have a : (s * width t,t,x) = (r * width u,u,y) := congrArg Subtype.val e
    obtain ⟨ha,b⟩ := Prod.mk.inj a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
    by_cases h : width t = 0
    · exact (fix s t x (width_zero t h)).trans (fix r t x (width_zero t h)).symm
    have : s = r := Subtype.ext (mul_right_cancel₀
      (show (width t).val ≠ 0 from fun he => h (Subtype.ext he))
      (show (s * width t).val = (r * width t).val from congrArg Subtype.val ha))
    rw [this]
  let v : C((I × P) × I,D) :=
    ⟨fun z => ⟨(min z.1.1 (width z.2),z.2,z.1.2),min_le_right z.1.1 (width z.2)⟩,by fun_prop⟩
  have eq (z) : hq.lift g hg (q z) = g z := DFunLike.congr_fun (hq.lift_comp g hg) z
  refine ⟨((hq.lift g hg).comp v).curry,?_,?_⟩
  · intro t x
    have e : v ((0,x),t) = q (0,t,x) := Subtype.ext (Prod.ext
      ((min_eq_left (show (0 : I) ≤ width t from (width t).property.1)).trans
        (zero_mul _).symm) rfl)
    exact (congrArg (hq.lift g hg) e).trans (eq _)
  · intro t x
    have e : v ((width t,x),t) = q (1,t,x) :=
      Subtype.ext (Prod.ext ((min_self _).trans (one_mul _).symm) rfl)
    exact (congrArg (hq.lift g hg) e).trans (eq _)

theorem diskChange {Y : Type} [TopologicalSpace Y] (S : Sphere P)
    (K : C(I × Disk P.dim,Y)) (g : C(I × I × P,Y))
    (seam : ∀ t x, K (t,S.rim x) = g (0,t,x))
    (fix : ∀ s t x, t = 0 ∨ t = 1 → g (s,t,x) = g (0,t,x)) :
    ∃ V : C(I × Disk P.dim,Y),
      (∀ t y, t = 0 ∨ t = 1 → V (t,y) = K (t,y)) ∧
      ∀ t x, V (t,S.rim x) = g (1,t,x) := by
  let : CompactSpace P := S.closed.1
  obtain ⟨u,hu,hu'⟩ := compress g fix
  let k : C(Disk P.dim,C(I,Y)) := (K.comp ⟨Prod.swap,continuous_swap⟩).curry
  obtain ⟨F,h0,h1⟩ := FramedCollar.extend_disk S k u (by
    intro x; ext t; exact (seam t x).trans (hu t x).symm)
  obtain ⟨r,hr⟩ := FramedCollar.retract_wall P.dim
  have cw : Continuous width := by unfold width; fun_prop
  refine ⟨⟨fun z => F (r (width z.1,z.2)) z.1,by fun_prop⟩,?_,?_⟩
  · intro t y ht
    have w : width t = 0 := by rcases ht with rfl|rfl <;> simp [width]
    let p : FramedCollar.Wall P.dim := ⟨(width t,y),Or.inl w⟩
    exact DFunLike.congr_fun ((congrArg F (hr p)).trans (h0 p w)) t
  · intro t x
    have h : S.rim x ∈ range S.rim := mem_range_self x
    rw [S.boundary] at h
    let p : FramedCollar.Wall P.dim := ⟨(width t,S.rim x),Or.inr h⟩
    exact (DFunLike.congr_fun ((congrArg F (hr p)).trans (h1 p x rfl)) t).trans (hu' t x)

private theorem recover {n : ℕ} (g : P → E n)
    (x : P) (cg : ContinuousAt g x) (F : E n → E n)
    (sm : ContDiffAt ℝ ∞ F (g x))
    (d : HasFDerivAt F (ContinuousLinearMap.id ℝ _) (g x))
    (comp : ContMDiffAt P.model 𝓘(ℝ,E n) ∞ (F ∘ g) x) :
    ContMDiffAt P.model 𝓘(ℝ,E n) ∞ g x := by
  have hd : HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ (E n)) : E n →L[ℝ] E n) (g x) := d
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := sm.toOpenPartialHomeomorph _ hd hn
  apply ((sm.to_localInverse hd hn).contMDiffAt.comp x comp).congr_of_eventuallyEq
  filter_upwards [cg (e.open_source.mem_nhds
    (sm.mem_toOpenPartialHomeomorph_source hd hn))] with z hz
  exact (e.left_inv hz).symm

theorem smoothRadial (T : Sphere Q) (j : P ≃ₜ Q)
    (hj : ContMDiff P.model 𝓘(ℝ,E (Q.dim+1)) ∞ (T.radial ∘ j)) :
    GEO12.Smooth P Q j := by
  intro x
  refine contMDiffAt_iff_target.mpr ⟨j.continuous.continuousAt,?_⟩
  let y := j x
  let c := extChartAt Q.model y
  let u := T.radial ∘ c.symm
  have hi : Q.model.IsInteriorPoint y :=
    (Q.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr (by
      change y ∉ Q.model.boundary Q
      simp [T.closed.2])
  have nh := range_mem_nhds_isInteriorPoint hi
  have hu : ContDiffAt ℝ ∞ u (c y) :=
    ((T.smooth _).comp _ ((contMDiffWithinAt_extChartAt_symm_range_self y).contMDiffAt nh)).contDiffAt
  have inj : Function.Injective (fderiv ℝ u (c y)) := by
    have h := ((T.smooth y).mdifferentiableAt (by simp)).mfderiv_abuse
    rw [fderivWithin_of_mem_nhds nh] at h
    simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
      Function.id_comp] at h
    exact h ▸ (show Function.Injective (mfderiv Q.model 𝓘(ℝ,E (Q.dim+1)) T.radial y) from T.regular y)
  obtain ⟨L,hL⟩ := (fderiv ℝ u (c y)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (show Function.Injective (fderiv ℝ u (c y)).toLinearMap from inj))
  let B := L.toContinuousLinearMap
  have d := B.hasFDerivAt.comp (c y) (hu.differentiableAt (by simp)).hasFDerivAt
  have eq : B.comp (fderiv ℝ u (c y)) = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun hL v
  rw [eq] at d
  apply recover (c ∘ j) x ((continuousAt_extChartAt y).comp j.continuous.continuousAt)
    (B ∘ u) (B.contDiff.contDiffAt.comp _ hu) d
  apply (B.contDiff.contMDiff.contMDiffAt.comp x (hj x)).congr_of_eventuallyEq
  filter_upwards [j.continuous.continuousAt (extChartAt_source_mem_nhds («I» := Q.model) y)] with z hz
  exact congrArg (B ∘ T.radial) (c.left_inv hz)

private lemma smoothTransport {n m : ℕ} (e : n = m) :
    ContDiff ℝ ∞ (radialTransport e) := by
  subst m
  exact contDiff_id

theorem radialBoth (S : Sphere P) (T : Sphere Q) (e : P.dim = Q.dim) (j : P ≃ₜ Q)
    (hj : ∀ x, T.radial (j x) = radialTransport e (S.radial x)) :
    GEO12.Smooth P Q j ∧ GEO12.Smooth Q P j.symm := by
  constructor
  · apply smoothRadial T
    rw [show T.radial ∘ j = radialTransport e ∘ S.radial from funext hj]
    exact (smoothTransport e).contMDiff.comp S.smooth
  · apply smoothRadial S
    have inv {i l : ℕ} (h : i = l) (v : E (i+1)) :
        radialTransport h.symm (radialTransport h v) = v := by cases h; rfl
    have he : S.radial ∘ j.symm = radialTransport e.symm ∘ T.radial := by
      funext y
      obtain ⟨x,rfl⟩ := j.surjective y
      simp only [Function.comp_apply,j.symm_apply_apply,hj,inv]
    rw [he]
    exact (smoothTransport e.symm).contMDiff.comp T.smooth

def ends (P : Space) : Set (I × P) := {z | z.1 = 0 ∨ z.1 = 1}

open SmoothManifolds
open GEO12.Support.AtlasComparison

private theorem interiorEq (M : Space) : M.model.interior M = manifoldInterior M.presentation := by
  ext x
  change extChartAt M.model x x ∈ interior (range M.model) ↔ _
  rw [modelRange, extValue, ← compl_intrinsicBoundary, mem_compl_iff,
    intrinsicBoundary_iff_chart M.presentation (GEO12.Atlas.chart M x)
      (M.compatible (chart_mem_atlas _ x)) x (mem_chart_source _ x),
    mem_modelFace_iff_not_mem_interior, not_not]

theorem inward [CompactSpace P] (F : C(I × P,M)) (hi : ∀ z ∈ ends P, F z ∈ M.model.interior M) :
    ∃ G : C(I × P,M), F.HomotopicRel G (ends P) ∧
      ∀ z, G z ∈ manifoldInterior M.presentation := by
  obtain ⟨e⟩ := InteriorHomotopies.interior_inclusion_homotopy_equivalence M.presentation
  have hc : IsClosed (ends P) := (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_fst continuous_const)
  have hd : Disjoint (ends P) (F ⁻¹' (manifoldInterior M.presentation)ᶜ) :=
    disjoint_left.mpr fun z hz hn => hn (interiorEq M ▸ hi z hz)
  obtain ⟨b,hb0,hb1,hr⟩ := exists_continuous_zero_one_of_isClosed hc
    (e.isOpen_interior.isClosed_compl.preimage F.continuous) hd
  let a : C(I × P,I) := ⟨fun z => ⟨b z,hr z⟩,by fun_prop⟩
  let H : C(I × I × P,M) := ⟨fun z => e.homotopy (z.1 * a z.2,F z.2),
    e.smooth_homotopy.1.comp (by fun_prop)⟩
  refine ⟨⟨fun z => H (1,z),by fun_prop⟩,⟨⟨⟨H,?_,fun _ => rfl⟩,?_⟩⟩,?_⟩
  · intro z
    change e.homotopy (0 * a z,F z) = _
    rw [zero_mul]; exact e.homotopy_zero _
  · intro s z hz
    have ha : a z = 0 := Subtype.ext (hb0 hz)
    change e.homotopy (s * a z,F z) = _
    rw [ha,mul_zero]; exact e.homotopy_zero _
  · intro z
    change e.homotopy (1 * a z,F z) ∈ _
    rw [one_mul]
    by_cases h : F z ∈ manifoldInterior M.presentation
    · exact e.preserves_interior _ ⟨F z,h⟩
    · have ha : a z = 1 := Subtype.ext (hb1 h)
      rw [ha,show e.homotopy (1,F z) = (e.inverse (F z)).val from e.homotopy_one _]
      exact (e.inverse _).property

open ModelData SmoothingHomotopies
abbrev Tm := E 1
abbrev productModel (P : Space) := (𝓘(ℝ,Tm)).prod P.model

private theorem productSmooth {k : ModelKind}
    (R : SmoothManifolds.SmoothManifold 1 .euclidean Tm)
    (hr : euclideanChart 1 ∈ R.smoothStructure.val)
    (C : ProductData.ProductCoordinates 1 .euclidean P.dim P.kind k)
    (B : SmoothManifolds.SmoothManifold (1 + P.dim) k (Tm × P))
    (hb : B.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (ProductData.productAtlas C R.smoothStructure.val P.presentation.smoothStructure.val))
    (G : Tm × P → M) (hG : IsSmoothMap B M.presentation G) :
    ContMDiff (productModel P) M.model ∞ G := by
  intro z
  let e := GEO12.Atlas.chart P z.2
  let c := ProductData.productChart C (euclideanChart 1) e
  have hc : c ∈ B.smoothStructure.val := by
    rw [hb]
    exact subset_maximalExtension (productAtlas_isContDiffAtlas C (⊤ : ℕ∞) _ _
      R.smoothStructure.property.1 P.presentation.smoothStructure.property.1)
      ⟨_,hr,e,P.compatible (chart_mem_atlas _ _),rfl⟩
  have hz : z ∈ c.source := by simp [c,e,GEO12.Atlas.chart]
  obtain ⟨U,ho,hu,L,hd,he⟩ := (hG z).2 c hc (GEO12.Atlas.chart M (G z))
    (M.compatible (chart_mem_atlas _ _)) hz (mem_chart_source _ _)
  have sm : ContMDiffAt (productModel P) 𝓘(ℝ,E (1+P.dim)) ∞
      (fun w => (c w).val) z := by
    have eq : (fun w => (c w).val) =
        C.linearEquiv ∘ (fun w : Tm × P => (w.1,extChartAt P.model z.2 w.2)) := by
      funext w
      simp only [Function.comp_apply,extValue]
      rfl
    rw [eq]
    apply C.linearEquiv.contDiff.contMDiff.contMDiffAt.comp
    exact contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt (x := z.2) («I» := P.model)).comp z contMDiffAt_snd)
  refine contMDiffAt_iff_target.mpr ⟨(hG z).1,?_⟩
  apply ((hd.contDiffAt (ho.mem_nhds hu)).contMDiffAt.comp z sm).congr_of_eventuallyEq
  filter_upwards [he] with w hw
  exact (extValue M (G z) (G w)).trans hw.symm

private theorem restrictSmooth (hi : IsOpen (manifoldInterior M.presentation))
    (N : SmoothManifolds.SmoothManifold M.dim .euclidean (manifoldInterior M.presentation))
    (he : ManifoldSmooth (openSubsetAtlas M.presentation.smoothStructure.val
      (manifoldInterior M.presentation) hi) N.smoothStructure.val id)
    (g : P → manifoldInterior M.presentation) (hg : GEO12.Smooth P M (Subtype.val ∘ g)) :
    IsSmoothMap P.presentation N g := by
  have h := (maps P M _).mp hg
  apply manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
    (openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _ M.presentation.smoothStructure.property.1
      _ hi).1 g id _ he
  intro x
  refine ⟨(show Continuous g from hg.continuous.subtype_mk (fun z => (g z).property)).continuousAt,?_⟩
  rintro c hc _ ⟨hne,d,hd,rfl⟩ hx hy
  exact (h x).2 c hc d hd hx (by simpa using hy)

def atTime (z : I × P) : Tm × P := (fun _ => z.1.val,z.2)

theorem smoothMovie [CompactSpace P] (F : C(I × P,M))
    (hi : ∀ z ∈ ends P, F z ∈ M.model.interior M)
    (hs : ∀ t : I, t = 0 ∨ t = 1 → GEO12.Smooth P M (fun x => F (t,x))) :
    ∃ G : C(Tm × P,M), ContMDiff (productModel P) M.model ∞ G ∧
      (∀ z, G z ∈ M.model.interior M) ∧
      F.HomotopicRel (G.comp ⟨atTime,by unfold atTime; fun_prop⟩) (ends P) := by
  obtain ⟨J,hJ,hint⟩ := inward F hi
  have op : IsOpen (manifoldInterior M.presentation) := by
    rw [← interiorEq]; exact M.model.isOpen_interior (n := ∞) (by simp)
  obtain ⟨N,hN,hval⟩ := interior_euclidean_structure M.presentation op
  obtain ⟨R,hr⟩ := standardEuclidean_exists 1
  obtain ⟨C,B,_,hb⟩ := exists_ordinaryProduct_smoothManifold R P.presentation (Or.inl rfl)
  have snd := timeProduct_snd_smooth P.presentation R hr C B hb
  let v : C(I × P,manifoldInterior M.presentation) :=
    ⟨fun z => ⟨J z,hint z⟩,by fun_prop⟩
  have sv (t : I) (ht : t = 0 ∨ t = 1) :
      IsSmoothMap B N (fun z => v (t,z.2)) := by
    have sm : GEO12.Smooth P M (Subtype.val ∘ fun x => v (t,x)) := by
      have eq : (Subtype.val ∘ fun x => v (t,x)) = fun x => F (t,x) :=
        funext fun x => (hJ.fst_eq_snd (x := (t,x)) ht).symm
      rw [eq]; exact hs t ht
    intro z
    exact manifoldContDiffAt_comp P.presentation.smoothStructure.property.1.1 (snd z)
      (restrictSmooth op N hN (fun x => v (t,x)) sm z.2)
  let r (z : Tm × P) := projIcc (0 : ℝ) 1 zero_le_one (z.1 0)
  have cr : Continuous r := continuous_projIcc.comp ((continuous_apply _).comp continuous_fst)
  let D : Set (Tm × P) := {z | r z = 0 ∨ r z = 1}
  have cl : IsClosed D := (isClosed_eq cr continuous_const).union (isClosed_eq cr continuous_const)
  let W (z : Tm × P) := v (r z,z.2)
  have cw : Continuous W := v.continuous.comp (cr.prodMk continuous_snd)
  have loc : LocallySmoothOnSubsetToManifold B.smoothStructure.val N.smoothStructure.val
      D (fun z => W z.val) := by
    intro z
    let A := {w | r w ≠ unitInterval.symm (r z.val)}
    have ha : IsOpen A := (isClosed_eq cr continuous_const).isOpen_compl
    refine ⟨A,ha,?_,_,fun w _ => sv (r z.val) z.property w,?_⟩
    · change r z.val ≠ unitInterval.symm (r z.val)
      rcases z.property with h|h <;> rw [h] <;> simp
    · intro w hw
      change r w.val ≠ unitInterval.symm (r z.val) at hw
      change v (r z.val,w.val.2) = v (r w.val,w.val.2)
      rcases z.property with h|h <;> rcases w.property with a|a <;> simp_all only
        [unitInterval.symm_zero,unitInterval.symm_one,ne_eq,not_true_eq_false]
  obtain ⟨G,hG,_,H,ch,h0,h1,fix,_⟩ :=
    RelativeManifoldApproximation.relative_manifold_approximation B N D W univ
      cl cw loc isOpen_univ (fun _ => mem_univ _)
  have sm := productSmooth (P := P) (M := M) R hr C B hb (Subtype.val ∘ G)
    (fun z => manifoldContDiffAt_comp N.smoothStructure.property.1.1 (hG z) (hval _))
  refine ⟨⟨_,sm.continuous⟩,sm,fun z => ?_,hJ.trans ?_⟩
  · rw [interiorEq]; exact (G z).property
  have ra (z : I × P) : r (atTime z) = z.1 := projIcc_of_mem _ z.1.property
  have wa (z : I × P) : (W (atTime z)).val = J z := by unfold W; rw [ra]; rfl
  let L : C(I × I × P,M) := ⟨fun z => (H (z.1,atTime z.2)).val,
    continuous_subtype_val.comp (ch.comp (by unfold atTime; fun_prop))⟩
  refine ⟨⟨⟨L,fun z => (congrArg Subtype.val (h0 _)).trans (wa z),
    fun z => congrArg Subtype.val (h1 _)⟩,?_⟩⟩
  intro t z hz
  have h : atTime z ∈ D := by change r _ = 0 ∨ r _ = 1; rw [ra]; exact hz
  exact (congrArg Subtype.val (fix t _ h)).trans (wa z)

def faces (P : Space) : JetSpec.Fixed (fun _ : Fin 1 => P) true :=
  fun _ => frontier (JetSpec.cube true) ×ˢ univ

private lemma timeMem (t : I) : (fun _ => t.val) ∈ JetSpec.cube true :=
  ⟨fun _ => t.property.1,fun _ => t.property.2⟩

private lemma faceMem (z : I × P) (hz : z ∈ ends P) : atTime z ∈ faces P 0 := by
  refine ⟨⟨subset_closure (timeMem z.1),?_⟩,trivial⟩
  intro h
  let c : ℝ → JetSpec.Time true := fun t _ => t
  have hc : Continuous c := by unfold c; fun_prop
  have hi : z.1.val ∈ interior (Icc (0:ℝ) 1) := by
    apply mem_interior_iff_mem_nhds.mpr
    have hn : c ⁻¹' JetSpec.cube true ∈ 𝓝 z.1.val :=
      hc.continuousAt (mem_interior_iff_mem_nhds.mp h)
    exact mem_of_superset hn fun t ht => ⟨ht.1 (0 : Fin 1),ht.2 (0 : Fin 1)⟩
  rw [interior_Icc] at hi
  rcases hz with h|h <;> rw [h] at hi <;> simp at hi

theorem perturb [CompactSpace P] (bd : P.model.boundary P = ∅) (G : C(Tm × P,M))
    (sm : ContMDiff (productModel P) M.model ∞ G)
    (hi : ∀ z, G z ∈ M.model.interior M) :
    ∃ f : JetSpec.MapsAt (fun _ : Fin 1 => P) M true, JetSpec.Admissible f ∧
      JetSpec.General (faces P) 2 f ∧ ∃ L : C(I × P,M),
        (G.comp ⟨atTime,by unfold atTime; fun_prop⟩).HomotopicRel L (ends P) ∧
        ∀ z, f 0 (atTime z) = L z := by
  let g : JetSpec.MapsAt (fun _ : Fin 1 => P) M true := fun _ => G
  have adm : JetSpec.Admissible g := by
    intro i
    refine ⟨sm.contMDiffOn, fun t _ => ⟨?_,fun x => hi (t,x)⟩⟩
    have sl (s : Tm) : ContMDiff P.model (productModel P) ∞ (fun x : P => (s,x)) :=
      contMDiff_const.prodMk contMDiff_id
    exact sm.comp (sl t)
  have rel : JetSpec.Relative (faces P) := by
    intro i
    refine ⟨isClosed_frontier.prod isClosed_univ,?_⟩
    intro t _ x hx
    exact ⟨hx.resolve_left (by simp [bd]),trivial⟩
  obtain ⟨H,h0,hs,ha,good⟩ := MultiJet.perturbation 1 (fun _ => P) M true g
    (faces P) adm rel 2 0 (fun i => Fin.elim0 i)
  obtain ⟨a,gen,_⟩ := good.exists
  let p (z : I × I × P) := (z.1.val * a,atTime z.2)
  have cp : Continuous p := by unfold p atTime; fun_prop
  have ch := (hs 0).continuousOn.comp_continuous cp
    (fun z => ⟨trivial,timeMem z.2.1,trivial⟩)
  let K : C(I × I × P,M) := ⟨_,ch⟩
  refine ⟨H a,(ha a).1,gen,⟨fun z => K (1,z),by fun_prop⟩,⟨⟨⟨K,?_,fun _ => rfl⟩,?_⟩⟩,?_⟩
  · intro z
    change H ((0 : I).val * a) 0 (atTime z) = G (atTime z)
    simp [h0,g]
  · intro t z hz
    exact ((ha (t.val * a)).2 0).1 (faceMem z hz)
  · intro z
    change H a 0 (atTime z) = H ((1 : I).val * a) 0 (atTime z)
    simp

theorem genericFamily : OddMovieFamilySpec.statement := by
  rintro k _ _ X _ A R _ b P Q _ _ S T h h' a a' ⟨e,j,hj,H,K,rim⟩
  obtain ⟨sj,si⟩ := radialBoth S T e j hj
  refine ⟨e,j,hj,sj,si,?_⟩
  let : CompactSpace P := S.closed.1
  have cov : IsCoveringMap (down (b := b)) :=
    P202.Topology.covering_to_library (((Covering.manifold R.M.model R.M).2.2.2 b).2.1.1)
  let F : C(I × P,R.M) := ⟨fun z => down (H z),cov.continuous.comp H.continuous⟩
  have hi : ∀ z ∈ ends P, F z ∈ R.M.model.interior R.M := by
    rintro ⟨t,x⟩ ht
    change down (H (t,x)) ∈ _
    change t = 0 ∨ t = 1 at ht
    rcases ht with rfl|rfl
    · rw [H.apply_zero]; exact a.inside (mem_range_self x)
    · rw [H.apply_one]; exact a'.inside (mem_range_self (j x))
  have hs : ∀ t : I, t = 0 ∨ t = 1 → GEO12.Smooth P R.M (fun x => F (t,x)) := by
    rintro t (rfl|rfl)
    · change GEO12.Smooth P R.M (fun x => down (H (0,x)))
      simp only [H.apply_zero]
      exact a.immersed.1
    · change GEO12.Smooth P R.M (fun x => down (H (1,x)))
      simp only [H.apply_one]
      change GEO12.Smooth P R.M (baseMap a'.lift ∘ j)
      exact ContMDiff.comp a'.immersed.1 sj
  obtain ⟨G,sm,inside,mv⟩ := smoothMovie F hi hs
  obtain ⟨f,adm,gen,L,pert,realize⟩ := perturb S.closed.2 G sm inside
  obtain ⟨D⟩ := mv.trans pert
  let B : C(I × I × P,R.M) := ⟨D,D.continuous⟩
  let U : C(I × P,Total b) := ⟨H,H.continuous⟩
  have start : ∀ z, B (0,z) = down (U z) := D.apply_zero
  let W := cov.liftHomotopy B U start
  have proj (s : I) (z : I × P) : down (W (s,z)) = D (s,z) :=
    congrFun (cov.liftHomotopy_lifts B U start) (s,z)
  have fixed (z : I × P) (hz : z ∈ ends P) : W (1,z) = H z := by
    have c : Continuous (fun t => W (t,z)) := by fun_prop
    have eq (s t : I) : down (W (s,z)) = down (W (t,z)) := by
      rw [proj,proj,D.eq_fst s hz,D.eq_fst t hz]
    exact (cov.const_of_comp c eq 1 0).trans (cov.liftHomotopy_zero B U start z)
  let H' : a.lift.Homotopy (a'.lift.comp ⟨j,j.continuous⟩) :=
    ⟨⟨fun z => W (1,z),by fun_prop⟩,
      fun x => (fixed (0,x) (Or.inl rfl)).trans (H.apply_zero x),
      fun x => (fixed (1,x) (Or.inr rfl)).trans (H.apply_one x)⟩
  obtain ⟨V,keep,wall⟩ := diskChange S ⟨K,K.continuous⟩ (R.f.comp B)
    (fun t x => (rim t x).trans (congrArg R.f (start (t,x)).symm))
    (fun s t x ht => congrArg R.f ((D.eq_fst s (x := (t,x)) ht).trans
      (D.apply_zero (t,x)).symm))
  let K' : a.fill.Homotopy (a'.fill.comp (diskTransport e)) :=
    ⟨V,fun y => (keep 0 y (Or.inl rfl)).trans (K.apply_zero y),
       fun y => (keep 1 y (Or.inr rfl)).trans (K.apply_one y)⟩
  exact ⟨H',K',f,fun t x => (wall t x).trans (congrArg R.f (proj 1 (t,x)).symm),
    adm,gen,fun t x => (realize (t,x)).trans
      ((D.apply_one (t,x)).symm.trans (proj 1 (t,x)).symm)⟩

end IndexGeometry.TOP08.OddMovieFamily
