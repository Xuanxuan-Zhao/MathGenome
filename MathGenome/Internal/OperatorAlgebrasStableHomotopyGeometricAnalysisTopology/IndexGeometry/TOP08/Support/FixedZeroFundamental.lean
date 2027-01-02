import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SpecialLinearCartan
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedZeroFundamental
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open scoped Classical
namespace IndexGeometry.TOP08.FixedZeroFundamental
open NormalMapSpec PDSpec LocalSpec.Singular
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {M : Manifold} {n d : ℕ}

theorem fundamental_empty [IsEmpty M] (o : GEO12.Orientation M)
    (hn : M.dim = n) (u : M → V d) :
    ∃ z : H (X := space M) (bd M) n, Fundamental M o u hn z :=
  ⟨0, fun x => isEmptyElim x⟩

lemma sign_int (o : GEO12.Orientation M) (x : M) (b : Frame M x) :
    ∃ k : ℤ, (k : ℝ) = o.sign x b := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (o.unit x b) with h|h
  · exact ⟨1, by simp [h]⟩
  · exact ⟨-1, by simp [h]⟩

lemma finite_zero (hc : CompactSpace M) (hn : M.dim = 0) : Finite M := by
  let : Subsingleton (SmoothManifolds.ModelData.Euclidean M.dim) := by
    rw [hn]
    infer_instance
  let : DiscreteTopology M := discreteTopology_iff_isOpen_singleton.mpr fun x => by
    let c := chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) x
    have hx : x ∈ c.source := mem_chart_source _ _
    have he : c.source = {x} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨hx, fun y hy => c.injOn hy hx (Subsingleton.elim _ _)⟩
    exact he ▸ c.open_source
  exact finite_of_compact_of_discrete

def vertex (x : M) : Simplex (space M) 0 :=
  (simplexEquiv (space M) 0).symm (ContinuousMap.const _ x)

@[simp] lemma vertex_apply (x : M) (t) :
    simplexEquiv (space M) 0 (vertex x) t = x := by simp [vertex]

lemma kill_single {Y : TopCat.{0}} {A : Set Y} (s : Simplex Y n) (k : ℤ)
    (h : ∀ t, simplexEquiv Y n s t ∈ A) :
    π Y A n (Finsupp.single s k) = 0 := by
  obtain ⟨e,he⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨Y,A⟩ n
  apply e.injective
  rw [map_zero]
  refine (he _).trans ?_
  ext a
  change (Finsupp.single s k) a.val = 0
  exact Finsupp.single_eq_of_ne (fun ha => a.property (ha.symm ▸ h))

lemma cls_eq_of_projection {Y : TopCat.{0}} {A : Set Y} (a b : cycles A n)
    (h : π Y A n a.val = π Y A n b.val) : cls a = cls b := by
  apply (Submodule.Quotient.eq (nullCycles A n)).mpr
  change π Y A n (a.val - b.val) ∈ LinearMap.range (diff Y A n)
  rw [map_sub,h,sub_self]
  exact Submodule.zero_mem _

theorem fundamental_zero (hc : CompactSpace M) (o : GEO12.Orientation M)
    (hn : M.dim = 0) (u : M → V d) :
    ∃ z : H (X := space M) (bd M) 0, Fundamental M o u hn z := by
  let := finite_zero hc hn
  let := Fintype.ofFinite M
  let b : ∀ x, Frame M x := fun _ => Pi.basisFun ℝ _
  choose k hk using fun x => sign_int o x (b x)
  let f : M → Chains ℤ (space M) 0 := fun x => Finsupp.single (vertex x) (k x)
  let c : cycles (X := space M) (bd M) 0 := ⟨∑ x, f x, Submodule.mem_top⟩
  refine ⟨cls c, fun x _ => ⟨b x, 0, 1, vertex x, c, k x, one_pos, hk x, ?_,
    ⟨.single 0, vertex_apply x _⟩, fun _ i => Fin.elim0 i, rfl, ?_⟩⟩
  · intro i
    exact Fin.elim0 (Fin.cast hn i)
  · refine ⟨⟨c.val, Submodule.mem_top⟩, ⟨f x, Submodule.mem_top⟩, rfl, rfl,
      cls_eq_of_projection _ _ ?_⟩
    change π (space M) _ 0 (∑ y, f y) = π (space M) _ 0 (f x)
    rw [map_sum]
    apply Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
    intro y _ hy
    apply kill_single
    intro t
    rw [vertex_apply]
    exact hy

open CategoryTheory P202Specs.UniversalCoefficientsCohomology
open P202.Homology.CoefficientExtension
variable {Y : TopCat.{0}} {A B : Set Y}

lemma cycle_iff (c : Chains ℤ Y n) :
    c ∈ cycles A n ↔ π Y A n c ∈ Algebraic.cycles (nonnegative ℤ ℤ ⟨Y,A⟩) n := by
  cases n with
  | zero =>
    simp [cycles, Algebraic.cycles]
  | succ n =>
    unfold Algebraic.cycles
    rw [LinearMap.mem_ker, show (ComplexShape.down ℕ).next (n+1) = n by simp]
    have h := congrArg (fun g => g c)
      ((projection (chainFunctor ℤ ℤ) ⟨Y,A⟩).comm (n+1) n)
    exact Iff.of_eq (congrArg (· = 0) h.symm)

def projected (c : cycles A n) : Algebraic.cycles (nonnegative ℤ ℤ ⟨Y,A⟩) n :=
  ⟨π Y A n c.val, (cycle_iff c.val).mp c.property⟩

def ordinaryClass (c : cycles A n) : relativeHomology ℤ ℤ ⟨Y,A⟩ (n : ℤ) :=
  (ordinaryRelativeHomologyIso ℤ ℤ ⟨Y,A⟩ n).toLinearEquiv.symm
    (cycleClass ℤ _ n (projected c))

attribute [local instance 2000] Submodule.module
theorem ordinaryClass_eq (a b : cycles A n) :
    ordinaryClass a = ordinaryClass b ↔ cls a = cls b := by
  unfold ordinaryClass cycleClass
  rw [EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq]
  refine (Submodule.Quotient.eq (Algebraic.cycleBoundaries _ n)).trans
    (Iff.trans ?_ (Submodule.Quotient.eq (nullCycles A n)).symm)
  unfold Algebraic.cycleBoundaries Algebraic.boundaries
  rw [show (ComplexShape.down ℕ).prev n = n+1 by simp]
  change π Y A n a.val - π Y A n b.val ∈ LinearMap.range (diff Y A n) ↔
    π Y A n (a.val - b.val) ∈ LinearMap.range (diff Y A n)
  rw [map_sub]

theorem ordinaryClass_surjective :
    Function.Surjective (@ordinaryClass n Y A) := by
  intro x
  let e := (ordinaryRelativeHomologyIso ℤ ℤ ⟨Y,A⟩ n).toLinearEquiv
  let q := quotientHomologyEquiv ℤ (nonnegative ℤ ℤ ⟨Y,A⟩) n
  obtain ⟨z,hz⟩ := Submodule.mkQ_surjective (Algebraic.cycleBoundaries _ n) (q (e x))
  obtain ⟨c,hc⟩ := (ModuleCat.epi_iff_surjective
    ((projection (chainFunctor ℤ ℤ) ⟨Y,A⟩).f n)).mp inferInstance z.val
  change π Y A n c = z.val at hc
  have hm := (cycle_iff (A := A) c).mpr (hc.symm ▸ z.property)
  refine ⟨⟨c,hm⟩, ?_⟩
  apply e.symm_apply_eq.mpr
  apply q.symm_apply_eq.mpr
  exact (congrArg (Algebraic.homologyClass _ n)
    (show projected (A := A) ⟨c,hm⟩ = z from Subtype.ext hc)).trans hz

open P202Specs.CompactOrientation P202Specs.LocalOrientation
open P202.CompactOrientation P202.LocalOrientation
open scoped Topology

theorem glue_values {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    (D : P202Specs.LocalOrientation.Manifold n T) (v : LocalChoice ℤ n T)
    (hv : ∀ x : T, ∃ K : Set T, K ∈ 𝓝 x ∧ IsCompact K ∧
      ∃ g, HasLocalValues ℤ v K g) :
    ∃ g, HasLocalValues ℤ v Set.univ g := by
  choose K hn hc hg using hv
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hn x)⟩)
  have he : (Set.univ : Set T) = ⋃ i ∈ s, K i := by
    apply Set.Subset.antisymm _ (Set.subset_univ _)
    intro x hx
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact Set.mem_iUnion₂.mpr ⟨i,hi,interior_subset h⟩
  rw [he]
  apply finite_compact_union (fun L => ∃ g, HasLocalValues ℤ v L g)
    _ _ s K (fun i _ => hc i)
  · intro i _ L _ hL
    obtain ⟨g,hg'⟩ := hg i
    exact ⟨_, hasLocalValues_restrict ℤ hL hg'⟩
  · exact ⟨0, fun _ hx => False.elim hx⟩
  · rintro U V hU hV ⟨a,ha⟩ ⟨b,hb⟩ _
    have h := hasLocalValues_unique ℤ (localDetection ℤ n T D (U ∩ V) (hU.inter hV))
      (hasLocalValues_restrict ℤ Set.inter_subset_left ha)
      (hasLocalValues_restrict ℤ Set.inter_subset_right hb)
    obtain ⟨c,hu,hv'⟩ := (supportGluing ℤ U V hU hV).2 n a b h
    refine ⟨c, fun x hx => ?_⟩
    rcases hx with hx|hx
    · rw [← restrictPoint_supportLinear ℤ Set.subset_union_left hx n c, hu]
      exact ha x hx
    · rw [← restrictPoint_supportLinear ℤ Set.subset_union_right hx n c, hv']
      exact hb x hx

lemma map_projected {Z : TopCat.{0}} {C : Set Z} (f : (⟨Y,A⟩ : Pair) ⟶ (⟨Z,C⟩ : Pair))
    (c : cycles A n) :
    ∃ a : cycles C n, a.val = ((chainMap ℤ ℤ f.map).f n).hom c.val ∧
      ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map f) (ordinaryClass c) = ordinaryClass a := by
  let F := relativeMap (chainFunctor ℤ ℤ) f
  let z := Algebraic.cyclesMap F n (projected c)
  have he : z.val = π Z C n (((chainMap ℤ ℤ f.map).f n).hom c.val) := by
    have h := projection_map (chainFunctor ℤ ℤ) f
    exact congrArg (fun g => g.f n c.val) h
  have hc := (cycle_iff (A := C) (((chainMap ℤ ℤ f.map).f n).hom c.val)).mpr (he ▸ z.property)
  let a : cycles C n := ⟨_,hc⟩
  refine ⟨a, rfl, ?_⟩
  let e := (ordinaryRelativeHomologyIso ℤ ℤ ⟨Y,A⟩ n).toLinearEquiv
  let e' := (ordinaryRelativeHomologyIso ℤ ℤ ⟨Z,C⟩ n).toLinearEquiv
  apply e'.injective
  have h := congrArg (fun g => g (ordinaryClass c))
    (ordinaryRelativeHomologyIso_natural ℤ ℤ f n)
  refine h.trans ?_
  change HomologicalComplex.homologyMap F n (e (e.symm (cycleClass ℤ _ n (projected c)))) =
    e' (e'.symm (cycleClass ℤ _ n (projected a)))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    P202.UniversalCoefficientsCohomology.cycleClass_map]
  exact congrArg (cycleClass ℤ _ n) (show z = projected a from Subtype.ext he)

lemma restrict_projected (f : (⟨Y,A⟩ : Pair) ⟶ (⟨Y,B⟩ : Pair))
    (hf : f.map = 𝟙 Y) (c : cycles A n) :
    ∃ a : cycles B n, a.val = c.val ∧
      ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map f) (ordinaryClass c) = ordinaryClass a := by
  obtain ⟨a,ha,h⟩ := map_projected f c
  rw [hf, P202.SingularChains.chainMap_id] at ha
  exact ⟨a,ha,h⟩

lemma global_cycle {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    (D : P202Specs.LocalOrientation.Manifold n T) (v : LocalChoice ℤ n T)
    (hv : ∀ x : T, ∃ K : Set T, K ∈ 𝓝 x ∧ IsCompact K ∧
      ∃ g, HasLocalValues ℤ v K g) (S : Set T) (hs : S = ∅) :
    ∃ c : cycles (X := TopCat.of T) S n, ∀ x : T,
      ∃ a : cycles (X := TopCat.of T) ({x}ᶜ) n, a.val = c.val ∧ ordinaryClass a = v x := by
  have he : S = (Set.univ : Set T)ᶜ := by simp [hs]
  clear hs
  subst S
  obtain ⟨g,hg⟩ := glue_values D v hv
  obtain ⟨c,hc⟩ := ordinaryClass_surjective (Y := TopCat.of T) (A := Set.univᶜ) (n := n) g
  refine ⟨c, fun x => ?_⟩
  have hx := Set.mem_univ x
  obtain ⟨a,ha,heq⟩ := restrict_projected (Y := TopCat.of T) (B := {x}ᶜ) (pointMap hx) rfl c
  rw [hc] at heq
  exact ⟨a,ha,heq.symm.trans (hg x hx)⟩

open Convexity.StdSimplex P202.SingularChains
abbrev Δ (m : ℕ) := Convexity.StdSimplex ℝ (Fin (m+1))

def centered (t : Δ n) : V n := fun i => t.weights i.succ - 1 / ((n : ℝ) + 1)

lemma centered_continuous : Continuous (@centered n) :=
  continuous_pi fun i => (continuous_weights_apply ℝ i.succ).sub continuous_const

lemma centered_barycenter : centered (barycenter : Δ n) = 0 := by
  ext i
  simp [centered, weights_barycenter_apply, one_div]

lemma centered_injective : Function.Injective (@centered n) := by
  intro a b h
  have hs (i : Fin n) : a.weights i.succ = b.weights i.succ :=
    by simpa only [centered, sub_left_inj] using congrFun h i
  ext i
  refine Fin.cases ?_ hs i
  have ha := a.total_of_fintype
  have hb := b.total_of_fintype
  rw [Fin.sum_univ_succ] at ha hb
  simp_rw [hs] at ha
  exact add_right_cancel (ha.trans hb.symm)

lemma face_ne_center (i : Fin (n+2)) (t : Δ n) :
    centered (faceInclusion i t) ≠ 0 := by
  intro h
  have he := centered_injective (h.trans centered_barycenter.symm)
  have hw := congrArg (fun z : Δ (n+1) => z.weights i) he
  rw [faceInclusion_weights, Finsupp.mapDomain_of_notMem_range, weights_barycenter_apply] at hw
  · exact (inv_ne_zero (by positivity)) hw.symm
  · rintro ⟨j,hj⟩
    exact Fin.succAbove_ne i j hj

theorem simplex_cycle (s : Simplex Y (n+1)) (k : ℤ)
    (h : ∀ i t, simplexEquiv Y (n+1) s (faceInclusion i t) ∈ A) :
    Finsupp.single s k ∈ cycles A (n+1) := by
  change π Y A n (boundary ℤ ℤ Y n (Finsupp.single s k)) = 0
  rw [boundary_single, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_zsmul, kill_single _ _ (fun t => by rw [simplexEquiv_face]; exact h i t)]
  exact zsmul_zero _

open NormalSpec
lemma small_scale {W : Set (V n)} (hw : W ∈ 𝓝 (0 : V n)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : Δ n, r • centered t ∈ W := by
  obtain ⟨U,hU,hu,h0⟩ := mem_nhds_iff.mp hw
  have hp : Continuous (fun p : ℝ × Δ n => p.1 • centered p.2) :=
    continuous_fst.smul (centered_continuous.comp continuous_snd)
  obtain ⟨I,J,hi,_,hi0,hj,hij⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_univ (X := Δ n))
    (hu.preimage hp) (by rintro ⟨a,b⟩ ⟨ha,_⟩; change a = 0 at ha; simpa [ha] using h0)
  obtain ⟨r,hr,hr'⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (mem_nhdsWithin_of_mem_nhds (hi.mem_nhds (hi0 rfl))) self_mem_nhdsWithin :
    I ∩ Set.Ioi 0 ∈ 𝓝[>] (0 : ℝ))
  exact ⟨r,hr',fun t => hU (hij (Set.mk_mem_prod hr (hj (Set.mem_univ t))))⟩

lemma local_simplex (x : M) (u : M → V d) (P : V d →ₗ[ℝ] V n)
    (g : V n → M) (hg : g 0 = x) (W : Set (V n)) (hw : W ∈ 𝓝 (0 : V n))
    (hcont : ContinuousOn g W) (hinv : ∀ z ∈ W, P (u (g z) - u x) = z) :
    ∃ (r : ℝ) (s : Simplex (space M) n), 0 < r ∧
      x ∈ Set.range (simplexEquiv (space M) n s) ∧
      ∀ t, P (u (simplexEquiv (space M) n s t) - u x) = r • centered t := by
  obtain ⟨r,hr,h⟩ := small_scale hw
  let f : C(Δ n,space M) := ⟨fun t => g (r • centered t),
    hcont.comp_continuous ((continuous_const (y := r)).smul centered_continuous) h⟩
  refine ⟨r,(simplexEquiv (space M) n).symm f,hr,?_⟩
  rw [Equiv.apply_symm_apply]
  refine ⟨⟨barycenter,?_⟩, fun t => hinv _ (h t)⟩
  change g (r • centered barycenter) = x
  rw [centered_barycenter, smul_zero, hg]

lemma simplex_support [CompactSpace M] (x : M) (u : M → V d) (P : V d →ₗ[ℝ] V (n+1))
    (r : ℝ) (hr : 0 < r) (s : Simplex (space M) (n+1))
    (hs : ∀ t, P (u (simplexEquiv (space M) (n+1) s t) - u x) = r • centered t) :
    ∃ K : Set M, K ∈ 𝓝 x ∧ IsCompact K ∧ ∀ k : ℤ,
      Finsupp.single s k ∈ cycles (X := space M) Kᶜ (n+1) := by
  let F := fun i : Fin (n+2) => (simplexEquiv (space M) (n+1) s).comp (faceInclusion i)
  let K : Set M := ⋃ i, Set.range (F i)
  have hc : IsCompact K := isCompact_iUnion fun i => isCompact_range (F i).continuous
  have hx : x ∈ Kᶜ := by
    intro h
    obtain ⟨i,t,ht⟩ := Set.mem_iUnion.mp h
    have hz := hs (faceInclusion i t)
    change simplexEquiv (space M) (n+1) s (faceInclusion i t) = x at ht
    rw [ht,sub_self,map_zero] at hz
    exact (smul_ne_zero hr.ne' (face_ne_center i t)) hz.symm
  obtain ⟨L,hlc,hl,hsub⟩ := exists_compact_subset hc.isClosed.isOpen_compl hx
  exact ⟨L,mem_interior_iff_mem_nhds.mp hl,hlc,fun k => simplex_cycle s k fun i t h =>
    hsub h (Set.mem_iUnion.mpr ⟨i,t,rfl⟩)⟩

structure SignedSimplex (o : GEO12.Orientation M) (u : M → V d) (hn : M.dim = n)
    (x : M) where
  b : Frame M x
  P : V d →ₗ[ℝ] V n
  r : ℝ
  s : Simplex (space M) n
  k : ℤ
  pos : 0 < r
  sign : (k : ℝ) = o.sign x b
  dual : ∀ i, P (derivative M u x (b i)) = Pi.single (Fin.cast hn i) 1
  hit : x ∈ Set.range (simplexEquiv (space M) n s)
  formula : ∀ t, P (u (simplexEquiv (space M) n s t) - u x) = r • centered t

theorem fundamental_of_coherent (hc : Closed M) (o : GEO12.Orientation M)
    (hn : M.dim = n) (u : M → V d)
    (D : P202Specs.LocalOrientation.Manifold n M)
    (S : ∀ x, SignedSimplex o u hn x)
    (hv : ∀ x : M, ∃ K : Set M, K ∈ 𝓝 x ∧ IsCompact K ∧
      ∃ g : SupportedGroup ℤ M K n, ∀ y : M, ∀ hy : y ∈ K,
        ∃ e : cycles (X := space M) ({y}ᶜ) n, e.val = Finsupp.single (S y).s (S y).k ∧
          restrictPoint ℤ hy n g = ordinaryClass e) :
    ∃ z : H (X := space M) (bd M) n, Fundamental M o u hn z := by
  let := hc.1
  choose K hK hcompact g hg using hv
  have Hx (x : M) := hg x x (mem_of_mem_nhds (hK x))
  choose e he _ using Hx
  let v : LocalChoice ℤ n M := fun x => ordinaryClass (e x)
  have hval (x : M) : HasLocalValues ℤ v (K x) (g x) := by
    intro y hy
    obtain ⟨a,ha,ha'⟩ := hg x y hy
    rw [ha', show a = e y from Subtype.ext (ha.trans (he y).symm)]
  obtain ⟨c,hc'⟩ := global_cycle D v (fun x => ⟨K x,hK x,hcompact x,g x,hval x⟩) (bd M) hc.2
  refine ⟨cls c,fun x _ => ?_⟩
  obtain ⟨a,ha,ha'⟩ := hc' x
  exact ⟨(S x).b,(S x).P,(S x).r,(S x).s,c,(S x).k,(S x).pos,(S x).sign,(S x).dual,
    (S x).hit,fun t i => congrFun ((S x).formula t) i,rfl,a,e x,ha,he x,
    (ordinaryClass_eq a (e x)).mp ha'⟩
open scoped Manifold ContDiff

lemma interior_of_closed (hc : Closed M) (x : M) : M.model.IsInteriorPoint x := by
  apply (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  change x ∉ M.model.boundary M
  rw [hc.2]
  exact Set.notMem_empty _

lemma projected_inverse (hc : Closed M) (u : M → V d) (hu : Embedded M u) (x : M)
    (P : V d →ₗ[ℝ] V M.dim)
    (hP : ∀ v : Tangent M x, P (derivative M u x v) = v) :
    ∃ (g : V M.dim → M) (W : Set (V M.dim)), g 0 = x ∧ W ∈ 𝓝 (0 : V M.dim) ∧
      ContinuousOn g W ∧ (∀ z ∈ W, P (u (g z) - u x) = z) ∧
      (∀ᶠ y in 𝓝 x, g (P (u y - u x)) = y) ∧
      HasFDerivAt (u ∘ g) (derivative M u x).toContinuousLinearMap (0 : V M.dim) := by
  let c := extChartAt M.model x
  let a := c x
  let f : V M.dim → V d := u ∘ c.symm
  have hx := interior_of_closed hc x
  have hR := range_mem_nhds_isInteriorPoint hx
  have hf : ContDiffAt ℝ ∞ f a := by
    have h := (contMDiffAt_iff.mp (hu.1 x)).2
    rw [extChartAt_model_space_eq_id] at h
    exact h.contDiffAt hR
  have hd : ∀ v : V M.dim, derivative M u x v = fderiv ℝ f a v := by
    intro v
    unfold derivative mfderiv
    rw [ite_eq_left ((hu.1 x).mdifferentiableAt (by simp)), fderivWithin_of_mem_nhds hR]
    unfold writtenInExtChartAt
    rw [extChartAt_model_space_eq_id]
    rfl
  let L := P.toContinuousLinearMap
  let F : V M.dim → V M.dim := fun y => L (f y - u x)
  have hF : HasStrictFDerivAt F
      (ContinuousLinearEquiv.refl ℝ (V M.dim) : V M.dim →L[ℝ] V M.dim) a := by
    have h := L.hasStrictFDerivAt.comp a ((hf.hasStrictFDerivAt (by simp)).sub_const (u x))
    have he : L.comp (fderiv ℝ f a) =
        (ContinuousLinearEquiv.refl ℝ (V M.dim) : V M.dim →L[ℝ] V M.dim) := by
      ext v i
      exact congrFun (show P (fderiv ℝ f a v) = v by rw [← hd]; exact hP v) i
    rw [he] at h
    exact h
  let e := hF.toOpenPartialHomeomorph F
  have ha : a ∈ e.source := hF.mem_toOpenPartialHomeomorph_source
  have h0 : e a = 0 := by
    change L (u (c.symm (c x)) - u x) = 0
    rw [c.left_inv (mem_extChartAt_source x),sub_self,map_zero]
  have ht : (0 : V M.dim) ∈ e.target := h0 ▸ e.map_source ha
  have hi : e.symm 0 = a := by rw [← h0,e.left_inv ha]
  have hn : c.target ∈ 𝓝 (e.symm 0) := by
    rw [hi]
    exact mem_interior_iff_mem_nhds.mp (ModelWithCorners.isInteriorPoint_iff.mp hx)
  refine ⟨c.symm ∘ e.symm, e.target ∩ e.symm ⁻¹' c.target, ?_,
    Filter.inter_mem (e.open_target.mem_nhds ht) (e.symm.continuousAt ht hn), ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply,hi]
    exact extChartAt_to_inv x
  · exact (continuousOn_extChartAt_symm x).comp
      (e.symm.continuousOn.mono Set.inter_subset_left) (fun _ h => h.2)
  · exact fun z hz => e.right_inv hz.1
  · have hca : ContinuousAt c x := (continuousOn_extChartAt x).continuousAt
      (extChartAt_source_mem_nhds x)
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x,
      hca (e.open_source.mem_nhds ha)] with y hy hy'
    have he : P (u y - u x) = e (c y) := by
      change _ = L (u (c.symm (c y)) - u x)
      rw [c.left_inv hy]
      rfl
    rw [Function.comp_apply,he,e.left_inv hy',c.left_inv hy]
  · have hi' : HasFDerivAt e.symm (ContinuousLinearMap.id ℝ (V M.dim)) 0 := by
      rw [← h0]
      exact hF.to_localInverse.hasFDerivAt
    have hfa := (hf.differentiableAt (by simp)).hasFDerivAt
    have hfa' : HasFDerivAt f (fderiv ℝ f a) (e.symm 0) := hi.symm ▸ hfa
    have he : (derivative M u x).toContinuousLinearMap = fderiv ℝ f a := by
      ext v i
      exact congrFun (hd v) i
    rw [he]
    exact hfa'.comp 0 hi' 

theorem signed_simplex_exists (hc : Closed M) (o : GEO12.Orientation M)
    (hn : M.dim = n) (u : M → V d) (hu : Embedded M u) (x : M) :
    Nonempty (SignedSimplex o u hn x) := by
  subst n
  obtain ⟨P,hP⟩ := (derivative M u x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hu.2.2 x))
  have hp (v : Tangent M x) : P (derivative M u x v) = v := LinearMap.congr_fun hP v
  obtain ⟨g,W,hg,hw,hcont,hinv,hleft,hder⟩ := projected_inverse hc u hu x P hp
  obtain ⟨r,s,hr,hx,hs⟩ := local_simplex x u P g hg W hw hcont hinv
  let b : Frame M x := Pi.basisFun ℝ _
  obtain ⟨k,hk⟩ := sign_int o x b
  refine ⟨⟨b,P,r,s,k,hr,hk,?_,hx,hs⟩⟩
  intro i
  exact (hp (b i)).trans (Pi.basisFun_apply ℝ (Fin M.dim) i)

def interiorChart (M : GEO12.Manifold) (x : M) : OpenPartialHomeomorph M (V M.dim) :=
  let c := extChartAt M.model x
  { toPartialEquiv := (c.symm.restr (interior c.target)).symm
    open_source := (continuousOn_extChartAt x).isOpen_inter_preimage
      (isOpen_extChartAt_source x) isOpen_interior
    open_target := by
      change IsOpen (c.target ∩ interior c.target)
      rw [Set.inter_eq_self_of_subset_right interior_subset]
      exact isOpen_interior
    continuousOn_toFun := (continuousOn_extChartAt x).mono Set.inter_subset_left
    continuousOn_invFun := (continuousOn_extChartAt_symm x).mono Set.inter_subset_left }

def euclideanAtlas (hc : Closed M) : P202Specs.LocalOrientation.Manifold M.dim M where
  hausdorff := inferInstance
  secondCountable := inferInstance
  atlas := Set.univ
  covers x := ⟨(interiorChart M x).transHomeomorph (Homeomorph.Set.univ (V M.dim)).symm,
    Set.mem_univ _, mem_extChartAt_source x,
    ModelWithCorners.isInteriorPoint_iff.mp (interior_of_closed hc x)⟩

/-- Comparison required on an overlap. A single simplex centered at x can
also be viewed modulo chains avoiding any sufficiently nearby y. -/
def AgreeNear {o : GEO12.Orientation M} {u : M → V d} {hn : M.dim = n}
    (S : ∀ x, SignedSimplex o u hn x) (x : M) : Prop :=
  ∀ᶠ y in 𝓝 x, ∃ a e : cycles (X := space M) ({y}ᶜ) n,
    a.val = Finsupp.single (S x).s (S x).k ∧
    e.val = Finsupp.single (S y).s (S y).k ∧ cls a = cls e

theorem fundamental_of_agree (hc : Closed M) (o : GEO12.Orientation M)
    (hn : M.dim = n+1) (u : M → V d) (S : ∀ x, SignedSimplex o u hn x)
    (h : ∀ x, AgreeNear S x) :
    ∃ z : H (X := space M) (bd M) (n+1), Fundamental M o u hn z := by
  let := hc.1
  have D : P202Specs.LocalOrientation.Manifold (n+1) M := hn ▸ euclideanAtlas hc
  apply fundamental_of_coherent hc o hn u D S
  intro x
  obtain ⟨K,hK,_,hk⟩ := simplex_support x u (S x).P (S x).r (S x).pos (S x).s (S x).formula
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (Filter.inter_mem hK (h x))
  obtain ⟨L,hL,hl,hs⟩ := exists_compact_subset ho hx
  let c : cycles (X := space M) Kᶜ (n+1) := ⟨_,hk (S x).k⟩
  have hLK : L ⊆ K := fun _ hy => (hU (hs hy)).1
  refine ⟨L,mem_interior_iff_mem_nhds.mp hl,hL,supportLinear ℤ hLK (n+1) (ordinaryClass c),?_⟩
  intro y hy
  rw [restrictPoint_supportLinear]
  obtain ⟨a,e,ha,he,heq⟩ := (hU (hs hy)).2
  obtain ⟨b,hb,hbe⟩ := restrict_projected (Y := space M) (B := {y}ᶜ) (pointMap (hLK hy)) rfl c
  have hba : b = a := Subtype.ext (hb.trans ha.symm)
  exact ⟨e,he,hbe.trans (hba ▸ (ordinaryClass_eq a e).mpr heq)⟩

open P202Specs.SpheresDisks
def identityCycle (n : ℕ) (k : ℤ) :
    cycles (X := simplex (n+1)) (simplexPair (n+1)).subspace (n+1) :=
  ⟨Finsupp.single (affineSimplex (n+1)) k, simplex_cycle _ _ (by
    intro i t
    rw [affineSimplex, Equiv.apply_symm_apply]
    exact (boundaryFace i t).property)⟩

def simplexMap (s : Simplex Y n)
    (hs : ∀ t : Δ n, (∃ i, t.weights i = 0) → simplexEquiv Y n s t ∈ A) :
    simplexPair n ⟶ (⟨Y,A⟩ : Pair) :=
  ⟨TopCat.ofHom (simplexEquiv Y n s),fun _ h => hs _ h⟩

lemma image_identity (s : Simplex Y (n+1)) (k : ℤ)
    (hs : ∀ t : Δ (n+1), (∃ i, t.weights i = 0) → simplexEquiv Y (n+1) s t ∈ A) :
    ∃ c : cycles A (n+1), c.val = Finsupp.single s k ∧
      ((relativeHomologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).map (simplexMap s hs))
        (ordinaryClass (identityCycle n k)) = ordinaryClass c := by
  obtain ⟨c,hc,h⟩ := map_projected (Y := simplex (n+1)) (A := (simplexPair (n+1)).subspace)
    (Z := Y) (C := A) (simplexMap s hs) (identityCycle n k)
  refine ⟨c,hc.trans ?_,h⟩
  unfold identityCycle
  dsimp only
  rw [chainMap_single]
  congr 1

theorem compare_by_homotopy (s t : Simplex Y (n+1)) (k : ℤ)
    (H : ContinuousMap.Homotopy (simplexEquiv Y _ s) (simplexEquiv Y _ t))
    (h : ∀ q : unitInterval, ∀ z : Δ (n+1), (∃ i, z.weights i = 0) → H (q,z) ∈ A) :
    ∃ a e : cycles A (n+1), a.val = Finsupp.single s k ∧
      e.val = Finsupp.single t k ∧ cls a = cls e := by
  have hs : ∀ z : Δ (n+1), (∃ i, z.weights i = 0) → simplexEquiv Y _ s z ∈ A := by
    intro z hz
    rw [← H.map_zero_left z]
    exact h 0 z hz
  have ht : ∀ z : Δ (n+1), (∃ i, z.weights i = 0) → simplexEquiv Y _ t z ∈ A := by
    intro z hz
    rw [← H.map_one_left z]
    exact h 1 z hz
  obtain ⟨a,ha,ha'⟩ := image_identity s k (A := A) hs
  obtain ⟨e,he,he'⟩ := image_identity t k (A := A) ht
  have H' : P202Specs.PrismHomotopy.PairHomotopy (simplexMap s hs) (simplexMap t ht) :=
    ⟨H,fun q z => h q z.val z.property⟩
  refine ⟨a,e,ha,he,(ordinaryClass_eq _ _).mp ?_⟩
  rw [← ha',← he',(P202.PrismHomotopy.relativeHomology ℤ ℤ H' _).1]

lemma centered_ne_zero {z : Δ n} (hz : ∃ i, z.weights i = 0) : centered z ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := hz
  rw [centered_injective (h.trans centered_barycenter.symm),weights_barycenter_apply] at hi
  exact inv_ne_zero (by positivity) hi

theorem compare_in_chart (x : M) (k : ℤ) (s t : Simplex (space M) (n+1))
    (P : M → V (n+1)) (g : V (n+1) → M)
    (W : Set (V (n+1))) (hw : Convex ℝ W) (hg : ContinuousOn g W)
    (hi : ∀ v ∈ W, P (g v) = v)
    (a : V (n+1)) (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r')
    (hs : ∀ z, a + r • centered z ∈ W ∧
      simplexEquiv (space M) _ s z = g (a + r • centered z))
    (ht : ∀ z, P x + r' • centered z ∈ W ∧
      simplexEquiv (space M) _ t z = g (P x + r' • centered z))
    (havoid : ∀ z : Δ (n+1), (∃ i, z.weights i = 0) →
      ∀ l : ℝ, 0 ≤ l → l ≤ 1 → l • (P x - a) ≠ r • centered z) :
    ∃ b e : cycles (X := space M) ({x}ᶜ) (n+1),
      b.val = Finsupp.single s k ∧ e.val = Finsupp.single t k ∧ cls b = cls e := by
  let F : unitInterval × Δ (n+1) → V (n+1) := fun p =>
    (1 - p.1.val) • (a + r • centered p.2) + p.1.val • (P x + r' • centered p.2)
  have hF : Continuous F := by
    have hc := @centered_continuous (n+1)
    unfold F
    fun_prop
  have hm (p : unitInterval × Δ (n+1)) : F p ∈ W :=
    hw (hs p.2).1 (ht p.2).1 (sub_nonneg.mpr p.1.property.2) p.1.property.1
      (sub_add_cancel _ _)
  let H : ContinuousMap.Homotopy (simplexEquiv (space M) _ s) (simplexEquiv (space M) _ t) :=
    { toFun := fun p => g (F p)
      continuous_toFun := hg.comp_continuous hF hm
      map_zero_left := fun z => by simp [F,(hs z).2]
      map_one_left := fun z => by simp [F,(ht z).2] }
  apply compare_by_homotopy s t k H
  intro q z hz he
  change g (F (q,z)) = x at he
  have h := hi _ (hm (q,z))
  rw [he] at h
  let u := (1 - q.val) * r + q.val * r'
  have hq := q.property.1
  have hq' := sub_nonneg.mpr q.property.2
  have hu : 0 < u := by
    unfold u
    rcases hq.eq_or_lt with e|e
    · rw [← e]; simpa using hr
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hq' hr.le) (mul_pos e hr')
  have heq : (1 - q.val) • (P x - a) = u • centered z := by
    change P x = (1-q.val) • (a + r • centered z) + q.val • (P x + r' • centered z) at h
    calc
      _ = ((1-q.val) • (a + r • centered z) + q.val • (P x + r' • centered z)) -
          ((1-q.val) • a + q.val • P x) := by rw [← h]; module
      _ = _ := by unfold u; module
  apply havoid z hz ((r / u) * (1 - q.val)) (by positivity)
  · rw [div_mul_eq_mul_div, div_le_iff₀ hu,one_mul]
    unfold u
    nlinarith
  · rw [mul_smul,heq,← mul_smul,div_mul_cancel₀ _ hu.ne']

lemma positive_frame (o : GEO12.Orientation M) (x : M) (hn : 0 < M.dim) :
    ∃ b : Frame M x, o.sign x b = 1 := by
  let b : Frame M x := Pi.basisFun ℝ _
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (o.unit x b) with h|h
  · exact ⟨b,h⟩
  let i : Fin M.dim := ⟨0,hn⟩
  let w := fun j : Fin M.dim => if j = i then (-1 : ℝˣ) else 1
  have hd : (b.toMatrix (b.unitsSMul w)).det = -1 := by
    rw [Module.Basis.toMatrix_unitsSMul, Matrix.det_diagonal]
    simp [w,apply_ite]
  exact ⟨b.unitsSMul w,by rw [o.change x b,hd,h]; norm_num⟩

structure ChartSimplex (o : GEO12.Orientation M) (u : M → V d) (x : M)
    extends SignedSimplex o u rfl x where
  positive : k = 1
  g : V M.dim → M
  W : Set (V M.dim)
  convex : Convex ℝ W
  nhds : W ∈ 𝓝 (0 : V M.dim)
  cont : ContinuousOn g W
  origin : g 0 = x
  right : ∀ z ∈ W, P (u (g z) - u x) = z
  left : ∀ᶠ y in 𝓝 x, g (P (u y - u x)) = y
  deriv : HasFDerivAt (u ∘ g)
    ((derivative M u x).comp b.equivFun.symm.toLinearMap).toContinuousLinearMap (0 : V M.dim)
  inside : ∀ z : Δ M.dim, r • centered z ∈ W
  param : ∀ z, simplexEquiv (space M) _ s z = g (r • centered z)

theorem positive_simplex_exists (hc : Closed M) (o : GEO12.Orientation M)
    (hn : 0 < M.dim) (u : M → V d) (hu : Embedded M u) (x : M) :
    Nonempty (ChartSimplex o u x) := by
  obtain ⟨b,hb⟩ := positive_frame o x hn
  obtain ⟨P,hP⟩ := (derivative M u x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hu.2.2 x))
  have hp (v : Tangent M x) : P (derivative M u x v) = v := LinearMap.congr_fun hP v
  obtain ⟨g,W,hg,hw,hcont,hinv,hleft,hder⟩ := projected_inverse hc u hu x P hp
  let L : V M.dim ≃ₗ[ℝ] V M.dim := b.equivFun
  let Q : V d →ₗ[ℝ] V M.dim := L.toLinearMap.comp P
  have hQ (z : V M.dim) (hz : L.symm z ∈ W) : Q (u (g (L.symm z)) - u x) = z :=
    (congrArg L (hinv _ hz)).trans (L.apply_symm_apply z)
  have hL := L.symm.toLinearMap.continuous_of_finiteDimensional
  have hw' : L.symm ⁻¹' W ∈ 𝓝 (0 : V M.dim) :=
    (hL.continuousAt (x := 0)) (show W ∈ 𝓝 (L.symm 0) by simpa using hw)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hw'
  let U := Metric.ball (0 : V M.dim) δ
  have hU : U ∈ 𝓝 (0 : V M.dim) := Metric.ball_mem_nhds _ hδ
  let G := g ∘ L.symm
  have hG : ContinuousOn G U := hcont.comp hL.continuousOn hd
  obtain ⟨r,hr,h⟩ := small_scale hU
  let f : C(Δ M.dim,space M) := ⟨fun t => G (r • centered t),
    hG.comp_continuous ((continuous_const (y := r)).smul centered_continuous) h⟩
  let s := (simplexEquiv (space M) M.dim).symm f
  have he (z) : simplexEquiv (space M) _ s z = G (r • centered z) := by
    unfold s; rw [Equiv.apply_symm_apply]; rfl
  have h0 : G 0 = x := by simp [G,hg]
  refine ⟨⟨⟨b,Q,r,s,1,hr,by simp [hb],?_,⟨barycenter,?_⟩,?_⟩,rfl,G,U,
    convex_ball _ _,hU,hG,h0,fun z hz => hQ _ (hd hz),?_,?_,h,he⟩⟩
  · intro i
    refine (congrArg L (hp (b i))).trans ?_
    ext j
    refine (b.equivFun_self i j).trans ?_
    simp [Pi.single_apply,eq_comm]
  · rw [he,centered_barycenter,smul_zero,h0]
  · intro t
    rw [he]
    exact hQ _ (hd (h t))
  · filter_upwards [hleft] with y hy
    change g (L.symm (L (P (u y - u x)))) = y
    rwa [L.symm_apply_apply]
  · have hl := L.symm.toLinearMap.toContinuousLinearMap.hasFDerivAt (x := 0)
    have hder' : HasFDerivAt (u ∘ g) (derivative M u x).toContinuousLinearMap
        (L.symm.toLinearMap.toContinuousLinearMap 0) := by rw [map_zero]; exact hder
    exact hder'.comp 0 hl

def columns (u : M → V d) (P : V d →ₗ[ℝ] V M.dim) {x : M} (b : Frame M x) :
    Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  Matrix.of fun i j => P (derivative M u x (b j)) i

lemma columns_change (u : M → V d) (P : V d →ₗ[ℝ] V M.dim) {x : M} (a b : Frame M x) :
    columns u P b = columns u P a * a.toMatrix b := by
  ext i j
  rw [Matrix.mul_apply]
  have h := congrArg (fun v => P (derivative M u x v) i) (a.sum_repr (b j))
  simpa only [columns,Matrix.of_apply,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Module.Basis.toMatrix_apply,mul_comm] using h.symm

lemma columns_dual {o : GEO12.Orientation M} {u : M → V d} {x : M}
    (s : SignedSimplex o u rfl x) : columns u s.P s.b = 1 := by
  ext i j
  simp [columns,s.dual,Pi.single_apply,Matrix.one_apply]

lemma positive_transition (o : GEO12.Orientation M) (u : M → V d) (hu : Embedded M u)
    (x : M) (s : SignedSimplex o u rfl x) (hs : s.k = 1) :
    ∀ᶠ y in 𝓝 x, ∀ b : Frame M y, o.sign y b = 1 → 0 < (columns u s.P b).det := by
  obtain ⟨U,a,ho,hx,ha⟩ := NormalBundles.smoothFrame x
  have hcont : ContinuousAt (fun y => columns u s.P (a y)) x := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    have h := NormalBundles.derivCont hu id U (fun y => a y j) (ha j).continuousOn
    exact (continuous_apply i).continuousAt.comp
      (s.P.continuous_of_finiteDimensional.continuousAt.comp
        (h.continuousAt (ho.mem_nhds hx)))
  have hsign := (o.continuous U ho a ha).continuousAt (ho.mem_nhds hx)
  have hx' : 0 < (columns u s.P (a x)).det * o.sign x (a x) := by
    rw [columns_change u s.P s.b (a x),columns_dual,one_mul,o.change x s.b,
      ← s.sign,hs,Int.cast_one,mul_one]
    rcases (NormalBundles.nz s.b (a x)).lt_or_gt with h|h
    · simp [not_lt.mpr h.le,h]
    · simp [h]
  have hd : ContinuousAt (fun y => (columns u s.P (a y)).det) x :=
    (continuous_id.matrix_det.continuousAt.comp hcont)
  filter_upwards [((hd.mul hsign).eventually (lt_mem_nhds hx'))] with y hy
  intro b hb
  rw [columns_change u s.P (a y) b, Matrix.det_mul]
  rw [o.change y (a y)] at hb
  change 0 < (columns u s.P (a y)).det * o.sign y (a y) at hy
  rcases (NormalBundles.nz (a y) b).lt_or_gt with h|h
  · rw [ite_eq_right (not_lt.mpr h.le),neg_one_mul,neg_eq_iff_eq_neg] at hb
    rw [hb,mul_neg_one,neg_pos] at hy
    exact mul_pos_of_neg_of_neg hy h
  · rw [ite_eq_left h,one_mul] at hb
    rw [hb,mul_one] at hy
    exact mul_pos hy h

abbrev Sq (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

lemma path_positive (hn : 0 < n) (A : Sq n) (h : 0 < A.det) :
    ∃ p : C(unitInterval,Sq n), p 0 = 1 ∧ p 1 = A ∧ ∀ t, 0 < (p t).det := by
  let r := A.det ^ ((n : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos h _
  have he : r ^ n = A.det := Real.rpow_inv_natCast_pow h.le hn.ne'
  let B := r⁻¹ • A
  have hb : B.det = 1 := by
    rw [show B = r⁻¹ • A from rfl,Matrix.det_smul,Fintype.card_fin,
      inv_pow,he,inv_mul_cancel₀ h.ne']
  have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (by simp [hb])
  let G := Specs.GeoEleven.D01.SpecialLinearCartan.SL n
  let b : G := ⟨hu.unit,by
    change (Units.map Matrix.detMonoidHom) hu.unit = 1
    exact Units.ext hb⟩
  let : PathConnectedSpace G := GeoEleven.D01.SpecialLinearCartan.pathConnected n hn
  let q := PathConnectedSpace.somePath (1 : G) b
  let f : unitInterval → Sq n := fun t => (q t).val.val
  have hf : Continuous f := Units.continuous_val.comp (continuous_subtype_val.comp q.continuous)
  let a : unitInterval → ℝ := fun t => (1 - t.val) + t.val * r
  have ha : Continuous a := by unfold a; fun_prop
  refine ⟨⟨fun t => a t • f t,ha.smul hf⟩,?_,?_,?_⟩
  · change a 0 • f 0 = _
    simp [a,f]
  · change a 1 • f 1 = _
    have hf1 : f 1 = B := by unfold f; rw [q.target]; rfl
    rw [hf1,show a 1 = r by simp [a]]
    exact smul_inv_smul₀ hr.ne' _
  · intro t
    have hf1 : (f t).det = 1 := congrArg Units.val
      (show (Units.map Matrix.detMonoidHom) (q t).val = 1 from (q t).property)
    have ht : 0 < a t := by
      unfold a
      rcases t.property.1.eq_or_lt with ht|ht
      · rw [← ht]; simp
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos ht hr)
    change 0 < (a t • f t).det
    rw [Matrix.det_smul,hf1,mul_one]
    exact pow_pos ht _

open scoped Matrix
lemma small_family {T : Type} [TopologicalSpace T] [CompactSpace T] (f : C(T,V n))
    {W : Set (V n)} (a : V n) (hw : W ∈ 𝓝 a) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ t, a + r • f t ∈ W := by
  obtain ⟨U,hU,hu,h0⟩ := mem_nhds_iff.mp hw
  have hp : Continuous (fun p : ℝ × T => a + p.1 • f p.2) := by fun_prop
  obtain ⟨I,J,hi,_,hi0,hj,hij⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_univ (X := T))
    (hu.preimage hp) (by rintro ⟨r,b⟩ ⟨hr,_⟩; change r = 0 at hr; simpa [hr] using h0)
  exact Filter.eventually_of_mem (hi.mem_nhds (hi0 rfl)) fun _ hr t =>
    hU (hij (Set.mk_mem_prod hr (hj (Set.mem_univ t))))

lemma linear_homotopy (x : M) (P : M → V (n+1)) (g : V (n+1) → M)
    (W : Set (V (n+1))) (hw : W ∈ 𝓝 (P x)) (hg : ContinuousOn g W)
    (hi : ∀ v ∈ W, P (g v) = v)
    (A : Sq (n+1)) (ha : 0 < A.det) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ H : C(unitInterval × Δ (n+1),space M),
        (∀ z, H (0,z) = g (P x + r • centered z)) ∧
        (∀ z, H (1,z) = g (P x + r • (A *ᵥ centered z))) ∧
        (∀ q z, (∃ i, z.weights i = 0) → H (q,z) ≠ x) := by
  obtain ⟨p,h0,h1,hp⟩ := path_positive (Nat.succ_pos _) A ha
  let f : C(unitInterval × Δ (n+1),V (n+1)) :=
    ⟨fun t => p t.1 *ᵥ centered t.2,
      (p.continuous.comp continuous_fst).matrix_mulVec (centered_continuous.comp continuous_snd)⟩
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (small_family f (P x) hw),
    self_mem_nhdsWithin] with r hr hpos
  let F : unitInterval × Δ (n+1) → V (n+1) := fun t => P x + r • f t
  have hF : Continuous F := by unfold F; fun_prop
  refine ⟨⟨g ∘ F,hg.comp_continuous hF hr⟩,?_,?_,?_⟩
  · intro z
    change g (P x + r • (p 0 *ᵥ centered z)) = _
    rw [h0,Matrix.one_mulVec]
  · intro z
    change g (P x + r • (p 1 *ᵥ centered z)) = _
    rw [h1]
  · intro q z hz he
    have heq := hi _ (hr (q,z))
    change g (P x + r • f (q,z)) = x at he
    rw [he] at heq
    have hz' : r • f (q,z) = 0 := add_left_cancel (heq.symm.trans (add_zero _).symm)
    have hi' := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (p q)).mpr
      (isUnit_iff_ne_zero.mpr (hp q).ne'))
    exact centered_ne_zero hz (hi' (((smul_eq_zero.mp hz').resolve_left
      (ne_of_gt (show 0 < r from hpos))).trans (Matrix.mulVec_zero _).symm))

lemma avoids_zero (A : Sq n) (ha : 0 < A.det)
    (F : V n → V n) (h0 : F 0 = 0)
    (hF : HasFDerivAt F A.mulVecLin.toContinuousLinearMap 0) :
    ∀ᶠ v in 𝓝 (0 : V n), v ≠ 0 → ∀ q : unitInterval,
      (1-q.val) • (A *ᵥ v) + q.val • F v ≠ 0 := by
  have hin : Function.Injective A.mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr
      (isUnit_iff_ne_zero.mpr ha.ne'))
  let L := LinearEquiv.ofInjectiveEndo A.mulVecLin hin
  let T := L.symm.toLinearMap.toContinuousLinearMap
  have ht : HasFDerivAt (T ∘ F) (ContinuousLinearMap.id ℝ (V n)) 0 := by
    have he : T.comp A.mulVecLin.toContinuousLinearMap = ContinuousLinearMap.id ℝ (V n) :=
      ContinuousLinearMap.ext fun z => L.symm_apply_apply z
    rw [← he]
    exact T.hasFDerivAt.comp _ hF
  filter_upwards [(hasFDerivAt_iff_isLittleO_nhds_zero.mp ht).bound
    (by norm_num : (0 : ℝ) < 1/2)] with v hv
  simp only [zero_add,Function.comp_apply,h0,map_zero,sub_zero,ContinuousLinearMap.id_apply] at hv
  intro hv0 q he
  have hT : T (A *ᵥ v) = v := L.symm_apply_apply v
  have he' := congrArg T he
  rw [map_add,map_smul,map_smul,map_zero,hT] at he'
  have hm : q.val • (T (F v) - v) = -v := by
    rw [smul_sub]
    rw [sub_smul,one_smul] at he'
    linear_combination (norm := module) he'
  have hle := norm_smul_le q.val (T (F v) - v)
  rw [hm,norm_neg,Real.norm_eq_abs,abs_of_nonneg q.property.1] at hle
  have := hle.trans (mul_le_of_le_one_left (norm_nonneg _) q.property.2)
  linarith [norm_pos_iff.mpr hv0]

lemma nonlinear_homotopy (x : M) (P : M → V n) (g : V n → M)
    (W : Set (V n)) (hw : W ∈ 𝓝 (P x)) (hc : Convex ℝ W) (hg : ContinuousOn g W)
    (hi : ∀ v ∈ W, P (g v) = v) (hl : ∀ᶠ y in 𝓝 x, g (P y) = y)
    (A : Sq n) (ha : 0 < A.det) (G : V n → M) (h0 : G 0 = x)
    (U : Set (V n)) (hu : U ∈ 𝓝 (0 : V n)) (hG : ContinuousOn G U)
    (hp : Continuous P)
    (hd : HasFDerivAt (fun v => P (G v) - P x) A.mulVecLin.toContinuousLinearMap 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ H : C(unitInterval × Δ n,space M),
        (∀ z, H (0,z) = g (P x + r • (A *ᵥ centered z))) ∧
        (∀ z, H (1,z) = G (r • centered z)) ∧
        (∀ q z, (∃ i, z.weights i = 0) → H (q,z) ≠ x) := by
  let F := fun v => P (G v) - P x
  have he := avoids_zero A ha F (by simp [F,h0]) hd
  have hgg : Filter.Tendsto G (𝓝 0) (𝓝 x) := h0 ▸ hG.continuousAt hu
  have ha' : Continuous (fun v => P x + A *ᵥ v) :=
    continuous_const.add (continuous_const.matrix_mulVec continuous_id)
  have hall : ∀ᶠ v in 𝓝 (0 : V n), v ∈ U ∧ P x + A *ᵥ v ∈ W ∧
      P (G v) ∈ W ∧ g (P (G v)) = G v ∧
      (v ≠ 0 → ∀ q : unitInterval, (1-q.val) • (A *ᵥ v) + q.val • F v ≠ 0) := by
    have hw' : ∀ᶠ v in 𝓝 (0 : V n), P x + A *ᵥ v ∈ W :=
      (ha'.continuousAt (x := 0)) (show W ∈ 𝓝 (P x + A *ᵥ 0) by simpa using hw)
    exact Filter.Eventually.and hu (hw'.and (((hp.continuousAt.tendsto.comp hgg).eventually
      (Filter.eventually_mem_set.mpr hw)).and ((hgg.eventually hl).and he)))
  have hsmall := small_family (⟨centered,centered_continuous⟩ : C(Δ n,V n)) 0 hall
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds hsmall,
    self_mem_nhdsWithin] with r hr hr'
  simp only [ContinuousMap.coe_mk,zero_add,Set.mem_setOf_eq] at hr
  let f : unitInterval × Δ n → V n := fun p => r • centered p.2
  have hf : Continuous f := (continuous_const (y := r)).smul (centered_continuous.comp continuous_snd)
  let l := fun p : unitInterval × Δ n => (1 - p.1.val) • (P x + A *ᵥ f p) +
    p.1.val • P (G (f p))
  have hl' : Continuous l :=
    (continuous_const.sub continuous_fst.subtype_val).smul (ha'.comp hf) |>.add
      (continuous_fst.subtype_val.smul
        (hp.comp (hG.comp_continuous hf (fun p => (hr p.2).1))))
  have hmem (p) : l p ∈ W := hc (hr p.2).2.1 (hr p.2).2.2.1
    (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)
  refine ⟨⟨g ∘ l,hg.comp_continuous hl' hmem⟩,?_,?_,?_⟩
  · intro z
    change g (l (0,z)) = _
    simp [l,f,Matrix.mulVec_smul]
  · intro z
    change g (l (1,z)) = _
    simpa [l,f] using (hr z).2.2.2.1
  · intro q z hz h
    change g (l (q,z)) = x at h
    have hq := hi _ (hmem (q,z))
    rw [h] at hq
    apply (hr z).2.2.2.2 (smul_ne_zero (ne_of_gt (show 0 < r from hr')) (centered_ne_zero hz)) q
    change P x = (1 - q.val) • (P x + A *ᵥ (r • centered z)) +
      q.val • P (G (r • centered z)) at hq
    unfold F
    linear_combination (norm := module) -hq

def Matches (x : M) (s t : Simplex (space M) n) : Prop :=
  ∃ a b : cycles (X := space M) ({x}ᶜ) n,
    a.val = Finsupp.single s 1 ∧ b.val = Finsupp.single t 1 ∧ cls a = cls b

lemma Matches.trans {x : M} {s t w : Simplex (space M) n}
    (h : Matches x s t) (h' : Matches x t w) : Matches x s w := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨c,d,hc,hd,e'⟩ := h'
  have eq : b = c := Subtype.ext (hb.trans hc.symm)
  exact ⟨a,d,ha,hd,e.trans (eq.symm ▸ e')⟩

lemma Matches.symm {x : M} {s t : Simplex (space M) n}
    (h : Matches x s t) : Matches x t s := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  exact ⟨b,a,hb,ha,e.symm⟩

def slice (H : C(unitInterval × Δ n,space M)) (q : unitInterval) :
    Simplex (space M) n :=
  (simplexEquiv (space M) n).symm
    ⟨fun z => H (q,z),H.continuous.comp (continuous_const.prodMk continuous_id)⟩

lemma slice_apply (H : C(unitInterval × Δ n,space M)) (q : unitInterval) (z : Δ n) :
    simplexEquiv (space M) n (slice H q) z = H (q,z) := by
  unfold slice
  rw [Equiv.apply_symm_apply]
  rfl

lemma slice_matches (hn : 0 < n) (x : M) (H : C(unitInterval × Δ n,space M))
    (hh : ∀ q z, (∃ i, z.weights i = 0) → H (q,z) ≠ x) :
    Matches x (slice H 0) (slice H 1) := by
  cases n with
  | zero => omega
  | succ n =>
    exact compare_by_homotopy _ _ 1
      { toFun := H
        continuous_toFun := H.continuous
        map_zero_left := fun z => (slice_apply H 0 z).symm
        map_one_left := fun z => (slice_apply H 1 z).symm } hh

lemma avoid_near (r : ℝ) (hr : 0 < r) :
    ∀ᶠ a in 𝓝 (0 : V n), ∀ z : Δ n, (∃ i, z.weights i = 0) →
      ∀ l : ℝ, 0 ≤ l → l ≤ 1 → l • (a - 0) ≠ r • centered z := by
  let K : Set (Δ n) := {z | ∃ i, z.weights i = 0}
  have hk : IsCompact K := by
    have he : K = ⋃ i, {z : Δ n | z.weights i = 0} := by ext z; simp [K]
    rw [he]
    exact isCompact_iUnion fun i => (isClosed_eq (continuous_weights_apply ℝ i)
      continuous_const).isCompact
  let f : (V n × (unitInterval × Δ n)) → V n :=
    fun p => p.2.1.val • (p.1 - 0) - r • centered p.2.2
  have hf : Continuous f := by
    have hc := @centered_continuous n
    unfold f
    fun_prop
  obtain ⟨U,W,hu,_,h0,hw,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : V n))) ((isCompact_univ (X := unitInterval)).prod hk)
    (isOpen_ne_fun hf (continuous_const (y := 0))) (by
      rintro ⟨a,q,z⟩ ⟨ha,_,hz⟩
      change a = 0 at ha
      change q.val • (a - 0) - r • centered z ≠ 0
      simpa [ha] using smul_ne_zero hr.ne' (centered_ne_zero hz))
  filter_upwards [hu.mem_nhds (h0 rfl)] with a ha
  intro z hz l hl hl'
  exact sub_ne_zero.mp (h (a := (a,⟨l,hl,hl'⟩,z)) ⟨ha,hw ⟨Set.mem_univ _,hz⟩⟩)

lemma match_two (hn : 0 < n) (x : M) (s t : Simplex (space M) n)
    (P Q : M → V n) (g G : V n → M) (W U : Set (V n))
    (hw : W ∈ 𝓝 (P x)) (hc : Convex ℝ W) (hg : ContinuousOn g W)
    (hi : ∀ v ∈ W, P (g v) = v) (hl : ∀ᶠ y in 𝓝 x, g (P y) = y)
    (A : Sq n) (ha : 0 < A.det) (h0 : G 0 = x)
    (hu : U ∈ 𝓝 (0 : V n)) (hc' : Convex ℝ U) (hG : ContinuousOn G U)
    (hi' : ∀ v ∈ U, Q (G v) = v) (hq : Q x = 0)
    (hp : Continuous P)
    (hd : HasFDerivAt (fun v => P (G v) - P x) A.mulVecLin.toContinuousLinearMap 0)
    (a b : ℝ) (ha' : 0 < a) (hb : 0 < b)
    (hs : ∀ z, a • centered z ∈ W ∧ simplexEquiv (space M) _ s z = g (a • centered z))
    (ht : ∀ z, b • centered z ∈ U ∧ simplexEquiv (space M) _ t z = G (b • centered z))
    (havoid : ∀ z : Δ n, (∃ i, z.weights i = 0) →
      ∀ l : ℝ, 0 ≤ l → l ≤ 1 → l • (P x - 0) ≠ a • centered z) :
    Matches x s t := by
  cases n with
  | zero => omega
  | succ n =>
    have h1 := linear_homotopy x P g W hw hg hi A ha
    have h2 := nonlinear_homotopy x P g W hw hc hg hi hl A ha G h0 U hu hG hp hd
    let c : C(Δ (n+1),V (n+1)) := ⟨centered,centered_continuous⟩
    have h3 := (small_family c (P x) hw).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h4 := (small_family c 0 hu).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨r,hr,H1,H2,h3',h4'⟩ := (Filter.eventually_mem_set.mpr self_mem_nhdsWithin |>.and
      (h1.and (h2.and (h3.and h4)))).exists
    obtain ⟨L,hL0,hL1,hL⟩ := H1
    obtain ⟨N,hN0,hN1,hN⟩ := H2
    have he : slice L 1 = slice N 0 := by
      apply (simplexEquiv (space M) (n+1)).injective
      ext z
      rw [slice_apply,slice_apply,hL1,hN0]
    have mid := slice_matches hn x L hL
    rw [he] at mid
    refine Matches.trans ?_ ((mid.trans (slice_matches hn x N hN)).trans (Matches.symm ?_))
    · apply compare_in_chart x 1 s (slice L 0) P g W hc hg hi 0 a r ha' hr _ _ havoid
      · intro z
        simpa using hs z
      · intro z
        exact ⟨h3' z,(slice_apply L 0 z).trans (hL0 z)⟩
    · apply compare_in_chart x 1 t (slice N 1) Q G U hc' hG hi' 0 b r hb hr
      · intro z
        simpa using ht z
      · intro z
        rw [hq,zero_add,slice_apply,hN1]
        exact ⟨by simpa [c] using h4' z,rfl⟩
      · intro z hz l _ _
        rw [hq,sub_zero,smul_zero]
        exact (smul_ne_zero hb.ne' (centered_ne_zero hz)).symm

lemma transition_deriv {x y : M} {o : GEO12.Orientation M} {u : M → V d}
    (s : ChartSimplex o u x) (t : ChartSimplex o u y) :
    HasFDerivAt (fun v => s.P (u (t.g v) - u x) - s.P (u y - u x))
      (columns u s.P t.b).mulVecLin.toContinuousLinearMap 0 := by
  let L := s.P.toContinuousLinearMap
  let D := ((derivative M u y).comp t.b.equivFun.symm.toLinearMap).toContinuousLinearMap
  have he : (columns u s.P t.b).mulVecLin.toContinuousLinearMap = L.comp D := by
    ext v i
    change ((columns u s.P t.b) *ᵥ v) i =
      s.P (derivative M u y (t.b.equivFun.symm v)) i
    simp only [Matrix.mulVec,dotProduct,columns,Matrix.of_apply,Module.Basis.equivFun_symm_apply,
      map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact (L.hasFDerivAt.comp 0 (t.deriv.sub_const (u x))).sub_const _

lemma charts_agree (o : GEO12.Orientation M) (u : M → V d) (hu : Embedded M u)
    (hn : 0 < M.dim) (S : ∀ x, ChartSimplex o u x) (x : M) :
    AgreeNear (fun x => (S x).toSignedSimplex) x := by
  let s := S x
  let P : M → V M.dim := fun y => s.P (u y - u x)
  have hp : Continuous P := s.P.continuous_of_finiteDimensional.comp
    (hu.1.continuous.sub continuous_const)
  have h0 : P x = 0 := by simp [P]
  have hpn : Filter.Tendsto P (𝓝 x) (𝓝 0) := h0 ▸ hp.continuousAt
  have hW := hpn.eventually ((eventually_eventually_nhds.mpr
    (Filter.eventually_mem_set.mpr s.nhds)))
  filter_upwards [positive_transition o u hu x s.toSignedSimplex s.positive,
    hW, eventually_eventually_nhds.mpr s.left,
    hpn.eventually (avoid_near s.r s.pos)] with y hy hw hl hav
  let t := S y
  have hsign : o.sign y t.b = 1 := by rw [← t.sign,t.positive,Int.cast_one]
  have h := match_two hn y s.s t.s P (fun z => t.P (u z - u y)) s.g t.g s.W t.W
    hw s.convex s.cont s.right hl _ (hy t.b hsign) t.origin t.nhds t.convex
    t.cont t.right (by simp) hp (transition_deriv s t) s.r t.r s.pos t.pos
    (fun z => ⟨s.inside z,s.param z⟩) (fun z => ⟨t.inside z,t.param z⟩) hav
  change ∃ a e : cycles (X := space M) ({y}ᶜ) M.dim, a.val = Finsupp.single s.s s.k ∧
    e.val = Finsupp.single t.s t.k ∧ cls a = cls e
  rw [s.positive,t.positive]
  exact h

theorem fundamental_exists : FixedZeroFundamentalSpec.fundamentalExistsType := by
  intro M hc o n d hn u hu
  cases n with
  | zero => exact fundamental_zero hc.1 o hn u
  | succ n =>
    have hp : 0 < M.dim := by omega
    let S := fun x => (positive_simplex_exists hc o hp u hu x).some
    have h : ∀ m (hm : M.dim = m), ∃ T : ∀ x, SignedSimplex o u hm x,
        ∀ x, AgreeNear T x := by
      rintro _ rfl
      exact ⟨_,charts_agree o u hu hp S⟩
    obtain ⟨T,hT⟩ := h _ hn
    exact fundamental_of_agree hc o hn u T hT

end IndexGeometry.TOP08.FixedZeroFundamental

