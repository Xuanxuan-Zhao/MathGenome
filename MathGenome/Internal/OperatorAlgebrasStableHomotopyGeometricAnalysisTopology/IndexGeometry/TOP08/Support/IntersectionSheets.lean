import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SheetCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SheetTransfer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SheetVertical
import MathGenome.Internal.AlgebraCore.P103.Ch11.ArbitraryRankPIDSubmodules
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DChartSign
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ExcisionMayerVietoris
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.ThomClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.EilenbergZilber
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.IntersectionSheets

noncomputable section
namespace IndexGeometry.TOP08.IntersectionSheets
open GEO12 IndexGeometry.TOP08.Geometry JointTopology.Homotopy.HCover.Spec IntersectionSpec
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open JointTopology
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {M : Space} {p q : ℕ}

def order (h : p+q=M.dim) : Fin p ⊕ Fin q ≃ Fin M.dim :=
  finSumFinEquiv.trans (finCongr h)

def restrictCoords {n k : ℕ} (i : Fin k → Fin n) : E n →L[ℝ] E k :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i j)

def first (h : p+q=M.dim) := restrictCoords fun j => order h (.inl j)
def second (h : p+q=M.dim) := restrictCoords fun j => order h (.inr j)

def normal (h : p+q=M.dim) (A : E p →L[ℝ] E M.dim) (B : E q →L[ℝ] E M.dim) :=
  A.comp (first h) - B.comp (second h)

theorem normal_det (h : p+q=M.dim) (A : E p →L[ℝ] E M.dim) (B : E q →L[ℝ] E M.dim) :
    LinearMap.det (normal h A B).toLinearMap = (block h A B).det * (-1)^q := by
  let d : Fin M.dim → ℝ := fun j => Sum.elim (fun _ => 1) (fun _ => -1) ((order h).symm j)
  have mat : LinearMap.toMatrix' (normal h A B).toLinearMap =
      block h A B * Matrix.diagonal d := by
    ext i j
    obtain ⟨j,rfl⟩ := (order h).surjective j
    rw [Matrix.mul_diagonal,LinearMap.toMatrix'_apply]
    have co (a : Fin p ⊕ Fin q) :
        Fin.cast h.symm (order h a) = finSumFinEquiv a := by simp [order,finCongr]
    have val (a b : Fin p ⊕ Fin q) :
        (Pi.single (order h a) (1 : ℝ) : E M.dim) (order h b) =
          if b = a then 1 else 0 := by simp [Pi.single_apply]
    cases j with
    | inl j =>
      have l : first h (Pi.single (order h (.inl j)) 1) = Pi.single j 1 := by
        ext k
        change (Pi.single _ (1 : ℝ) : E M.dim) (order h (.inl k)) = _
        rw [val]; simp [Pi.single_apply]
      have r : second h (Pi.single (order h (.inl j)) 1) = 0 := by
        ext k
        change (Pi.single _ (1 : ℝ) : E M.dim) (order h (.inr k)) = _
        rw [val]; simp
      simp [normal,l,r,block,co,d]
    | inr j =>
      have l : first h (Pi.single (order h (.inr j)) 1) = 0 := by
        ext k
        change (Pi.single _ (1 : ℝ) : E M.dim) (order h (.inl k)) = _
        rw [val]; simp
      have r : second h (Pi.single (order h (.inr j)) 1) = Pi.single j 1 := by
        ext k
        change (Pi.single _ (1 : ℝ) : E M.dim) (order h (.inr k)) = _
        rw [val]; simp [Pi.single_apply]
      simp [normal,l,r,block,co,d]
  rw [← LinearMap.det_toMatrix',mat,Matrix.det_mul,Matrix.det_diagonal,
    ← Equiv.prod_comp (order h) d,Fintype.prod_sum_type]
  simp [d]

theorem normal_equiv (h : p+q=M.dim) (A : E p →L[ℝ] E M.dim) (B : E q →L[ℝ] E M.dim)
    (hd : (block h A B).det ≠ 0) :
    ∃ L : E M.dim ≃L[ℝ] E M.dim, L.toContinuousLinearMap = normal h A B ∧
      LinearSignSpec.sign (((coords M.dim).trans L).trans (coords M.dim).symm) =
        sign (block h A B).det * (-1)^q := by
  have nz : LinearMap.det (normal h A B).toLinearMap ≠ 0 := by
    rw [normal_det]; exact mul_ne_zero hd (by simp)
  have inj : Function.Injective (normal h A B).toLinearMap := by
    exact LinearMap.ker_eq_bot.mp (Classical.byContradiction fun hn => nz (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn))
  let L := (LinearEquiv.ofBijective (normal h A B).toLinearMap
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  refine ⟨L,rfl,?_⟩
  have dt : (LinearEquiv.det (((coords M.dim).trans L).trans
      (coords M.dim).symm).toLinearEquiv).val = (block h A B).det * (-1)^q := by
    rw [LinearEquiv.coe_det,← normal_det]
    exact LinearMap.det_conj (normal h A B).toLinearMap (coords M.dim).symm.toLinearEquiv
  have pow (k : ℕ) : DLinearSign.sg ((-1 : ℝ)^k) = (-1)^k := by
    induction k with
    | zero => simp [DLinearSign.sg]
    | succ k ih =>
      rw [pow_succ,DLinearSign.sg_mul (by simp) (by simp),ih,pow_succ]
      simp [DLinearSign.sg]
  unfold LinearSignSpec.sign
  rw [dt]
  exact (DLinearSign.sg_mul hd (show (-1 : ℝ)^q ≠ 0 by simp)).trans
    (congrArg (fun a => sign (block h A B).det * a) (pow q))

def difference (h : p+q=M.dim) (F : E p → E M.dim) (G : E q → E M.dim)
    (a : E p) (b : E q) (v : E M.dim) :=
  F (first h v + a) - G (second h v + b)

theorem difference_germ (h : p+q=M.dim) {F : E p → E M.dim} {G : E q → E M.dim}
    {a : E p} {b : E q} (hf : ContDiffAt ℝ 1 F a) (hg : ContDiffAt ℝ 1 G b)
    (eq : F a = G b) (hd : (block h (fderiv ℝ F a) (fderiv ℝ G b)).det ≠ 0) :
    ∃ L : E M.dim ≃L[ℝ] E M.dim, ChartSignSpec.Germ (difference h F G a b) L ∧
      LinearSignSpec.sign (((coords M.dim).trans L).trans (coords M.dim).symm) =
        sign (block h (fderiv ℝ F a) (fderiv ℝ G b)).det * (-1)^q := by
  obtain ⟨L,hL,sg⟩ := normal_equiv h _ _ hd
  have cf : ContDiffAt ℝ 1 F (first h 0 + a) := by simpa
  have cg : ContDiffAt ℝ 1 G (second h 0 + b) := by simpa
  refine ⟨L,⟨by simp [difference,eq],?_,?_⟩,sg⟩
  · exact (cf.comp 0 ((first h).contDiff.contDiffAt.add contDiffAt_const)).sub
      (cg.comp 0 ((second h).contDiff.contDiffAt.add contDiffAt_const))
  · rw [hL]
    have df := ((cf.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : E M.dim)
      ((first h).hasFDerivAt.add_const a))
    have dg := ((cg.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : E M.dim)
      ((second h).hasFDerivAt.add_const b))
    simp only [map_zero,zero_add] at df dg
    exact df.sub dg

/-- Excision on any sufficiently small chart gives the same local degree.
The source class may be any integral multiple of the ordered generator. -/
theorem germ_degree {k : ℕ} {F : E k → E k} {L : E k ≃L[ℝ] E k}
    (germ : ChartSignSpec.Germ F L)
    (U : ChartSignSpec.Patch (E k)) (g : U.cut.excised ⟶ localPair (E k) 0)
    (hg : ∀ v, g.map v = F v.val)
    (u : relativeHomology ℤ ℤ (localPair (E k) 0) k)
    (hu : LinearSignSpec.Oriented ℤ (coords k) 1 u)
    (w : relativeHomology ℤ ℤ U.cut.excised k) (r : ℤ)
    (hw : (relativeHomologyFunctor ℤ ℤ k).map U.cut.inclusion w = r • u) :
    (relativeHomologyFunctor ℤ ℤ k).map g w =
      (r * LinearSignSpec.sign (((coords k).trans L).trans (coords k).symm)) • u := by
  have hl := (DChartSign.linearization ℤ _ _ F L germ U g hg k).2
  have act := DLinearSign.action ℤ k _ _ (coords k) (coords k) L 1 1 u u hu hu
  rw [hl,ModuleCat.comp_apply,hw,map_zsmul, mul_smul]
  simp only [Units.val_one,one_mul] at act
  exact congrArg (fun t => r • t) act

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {b : M}

def chartMap (f : C(X,Total b)) (x : X) (e : OpenPartialHomeomorph X (E p)) :=
  fun v => extChartAt M.model (down (f x)) (down (f (e.symm v)))

theorem chart_regular {f : C(X,Total b)} {x : X} {e : OpenPartialHomeomorph X (E p)}
    (ex : x ∈ e.source)
    (hf : ContMDiffAt 𝓘(ℝ,E p) M.model 1 (fun v => down (f (e.symm v))) (e x)) :
    ContDiffAt ℝ 1 (chartMap f x e) (e x) := by
  have a : ContMDiffAt M.model 𝓘(ℝ,E M.dim) 1 (extChartAt M.model (down (f x)))
      (down (f (e.symm (e x)))) := by rw [e.left_inv ex]; exact contMDiffAt_extChartAt
  exact contMDiffAt_iff_contDiffAt.mp (a.comp (f:=fun v => down (f (e.symm v))) (e x) hf)

/-- In first-minus-second normal coordinates the multiplicity of a hit is
recovered by the target orientation and the second-block sign correction. -/
theorem hit_degree {h : p+q=M.dim} {o : GEO12.Orientation M}
    {f : C(X,Total b)} {g : C(Y,Total b)} {c : Cn X p} {d : Cn Y q}
    {x : X} {y : Y} {z : ℤ} (eq : f x = g y) (hit : Hit h o f g c d x y z) :
    ∃ (e : OpenPartialHomeomorph X (E p)) (l : OpenPartialHomeomorph Y (E q))
      (m n : ℤ), Weight c x e m ∧ Weight d y l n ∧
      let F := difference h (chartMap f x e) (chartMap g y l) (e x) (l y)
      (∀ V ∈ 𝓝 (0 : E M.dim), ∃ U : ChartSignSpec.Patch (E M.dim), U.carrier ⊆ V ∧
        ∃ a : U.cut.excised ⟶ localPair (E M.dim) 0, ∀ v, a.map v = F v.val) ∧
      ∀ (U : ChartSignSpec.Patch (E M.dim)) (a : U.cut.excised ⟶ localPair (E M.dim) 0),
        (∀ v, a.map v = F v.val) →
        ∀ u, LinearSignSpec.Oriented ℤ (coords M.dim) 1 u →
        ∀ w, (relativeHomologyFunctor ℤ ℤ M.dim).map U.cut.inclusion w = (m*n) • u →
          (relativeHomologyFunctor ℤ ℤ M.dim).map a w =
            (z * chartSign o (down (f x)) * (-1)^q) • u := by
  obtain ⟨e,l,m,n,we,wl,cf,cg,det,hz⟩ := hit
  have ex : x ∈ e.source := we.choose
  have ly : y ∈ l.source := wl.choose
  have ce : chartMap f x e (e x) = chartMap g y l (l y) := by
    simp only [chartMap,e.left_inv ex,l.left_inv ly,eq]
  obtain ⟨L,germ,sg⟩ := difference_germ h (chart_regular ex cf) (chart_regular ly cg) ce det
  refine ⟨e,l,m,n,we,wl,?_⟩
  constructor
  · intro V hv
    obtain ⟨r,hr,_,_,_,sub,_,a,_,ha,_⟩ := DChartSign.scaling _ _ _ L germ V hv
    exact ⟨ChartSignSpec.ballPatch _ r hr,sub,a,ha⟩
  · intro U a ha u hu w hw
    refine (germ_degree germ U a ha u hu w (m*n) hw).trans ?_
    rw [sg,hz]
    change (m*n * (sign (block h (derivAt f x e) (derivAt g y l)).det * (-1)^q)) • u = _
    congr 1
    unfold chartSign
    split <;> ring

open P202.LocalOrientation P202.CompactOrientation

theorem restrict_singleton (x : X) (k : ℕ)
    (a : SupportedGroup ℤ X {x} k) :
    restrictPoint ℤ (Set.mem_singleton x) k a = a := by
  change ((relativeHomologyFunctor ℤ ℤ k).map (𝟙 (localPair X x))).hom a = a
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Finite disjoint support gluing in arbitrary Hausdorff spaces. -/
theorem finite_gluing [T2Space X] (k : ℕ) {K : Set X} (hK : K.Finite)
    (t : ∀ x : X, LocalGroup ℤ X x k) :
    ∃! a : SupportedGroup ℤ X K k, ∀ x (hx : x ∈ K), restrictPoint ℤ hx k a = t x := by
  induction K, hK using Set.Finite.induction_on with
  | empty =>
    exact ⟨0,fun x hx => hx.elim,fun a _ =>
      (ModuleCat.isZero_iff_subsingleton.mp (emptySupport_isZero ℤ k)).elim a 0⟩
  | @insert x S hx hS ih =>
    rw [Set.insert_eq]
    have he : ({x} : Set X) ∩ S = ∅ := Set.disjoint_iff_inter_eq_empty.mp
      (Set.disjoint_singleton_left.mpr hx)
    obtain ⟨a,ha,ua⟩ := ih
    obtain ⟨inj,glue⟩ := supportGluing ℤ {x} S isCompact_singleton hS.isCompact
    have zero (j : ℕ) : Limits.IsZero (SupportedGroup ℤ X ({x} ∩ S) j) := by
      rw [he]; exact emptySupport_isZero ℤ j
    obtain ⟨c,l,r⟩ := glue k (t x) a ((ModuleCat.isZero_iff_subsingleton.mp (zero k)).elim _ _)
    refine ⟨c,?_,?_⟩
    · intro y hy
      rcases hy with e|hs
      · obtain rfl := Set.mem_singleton_iff.mp e
        rw [← restrictPoint_supportLinear ℤ Set.subset_union_left (Set.mem_singleton y) k c,
          l,restrict_singleton]
      · rw [← restrictPoint_supportLinear ℤ Set.subset_union_right hs k c,r,ha y hs]
    · intro d hd
      apply inj k (zero _) d c
      · rw [l,← restrict_singleton x k (supportLinear ℤ Set.subset_union_left k d),
          restrictPoint_supportLinear,hd]
      · rw [r]
        apply ua
        intro y hy
        rw [restrictPoint_supportLinear,hd]

theorem finite_localization [T2Space X] (k : ℕ) (s : Finset X)
    (a : SupportedGroup ℤ X (s : Set X) k)
    (P : SupportedGroup ℤ X (s : Set X) k →ₗ[ℤ] ℤ) (z : X → ℤ)
    (localValue : ∀ i ∈ s, ∀ b : SupportedGroup ℤ X (s : Set X) k,
      (∀ j (hj : j ∈ (s : Set X)), restrictPoint ℤ hj k b =
        if j = i then restrictPoint ℤ hj k a else 0) → P b = z i) :
    P a = ∑ i ∈ s, z i := by
  let t : ∀ j : X, LocalGroup ℤ X j k :=
    fun j => if hj : j ∈ (s : Set X) then restrictPoint ℤ hj k a else 0
  have ht (j) (hj : j ∈ (s : Set X)) : t j = restrictPoint ℤ hj k a := dite_eq_left hj
  have ex (i : X) := (finite_gluing k s.finite_toSet
    (fun j => if j = i then t j else 0)).exists
  choose b hb using ex
  have dec : a = ∑ i ∈ s, b i := by
    apply (finite_gluing k s.finite_toSet t).unique
    · exact fun j hj => (ht j hj).symm
    · intro j hj
      rw [map_sum,Finset.sum_eq_single_of_mem j (show j ∈ s from hj)]
      · simp [hb]
      · intro i _ hi
        rw [hb,ite_eq_right (Ne.symm hi)]
  rw [dec,map_sum]
  refine Finset.sum_congr rfl fun i hi => localValue i hi _ ?_
  intro j hj
  rw [hb,ht j hj]

theorem away_zero {K : Set X} {j : X} (hj : j ∈ K)
    {B : P202Specs.RelativeSingularChains.Pair.{0}} (a : B ⟶ supportedPair X K)
    (ha : ∀ v, a.map v ≠ j) (k : ℕ) (w : relativeHomology ℤ ℤ B k) :
    restrictPoint ℤ hj k ((relativeHomologyFunctor ℤ ℤ k).map a w) = 0 := by
  let F := relativeHomologyFunctor ℤ ℤ k
  let l : B ⟶ supportedPair B.space ∅ := ⟨𝟙 _,fun _ _ h => h.elim⟩
  let r : supportedPair B.space ∅ ⟶ localPair X j := ⟨a.map,fun v _ => ha v⟩
  have e : a ≫ pointMap hj = l ≫ r := rfl
  have z : F.map l w = 0 :=
    (ModuleCat.isZero_iff_subsingleton.mp (emptySupport_isZero ℤ k)).elim _ _
  change F.map (pointMap hj) (F.map a w) = 0
  rw [← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,e,
    CategoryTheory.Functor.map_comp,ModuleCat.comp_apply,z,map_zero]

theorem evaluate_charts [T2Space X] (k : ℕ) (s : Finset X)
    (a : SupportedGroup ℤ X (s : Set X) k)
    (P : SupportedGroup ℤ X (s : Set X) k →ₗ[ℤ] ℤ) (z : X → ℤ)
    (charts : ∀ i (hi : i ∈ (s : Set X)),
      ∃ (B : P202Specs.RelativeSingularChains.Pair.{0}) (r : B ⟶ supportedPair X (s : Set X))
        (w : relativeHomology ℤ ℤ B k),
        (∀ j ∈ s, j ≠ i → ∀ v, r.map v ≠ j) ∧
        (relativeHomologyFunctor ℤ ℤ k).map (r ≫ pointMap hi) w = restrictPoint ℤ hi k a ∧
        P ((relativeHomologyFunctor ℤ ℤ k).map r w) = z i) :
    P a = ∑ i ∈ s, z i := by
  apply finite_localization k s a P z
  intro i hi b hb
  obtain ⟨B,r,w,hr,hw,hP⟩ := charts i hi
  let t : ∀ j : X, LocalGroup ℤ X j k :=
    fun j => if hj : j ∈ (s : Set X) then restrictPoint ℤ hj k b else 0
  have he : b = (relativeHomologyFunctor ℤ ℤ k).map r w := by
    apply (finite_gluing k s.finite_toSet t).unique
    · intro j hj
      dsimp only [t]; rw [dite_eq_left hj]
    · intro j hj
      dsimp only [t]
      rw [dite_eq_left hj,hb]
      split
      · next e =>
          subst j
          rw [CategoryTheory.Functor.map_comp,ModuleCat.comp_apply] at hw
          exact hw
      · next e => exact away_zero hj r (hr j hj e) k w
  exact (congrArg P he).trans hP


def parameter (h : p+q=M.dim) (e : OpenPartialHomeomorph X (E p))
    (l : OpenPartialHomeomorph Y (E q)) (i : X × Y) (v : E M.dim) : X × Y :=
  (e.symm (first h v + e i.1), l.symm (second h v + l i.2))

theorem parameter_patch [T2Space X] [T2Space Y] (h : p+q=M.dim)
    {e : OpenPartialHomeomorph X (E p)} {l : OpenPartialHomeomorph Y (E q)}
    {i : X × Y} (ex : i.1 ∈ e.source) (ly : i.2 ∈ l.source) (s : Finset (X × Y)) :
    ∃ V ∈ 𝓝 (0 : E M.dim), ∀ U : ChartSignSpec.Patch (E M.dim), U.carrier ⊆ V →
      ∃ r : U.cut.excised ⟶ supportedPair (X × Y) (s : Set (X × Y)),
        (∀ v, r.map v = parameter h e l i v.val) ∧
        ∀ j ∈ s, j ≠ i → ∀ v, r.map v ≠ j := by
  let A := fun v => first h v + e i.1
  let B := fun v => second h v + l i.2
  have ca : Continuous A := (first h).continuous.add continuous_const
  have cb : Continuous B := (second h).continuous.add continuous_const
  have ha : A 0 ∈ e.target := by simpa [A] using e.map_source ex
  have hb : B 0 ∈ l.target := by simpa [B] using l.map_source ly
  have cp : ContinuousAt (parameter h e l i) 0 :=
    ((e.symm.continuousAt ha).comp ca.continuousAt).prodMk
      ((l.symm.continuousAt hb).comp cb.continuousAt)
  let T := ((s : Set (X × Y)) \ {i})ᶜ
  have ht : T ∈ 𝓝 (parameter h e l i 0) := by
    apply (s.finite_toSet.sdiff (t := {i})).isClosed.isOpen_compl.mem_nhds
    simp [parameter,e.left_inv ex,l.left_inv ly]
  refine ⟨{v | A v ∈ e.target ∧ B v ∈ l.target ∧ parameter h e l i v ∈ T},
    Filter.inter_mem (ca.continuousAt (e.open_target.mem_nhds ha))
      (Filter.inter_mem (cb.continuousAt (l.open_target.mem_nhds hb)) (cp ht)),?_⟩
  intro U sub
  have mem (v : U.cut.excised.space) : A v.val ∈ e.target ∧ B v.val ∈ l.target ∧
      parameter h e l i v.val ∈ T := sub (not_not.mp v.property)
  have cont : Continuous (fun v : U.cut.excised.space => parameter h e l i v.val) :=
    (e.continuousOn_symm.comp_continuous (ca.comp continuous_subtype_val)
      (fun v => (mem v).1)).prodMk
    (l.continuousOn_symm.comp_continuous (cb.comp continuous_subtype_val)
      (fun v => (mem v).2.1))
  refine ⟨⟨TopCat.ofHom ⟨_,cont⟩,?_⟩,fun _ => rfl,?_⟩
  · intro v hv hs
    change parameter h e l i v.val ∈ s at hs
    have eq : parameter h e l i v.val = i := by
      by_contra ne
      exact (mem v).2.2 ⟨hs,ne⟩
    have ea := congrArg (fun t => e (Prod.fst t)) eq
    have eb := congrArg (fun t => l (Prod.snd t)) eq
    change e (e.symm (A v.val)) = _ at ea
    change l (l.symm (B v.val)) = _ at eb
    rw [e.right_inv (mem v).1] at ea
    rw [l.right_inv (mem v).2.1] at eb
    have a : first h v.val = 0 := add_right_cancel (ea.trans (zero_add _).symm)
    have b' : second h v.val = 0 := add_right_cancel (eb.trans (zero_add _).symm)
    apply hv
    change v.val = (0 : E M.dim)
    funext j
    obtain ⟨j,rfl⟩ := (order h).surjective j
    cases j with
    | inl j => exact congrFun a j
    | inr j => exact congrFun b' j
  · intro j hj ne v eq
    subst j
    exact (mem v).2.2 ⟨hj,ne⟩


/-- Product normalization asks only for the local homology class of the
parameter chain. It involves neither the ambient maps nor the diagonal. -/
def ProductValues (h : p+q=M.dim) (s : Finset (X × Y)) (c : Cn X p) (d : Cn Y q)
    (a : SupportedGroup ℤ (X × Y) (s : Set (X × Y)) M.dim) : Prop :=
  ∀ i (hi : i ∈ (s : Set (X × Y))) e l m n, Weight c i.1 e m → Weight d i.2 l n →
    ∀ (U : ChartSignSpec.Patch (E M.dim))
      (r : U.cut.excised ⟶ supportedPair (X × Y) (s : Set (X × Y))),
      (∀ v, r.map v = parameter h e l i v.val) →
      ∀ u, LinearSignSpec.Oriented ℤ (coords M.dim) 1 u →
      ∀ w, (relativeHomologyFunctor ℤ ℤ M.dim).map U.cut.inclusion w = (m*n) • u →
        (relativeHomologyFunctor ℤ ℤ M.dim).map (r ≫ pointMap hi) w =
          restrictPoint ℤ hi M.dim a

/-- Local pullback formula for the diagonal functional, independent of
parameter chains, derivatives, multiplicities, and transversality. -/
def NormalValues (h : p+q=M.dim) (o : GEO12.Orientation M) (s : Finset (X × Y))
    (f : C(X,Total b)) (g : C(Y,Total b))
    (P : SupportedGroup ℤ (X × Y) (s : Set (X × Y)) M.dim →ₗ[ℤ] ℤ) : Prop :=
  ∀ i ∈ s, ∀ (e : OpenPartialHomeomorph X (E p)) (l : OpenPartialHomeomorph Y (E q)),
    i.1 ∈ e.source → i.2 ∈ l.source →
    ∃ V ∈ 𝓝 (0 : E M.dim),
    ∃ Q : LocalGroup ℤ (E M.dim) 0 M.dim →ₗ[ℤ] ℤ,
      (∀ u, LinearSignSpec.Oriented ℤ (coords M.dim) 1 u →
        Q u = chartSign o (down (f i.1)) * (-1)^q) ∧
      ∀ (U : ChartSignSpec.Patch (E M.dim)), U.carrier ⊆ V →
      ∀ (r : U.cut.excised ⟶ supportedPair (X × Y) (s : Set (X × Y)))
        (D : U.cut.excised ⟶ localPair (E M.dim) 0),
        (∀ v, r.map v = parameter h e l i v.val) →
        (∀ v, D.map v = difference h (chartMap f i.1 e) (chartMap g i.2 l)
          (e i.1) (l i.2) v.val) →
        ∀ w, P ((relativeHomologyFunctor ℤ ℤ M.dim).map r w) =
          Q ((relativeHomologyFunctor ℤ ℤ M.dim).map D w)

theorem count_of_local_values [T2Space X] [T2Space Y]
    {h : p+q=M.dim} {o : GEO12.Orientation M}
    {f : C(X,Total b)} {g : C(Y,Total b)} {c : Cn X p} {d : Cn Y q}
    {s : Finset (X × Y)} {z : X × Y → ℤ}
    (hs : ∀ i, i ∈ s ↔ f i.1 = g i.2)
    (hits : ∀ i ∈ s, Hit h o f g c d i.1 i.2 (z i))
    {a : SupportedGroup ℤ (X × Y) (s : Set (X × Y)) M.dim}
    {P : SupportedGroup ℤ (X × Y) (s : Set (X × Y)) M.dim →ₗ[ℤ] ℤ}
    (prod : ProductValues h s c d a) (norm : NormalValues h o s f g P) :
    P a = ∑ i ∈ s, z i := by
  apply evaluate_charts
  intro i hi
  obtain ⟨e,l,m,n,we,wl,small,deg⟩ := hit_degree ((hs i).mp hi) (hits i hi)
  obtain ⟨V,hV,Q,hQ,hpull⟩ := norm i hi e l we.choose wl.choose
  obtain ⟨W,hW,param⟩ := parameter_patch h (i:=i) we.choose wl.choose s
  obtain ⟨U,sub,D,hD⟩ := small (V ∩ W) (Filter.inter_mem hV hW)
  obtain ⟨r,hr,away⟩ := param U (sub.trans Set.inter_subset_right)
  obtain ⟨u,⟨hu,_⟩,_⟩ := DLinearSign.generators ℤ M.dim _ (coords M.dim) 1
  let F := relativeHomologyFunctor ℤ ℤ M.dim
  have iso : IsIso (F.map U.cut.inclusion) := DChartSign.patchIso ℤ U M.dim
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective (F.map U.cut.inclusion)).mp inferInstance
    ((m*n) • u)
  refine ⟨U.cut.excised,r,w,away,prod i hi e l m n we wl U r hr u hu w hw,?_⟩
  rw [hpull U (sub.trans Set.inter_subset_left) r D hr hD w,deg U D hD u hu w hw,
    map_zsmul,hQ u hu,zsmul_eq_mul]
  have sq : ((-1 : ℤ)^q)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; simp
  unfold chartSign
  simp only [Int.cast_id]
  split <;> linear_combination z i * sq


section Products
open DiskProduct P202Specs.SingularChains
open DiskSpec hiding E
open private represents_unique rep_zsmul
  mod_rep mod_cross_left mod_cross_right mod_boundary modBd cross_act from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

variable {k : ℕ}

theorem cross_rep (c : Cn X p) (d : Cn Y q) (hc : cycle c) (hd : cycle d)
    (s : Set (X × Y)) :
    ∃ a : SupportedGroup ℤ (X × Y) s (p+q),
      Represents ℤ (supportedPair (X × Y) s) (cross ℤ c d) a := by
  have hz := P202.EilenbergZilber.shuffle_cycles ℤ (TopCat.of X) (TopCat.of Y)
    p q c d (hc _) (hd _)
  suffices aux : ∀ (P : Pair.{0}) (n : ℕ) (a : Chains ℤ P.space n),
      (complex ℤ ℤ P.space).d n (n-1) a = 0 →
      ∃ u, Represents ℤ P a u from aux _ _ _ hz
  intro P n a h
  suffices z : (ordinary ℤ ℤ P).d n ((n : ℤ)-1) (rel ℤ P a) = 0 from ⟨_,z,rfl⟩
  cases n with
  | zero =>
    have he := (projection (ordinaryFunctor ℤ ℤ) P).comm 0 (-1)
    erw [P202.SingularChains.ordinary_boundary_zero ℤ ℤ P.space (-1), Limits.zero_comp] at he
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he)
      ((ordinaryNonnegativeIso ℤ ℤ P.space 0).inv a)
  | succ n =>
    change boundary ℤ ℤ P.space n a = 0 at h
    rw [show ((n+1 : ℕ) : ℤ)-1 = (n : ℤ) by omega,rel_boundary,h]
    simp [rel]

open SheetVertical (centeredCube chartPatch cubeIn cubeIn_class small_cube weight_cube)

lemma cross_replace {A B : Pair.{0}} {c c' : Chains ℤ A.space p} {d d' : Chains ℤ B.space q}
    (hc : Same ℤ A c c') (hd : Same ℤ B d d')
    {a : relativeHomology ℤ ℤ (prodPair A B) (p+q : ℕ)}
    (ha : Represents ℤ (prodPair A B) (cross ℤ c' d') a) :
    Represents ℤ (prodPair A B) (cross ℤ c d) a := by
  have hl := mod_cross_left ℤ hc (Q := B) (b := d) hd.choose_spec.1.choose
  have hr := mod_cross_right ℤ (P := A) (a := c') hc.choose_spec.2.choose hd
  exact (mod_rep ℤ).mpr (((mod_rep ℤ).mp ha).trans (hl.trans hr).symm)


def localJoin (x : X) (y : Y) :
    prodPair (localPair X x) (localPair Y y) ⟶ localPair (X × Y) (x,y) :=
  ⟨𝟙 _,fun _ h e => h.elim (fun hx => hx (congrArg Prod.fst e))
    (fun hy => hy (congrArg Prod.snd e))⟩

theorem cross_boxes {x : X} {y : Y} {c : Cn X p} {d : Cn Y q} {m n : ℤ}
    (a : cube p ⟶ localPair X x) (b : cube q ⟶ localPair Y y)
    (hc : Same ℤ (localPair X x) c (m • push ℤ a (boxChain ℤ p)))
    (hd : Same ℤ (localPair Y y) d (n • push ℤ b (boxChain ℤ q)))
    (r : cube (p+q) ⟶ localPair (X × Y) (x,y))
    (he : prodMap a b ≫ localJoin x y = joinCube p q ≫ r) :
    Represents ℤ (localPair (X × Y) (x,y)) (cross ℤ c d)
      ((m*n) • (relativeHomologyFunctor ℤ ℤ (p+q : ℕ)).map r (boxClass ℤ (p+q))) := by
  let F := relativeHomologyFunctor ℤ ℤ (p+q : ℕ)
  obtain ⟨w,hw,_⟩ := (ordered ℤ p q).1.1
  obtain ⟨u,hu,hbox⟩ := (ordered ℤ p q).2.1
  have hj : F.map (joinCube p q) w = boxClass ℤ (p+q) :=
    (represents_unique ℤ (represents_push ℤ _ hw) hu rfl).trans
      (represents_unique ℤ hbox (DLinearSign.boxRep ℤ _) rfl)
  have hprod : Represents ℤ (prodPair (localPair X x) (localPair Y y))
      (cross ℤ c d) ((m*n) • F.map (prodMap a b) w) := by
    apply cross_replace hc hd
    have hpush := represents_push ℤ (prodMap a b) hw
    rw [push_cross] at hpush
    have smul (v : Cn X p) (z : Cn Y q) :
        cross ℤ (m • v) (n • z) = (m*n) • cross ℤ v z := by
      unfold cross
      rw [TensorProduct.smul_tmul_smul,map_smul]
    rw [smul]
    exact rep_zsmul ℤ _ hpush
  have hp := represents_push ℤ (localJoin x y) hprod
  have eid : chainMap ℤ ℤ (localJoin x y).map = 𝟙 _ := (chainFunctor ℤ ℤ).map_id _
  unfold push at hp
  rw [eid] at hp
  change Represents ℤ _ (cross ℤ c d) (F.map (localJoin x y) ((m*n) • F.map (prodMap a b) w)) at hp
  rw [map_zsmul,← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,he,
    CategoryTheory.Functor.map_comp,ModuleCat.comp_apply,hj] at hp
  exact hp


def crossChain (h : p+q=k) (c : Cn X p) (d : Cn Y q) : Cn (X × Y) k :=
  h ▸ (cross ℤ c d : Cn (X × Y) (p+q))

lemma crossChain_rep (h : p+q=k) (c : Cn X p) (d : Cn Y q) (hc : cycle c) (hd : cycle d)
    (s : Set (X × Y)) :
    ∃ a : SupportedGroup ℤ (X × Y) s k,
      Represents ℤ (supportedPair (X × Y) s) (crossChain h c d) a := by
  subst k
  exact cross_rep c d hc hd s

theorem cross_cube_rep (h : p+q=k) {x : X} {y : Y} {c : Cn X p} {d : Cn Y q} {m n : ℤ}
    {e : OpenPartialHomeomorph X (E p)} {l : OpenPartialHomeomorph Y (E q)}
    (hc : Weight c x e m) (hd : Weight d y l n)
    {t : ℝ} (ht : 0 < t)
    (small₁ : ∀ v, centeredCube p t v ∈ (chartPatch e hc.choose).carrier)
    (small₂ : ∀ v, centeredCube q t v ∈ (chartPatch l hd.choose).carrier)
    (r : cube k ⟶ localPair (X × Y) (x,y))
    (hr : ∀ v : Cube k, r.map v =
      (e.symm ((fun j => centeredCube k t v (Fin.cast h (Fin.castAdd q j))) + e x),
       l.symm ((fun j => centeredCube k t v (Fin.cast h (Fin.natAdd p j))) + l y))) :
    Represents ℤ (localPair (X × Y) (x,y)) (crossChain h c d)
      ((m*n) • (relativeHomologyFunctor ℤ ℤ k).map r (boxClass ℤ k)) := by
  subst k
  apply cross_boxes _ _ (weight_cube hc ht small₁) (weight_cube hd ht small₂) r
  apply PairMap.ext
  ext z
  change (e.symm (centeredCube p t z.1 + e x),l.symm (centeredCube q t z.2 + l y)) =
    r.map (Fin.append z.1 z.2)
  rw [hr]
  simp [centeredCube]
  exact ⟨rfl,rfl⟩


theorem product_values {h : p+q=M.dim} {s : Finset (X × Y)} {c : Cn X p} {d : Cn Y q}
    {a : SupportedGroup ℤ (X × Y) (s : Set (X × Y)) M.dim}
    (ha : Represents ℤ (supportedPair (X × Y) (s : Set (X × Y))) (crossChain h c d) a) :
    ProductValues h s c d a := by
  intro i hi e l m n hc hd U r hr u hu w hw
  let A := chartPatch e hc.choose
  let B := chartPatch l hd.choose
  obtain ⟨α,hα,smallA⟩ := small_cube A.carrier (A.isOpen.mem_nhds A.origin)
  obtain ⟨β,hβ,smallB⟩ := small_cube B.carrier (B.isOpen.mem_nhds B.origin)
  obtain ⟨γ,hγ,smallU⟩ := small_cube U.carrier (U.isOpen.mem_nhds U.origin)
  let t := min (min α β) γ
  have ht : 0 < t := lt_min (lt_min hα hβ) hγ
  have sa := smallA t ht (le_trans (min_le_left _ _) (min_le_left _ _))
  have sb := smallB t ht (le_trans (min_le_left _ _) (min_le_right _ _))
  have su := smallU t ht (min_le_right _ _)
  let j := cubeIn U ht su
  let F := relativeHomologyFunctor ℤ ℤ M.dim
  have iso : IsIso (F.map U.cut.inclusion) := DChartSign.patchIso ℤ U M.dim
  have ew : w = (m*n) • F.map j (boxClass ℤ M.dim) := by
    apply (ModuleCat.mono_iff_injective (F.map U.cut.inclusion)).mp inferInstance
    have hju : F.map U.cut.inclusion (F.map j (boxClass ℤ M.dim)) = u :=
      cubeIn_class U ht su hu
    rw [hw,map_zsmul,hju]
  have hrep := cross_cube_rep h hc hd ht sa sb (j ≫ r ≫ pointMap hi)
    (fun v => hr (j.map v))
  have ea := represents_push ℤ (pointMap hi) ha
  have eid : chainMap ℤ ℤ (pointMap hi).map = 𝟙 _ := (chainFunctor ℤ ℤ).map_id _
  unfold push at ea
  rw [eid] at ea
  rw [ew,map_zsmul,← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp]
  exact represents_unique ℤ hrep ea rfl


/-- Homologizing the second cycle can use chains anywhere in the total space. -/
theorem cross_homologous (h : p+q=k) {c : Cn X p} (hc : cycle c)
    {d d' : Cn Y q} (hd : homologous d d') :
    homologous (crossChain h c d) (crossChain h c d') := by
  subst k
  obtain ⟨w,hw⟩ := hd
  obtain ⟨z,hz⟩ := P202.EilenbergZilber.shuffle_boundary_right ℤ
    (TopCat.of X) (TopCat.of Y) p q c w (hc _)
  refine ⟨z,?_⟩
  rw [hw,TensorProduct.tmul_sub,map_sub] at hz
  exact hz

theorem rep_homologous {a a' : Cn X k} {K : Set X} {u : SupportedGroup ℤ X K k}
    (ha : Represents ℤ (supportedPair X K) a u) (he : homologous a a') :
    Represents ℤ (supportedPair X K) a' u := by
  obtain ⟨z,hz⟩ := he
  have eq := mod_boundary ℤ (supportedPair X K) k z
  change modBd ℤ (supportedPair X K) k (boundary ℤ ℤ (TopCat.of X) k z) = 0 at eq
  rw [hz,map_sub,sub_eq_zero] at eq
  exact (mod_rep ℤ).mpr (((mod_rep ℤ).mp ha).trans eq)

def intoGraph (f : C(X,Total b)) (g : C(Y,Total b)) {s : Finset (X × Y)}
    (hs : ∀ i, i ∈ s ↔ f i.1 = g i.2) :
    supportedPair (X × Y) (s : Set (X × Y)) ⟶ supportedPair (X × Total b) (graphSet f) :=
  ⟨P202Specs.AlexanderWhitney.productMap (𝟙 (TopCat.of X)) (TopCat.ofHom g),
    fun i hi e => hi ((hs i).mpr e)⟩

theorem push_graph (h : p+q=k) (f : C(X,Total b)) (g : C(Y,Total b)) {s : Finset (X × Y)}
    (hs : ∀ i, i ∈ s ↔ f i.1 = g i.2) (c : Cn X p) (d : Cn Y q) :
    push ℤ (intoGraph f g hs) (crossChain h c d) = crossChain h c (imageChain g d) := by
  subst k
  have eq := cross_act ℤ (𝟙 (TopCat.of X)) (TopCat.ofHom g) c d
  have eid : chainMap ℤ ℤ (𝟙 (TopCat.of X)) = 𝟙 _ := (chainFunctor ℤ ℤ).map_id _
  change _ = cross ℤ ((chainMap ℤ ℤ (𝟙 (TopCat.of X))).f p c) (imageChain g d) at eq
  rw [eid] at eq
  exact eq

def capChain (h : p+q=k) (φ : Cn X p →ₗ[ℤ] ℤ) (v : Cn X k) : Cn X q :=
  TensorProduct.lid ℤ _ (TensorProduct.map φ LinearMap.id
    (LocalSpec.Singular.awPart (TopCat.of X) h v))

theorem graph_cap_rep {h : p+q=M.dim} {f : C(X,Total b)} {g : C(Y,Total b)}
    {s : Finset (X × Y)} (hs : ∀ i, i ∈ s ↔ f i.1 = g i.2)
    {c : Cn X p} {d : Cn Y q} (hc : cycle c)
    {a : SupportedGroup ℤ (X × Y) (s : Set (X × Y)) M.dim}
    (ha : Represents ℤ (supportedPair (X × Y) (s : Set (X × Y))) (crossChain h c d) a)
    {φ : Cn (Total b) p →ₗ[ℤ] ℤ} {v : Cn (Total b) M.dim}
    (hd : homologous (imageChain g d) (capChain h φ v)) :
    Represents ℤ (supportedPair (X × Total b) (graphSet f)) (crossChain h c (capChain h φ v))
      ((relativeHomologyFunctor ℤ ℤ M.dim).map (intoGraph f g hs) a) := by
  have hu := represents_push ℤ (intoGraph f g hs) ha
  rw [push_graph] at hu
  exact rep_homologous hu (cross_homologous h hc hd)

def graphPull (q : ℕ) (f : C(X,Total b)) (g : C(Y,Total b)) {s : Finset (X × Y)}
    (hs : ∀ i, i ∈ s ↔ f i.1 = g i.2) (θ : GraphGroup f →ₗ[ℤ] ℤ) :
    SupportedGroup ℤ (X × Y) (s : Set (X × Y)) M.dim →ₗ[ℤ] ℤ :=
  (-1 : ℤ)^q • θ.comp ((relativeHomologyFunctor ℤ ℤ M.dim).map (intoGraph f g hs)).hom

theorem graph_normal (h : p+q=M.dim) {o : GEO12.Orientation M} {f : C(X,Total b)}
    {g : C(Y,Total b)} {s : Finset (X × Y)}
    (hs : ∀ i, i ∈ s ↔ f i.1 = g i.2) {θ : GraphGroup f →ₗ[ℤ] ℤ}
    (ho : GraphOrientation o f θ) :
    NormalValues h o s f g (graphPull q f g hs θ) := by
  intro i hi e l ex ly
  have eq := (hs i).mp hi
  obtain ⟨W,hW,Q,hQ,pull⟩ := ho i.1
  let A := fun v => first h v + e i.1
  let B := fun v => second h v + l i.2
  have ca : Continuous A := (first h).continuous.add continuous_const
  have cb : Continuous B := (second h).continuous.add continuous_const
  have ha : A 0 ∈ e.target := by simpa [A] using e.map_source ex
  have hb : B 0 ∈ l.target := by simpa [B] using l.map_source ly
  let L : E M.dim → X × Total b := fun v => (e.symm (A v),g (l.symm (B v)))
  have cl : ContinuousAt L 0 := ((e.symm.continuousAt ha).comp ca.continuousAt).prodMk
    (g.continuous.continuousAt.comp ((l.symm.continuousAt hb).comp cb.continuousAt))
  have hl : L 0 = (i.1,f i.1) := by simp [L,A,B,e.left_inv ex,l.left_inv ly,eq]
  refine ⟨L ⁻¹' W,cl (hl.symm ▸ hW),(-1 : ℤ)^q • Q,?_,?_⟩
  · intro u hu
    rw [LinearMap.smul_apply,hQ u hu,zsmul_eq_mul,Int.cast_id,mul_comm]
  intro U sub r D hr hD w
  have mem (v : U.cut.excised.space) : (r ≫ intoGraph f g hs).map v ∈ W := by
    change (intoGraph f g hs).map (r.map v) ∈ W
    rw [hr]
    exact sub (not_not.mp v.property)
  have dif (v : U.cut.excised.space) :
      D.map v = extChartAt M.model (down (f i.1)) (down (f ((r ≫ intoGraph f g hs).map v).1)) -
        extChartAt M.model (down (f i.1)) (down ((r ≫ intoGraph f g hs).map v).2) := by
    change D.map v = extChartAt M.model (down (f i.1)) (down (f (r.map v).1)) -
        extChartAt M.model (down (f i.1)) (down (g (r.map v).2))
    rw [hD,hr]
    unfold difference chartMap
    rw [eq]
    rfl
  have hp := pull _ _ D mem dif w
  rw [CategoryTheory.Functor.map_comp,ModuleCat.comp_apply] at hp
  exact congrArg (fun t : ℤ => (-1 : ℤ)^q • t) hp


/-- Graph comparison, independent of the second parameter space.
The sign converts the first-minus-second normal coordinate to the ordering
of the two factors in the shuffle product. -/
def GraphComparison (h : p+q=M.dim) (o : GEO12.Orientation M) (f : C(X,Total b)) : Prop :=
  ∃ θ : GraphGroup f →ₗ[ℤ] ℤ, GraphOrientation o f θ ∧
    ∀ (c : Cn X p), cycle c →
    ∀ (K : Set (Total b)), IsCompact K → K ⊆ interiorLift b →
    ∀ (φ : Cn (Total b) p →ₗ[ℤ] ℤ),
      (∀ w, φ (boundary ℤ ℤ (TopCat.of (Total b)) p w) = 0) →
      (∀ σ, Set.range (simplexEquiv (TopCat.of (Total b)) p σ) ⊆ Kᶜ →
        φ (Finsupp.single σ 1) = 0) →
    ∀ (v : Cn (Total b) M.dim),
      (∃ u, Represents ℤ (supportedPair (Total b) K) v u) →
      (∀ x ∈ K, localFund o v x) →
    ∀ a : GraphGroup f, Represents ℤ (supportedPair (X × Total b) (graphSet f))
      (crossChain h c (capChain h φ v)) a →
      (-1 : ℤ)^q • θ a = φ (imageChain f c)

theorem evaluate_of_graph
    (comparison : ∀ (M : Space) [ConnectedSpace M] (b : M) (o : GEO12.Orientation M)
      (p q : ℕ) (h : p+q=M.dim) (X : Type) [TopologicalSpace X] [T2Space X]
      [CompactSpace X] (f : C(X,Total b)), Set.range f ⊆ interiorLift b →
      GraphComparison h o f) : IntersectionSheetsSpec.evaluate := by
  intro M _ b o p q h X Y _ _ _ _ _ _ f g c d hc hd hf _ s z hs hits φ dual
  obtain ⟨θ,ho,ev⟩ := comparison M b o p q h X f hf
  obtain ⟨a,ha⟩ := crossChain_rep h c d hc hd (s : Set (X × Y))
  have count := count_of_local_values hs hits (product_values ha) (graph_normal h hs ho)
  obtain ⟨K,hK,hi,hφ,hσ,v,hv,hlocal,hom⟩ := dual
  have hg := graph_cap_rep hs hc ha (φ:=φ) (v:=v) hom
  exact (ev c hc K hK hi φ hφ hσ v hv hlocal _ hg).symm.trans count


open LocalSpec.Singular

theorem slant_apply (h : p+q=k) (τ : Cn (X × Y) k →ₗ[ℤ] ℤ) (c : Cn X p) (d : Cn Y q) :
    slant h τ c d = τ (crossChain h c d) := by
  subst k
  rfl

/-- Pairing the transfer with the front cochain gives the signed graph
evaluation on the shuffle of the first cycle with the cap representative. -/
theorem transfer_eval (h : p+q=k) (τ : Cn (X × Y) k →ₗ[ℤ] ℤ) (v : Cn Y k)
    (c : Cn X p) (φ : Cn Y p →ₗ[ℤ] ℤ) :
    φ (transfer h τ v c) = (-1 : ℤ)^q • τ (crossChain h c (capChain h φ v)) := by
  rw [transfer,map_zsmul,← slant_apply]
  congr 1
  unfold capChain
  induction awPart (TopCat.of Y) h v using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    rw [SheetTransfer.backEval_pure,TensorProduct.map_tmul,LinearMap.id_apply,TensorProduct.lid_tmul,
      map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]
    simp [mul_comm]

open private decompose from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

theorem supported_evaluation {K : Set X} {φ : Cn X p →ₗ[ℤ] ℤ}
    (closed : ∀ w, φ (boundary ℤ ℤ (TopCat.of X) p w) = 0)
    (supp : ∀ σ, Set.range (simplexEquiv (TopCat.of X) p σ) ⊆ Kᶜ →
      φ (Finsupp.single σ 1) = 0)
    {a b : Cn X p} (same : Same ℤ (supportedPair X K) a b) :
    φ a = φ b := by
  let P := supportedPair X K
  have van (z : Chains ℤ P.sub p) :
      φ (((chainMap ℤ ℤ P.inclusion).f p).hom z) = 0 := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | single σ n =>
      rw [P202.SingularChains.chainMap_single,← Finsupp.smul_single_one _ n,map_zsmul]
      suffices h : Set.range (simplexEquiv P.space p
          ((TopCat.toSSet.map P.inclusion).app (Opposite.op (SimplexCategory.mk p)) σ)) ⊆ Kᶜ by
        rw [supp _ h,smul_zero]
      rw [P202.SingularChains.simplexEquiv_postcomp]
      rintro _ ⟨x,rfl⟩
      exact (simplexEquiv P.sub p σ x).property
  obtain ⟨z,w,⟨u,rfl⟩,eq⟩ := decompose ℤ same
  apply sub_eq_zero.mp
  rw [← map_sub,eq,map_add]
  exact (congrArg₂ (· + ·) (closed z) (van u)).trans (zero_add _)

/-- A relative chain transfer equal to the map on supported homology
suffices for the cap comparison. -/
theorem graph_of_transfer {h : p+q=M.dim} {o : GEO12.Orientation M}
    {f : C(X,Total b)} {θ : GraphGroup f →ₗ[ℤ] ℤ}
    (ho : GraphOrientation o f θ)
    (lift : ∀ (c : Cn X p), cycle c →
      ∀ K : Set (Total b), IsCompact K → K ⊆ interiorLift b →
      ∀ v : Cn (Total b) M.dim, (∃ u, Represents ℤ (supportedPair (Total b) K) v u) →
      (∀ x ∈ K, localFund o v x) →
      ∃ τ : Cn (X × Total b) M.dim →ₗ[ℤ] ℤ,
        (∀ z u, Represents ℤ (supportedPair (X × Total b) (graphSet f)) z u → τ z = θ u) ∧
        Same ℤ (supportedPair (Total b) K) (transfer h τ v c) (imageChain f c)) :
    GraphComparison h o f := by
  refine ⟨θ,ho,?_⟩
  intro c hc K hK hi φ closed supp v hv localV a ha
  obtain ⟨τ,pair,same⟩ := lift c hc K hK hi v hv localV
  have he := supported_evaluation closed supp same
  rw [transfer_eval,pair _ a ha] at he
  exact he

attribute [local instance 2000] Submodule.module

/-- Integral homology functionals lift to cochains, since the image of
the boundary is free over the integers. -/
theorem split_homology (C : ChainComplex (ModuleCat.{0} ℤ) ℤ) (n : ℤ)
    [Module.Free ℤ (C.X (n-1))] :
    ∃ r : C.opcycles n ⟶ C.homology n, C.homologyι n ≫ r = 𝟙 _ := by
  let d := (C.fromOpcycles n (n-1)).hom
  let : Module.Free ℤ d.range := P103.Ch11.ArbitraryRankPIDSubmodules.free_submodule ℤ (C.X (n-1)) d.range
  obtain ⟨s,hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  let proj : C.opcycles n ⟶ C.opcycles n :=
    ModuleCat.ofHom (LinearMap.id - s.comp d.rangeRestrict)
  have hp (x : C.opcycles n) : proj x = x - s (d.rangeRestrict x) := rfl
  have hz : proj ≫ C.fromOpcycles n (n-1) = 0 := by
    ext x
    change d (proj x) = 0
    rw [hp,map_sub,sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict x)).symm
  obtain ⟨r,hr⟩ := Limits.KernelFork.IsLimit.lift'
    (C.homologyIsKernel n (n-1) (by simp)) proj hz
  change r ≫ C.homologyι n = proj at hr
  refine ⟨r,?_⟩
  rw [← cancel_mono (C.homologyι n),Category.assoc,hr,Category.id_comp]
  ext x
  have dx : d.rangeRestrict (C.homologyι n x) = 0 := by
    apply Subtype.ext
    change C.fromOpcycles n (n-1) (C.homologyι n x) = 0
    rw [← ModuleCat.comp_apply,HomologicalComplex.homologyι_comp_fromOpcycles]
    rfl
  rw [ModuleCat.comp_apply,hp,dx,map_zero,sub_zero]

open private mod_support from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

theorem lift_functional (P : Pair.{0}) (n : ℕ)
    (θ : relativeHomology ℤ ℤ P n →ₗ[ℤ] ℤ) :
    ∃ τ : Chains ℤ P.space n →ₗ[ℤ] ℤ,
      (∀ z u, Represents ℤ P z u → τ z = θ u) ∧
      (∀ z, τ (boundary ℤ ℤ P.space n z) = 0) ∧
      (∀ z, τ (((chainMap ℤ ℤ P.inclusion).f n).hom z) = 0) := by
  let C := ordinary ℤ ℤ P
  let : Module.Free ℤ (C.X ((n : ℤ)-1)) :=
    P202.CohomologyExcisionMV.relative_ordinary_free ℤ P _
  obtain ⟨r,hr⟩ := split_homology C n
  refine ⟨θ.comp (r.hom.comp (modBd ℤ P n)),?_,?_,?_⟩
  · intro z u hu
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← (mod_rep ℤ).mp hu]
    change θ (r (C.homologyι n u)) = _
    rw [← ModuleCat.comp_apply,hr]
    rfl
  · intro z
    rw [LinearMap.comp_apply,LinearMap.comp_apply,mod_boundary,map_zero,map_zero]
  · intro z
    have eq := mod_support ℤ P (a:=((chainMap ℤ ℤ P.inclusion).f n).hom z) ⟨z,rfl⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,eq,map_zero,map_zero]

end Products
end IndexGeometry.TOP08.IntersectionSheets
end
noncomputable section
namespace IndexGeometry.TOP08.IntersectionSheets.Graph
open CategoryTheory CategoryTheory.Limits P202Specs.RelativeSingularChains
open P202Specs.CohomologyPairs P202Specs.LocalOrientation P202Specs.MayerVietoris
open P202.ThomClass P202Specs.ThomClass
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

abbrev H (B : Pair.{0}) (j : ℤ) := relativeCohomology ℤ ℤ B j

abbrev pull {A B : Pair.{0}} (j : ℤ) (a : A ⟶ B) :=
  (relativeCohomologyFunctor ℤ ℤ j).map a.op

theorem pull_comp {A B C : Pair.{0}} (j : ℤ) (a : A ⟶ B) (b : B ⟶ C) (c : H C j) :
    pull j a (pull j b c) = pull j (a ≫ b) c := by
  rw [← ModuleCat.comp_apply, pull, pull, ← CategoryTheory.Functor.map_comp]
  rfl

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def spacePair (f : C(X,Y)) := supportedPair (X × Y) {z | f z.1 = z.2}

def region (f : C(X,Y)) (U : Set X) : Set (spacePair f).space :=
  {z | z.1 ∈ U}

abbrev graphRegionPair (f : C(X,Y)) (U : Set X) := piece (spacePair f) (region f U)

def fiber (f : C(X,Y)) {U : Set X} (x : X) (hx : x ∈ U) :
    localPair Y (f x) ⟶ graphRegionPair f U :=
  ⟨TopCat.ofHom ⟨fun y => ⟨(x,y),hx⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩,
    fun _ h e => h (Eq.symm e)⟩

def HasValues (f : C(X,Y)) (j : ℤ) (α : ∀ x, H (localPair Y (f x)) j)
    (U : Set X) (c : H (graphRegionPair f U) j) : Prop :=
  ∀ x (hx : x ∈ U), pull j (fiber f x hx) c = α x

def Detected (f : C(X,Y)) (j : ℤ) (U : Set X) : Prop :=
  IsZero (H (graphRegionPair f U) (j-1)) ∧
  ∀ c d : H (graphRegionPair f U) j,
    (∀ x (hx : x ∈ U), pull j (fiber f x hx) c = pull j (fiber f x hx) d) → c = d

def Good (f : C(X,Y)) (j : ℤ) (α : ∀ x, H (localPair Y (f x)) j) (U : Set X) : Prop :=
  IsOpen U ∧ (∃ c, HasValues f j α U c) ∧
  ∀ V : Set X, IsOpen V → V ⊆ U → Detected f j V

def res {f : C(X,Y)} {U V : Set X} (h : U ⊆ V) : graphRegionPair f U ⟶ graphRegionPair f V :=
  pieceMono (spacePair f) (show region f U ⊆ region f V from fun _ hx => h hx)

lemma fiber_res {f : C(X,Y)} {U V : Set X} (h : U ⊆ V) (j : ℤ)
    (c : H (graphRegionPair f V) j) (x : X) (hx : x ∈ U) :
    pull j (fiber f x hx) (pull j (res h) c) = pull j (fiber f x (h hx)) c := by
  have e : fiber f x hx ≫ res h = fiber f x (h hx) := PairMap.ext _ _ rfl
  rw [pull_comp,e]

lemma union_values {f : C(X,Y)} {j : ℤ} {α : ∀ x, H (localPair Y (f x)) j}
    {U V : Set X} (hU : IsOpen U) (hV : Good f j α V)
    (hu : ∃ c, HasValues f j α U c) : ∃ c, HasValues f j α (U ∪ V) c := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨hv,⟨b,hb⟩,hd⟩ := hV
  obtain ⟨zero,ext⟩ := hd (U ∩ V) (hU.inter hv) Set.inter_subset_right
  have ou : IsOpen (region f U) := hU.preimage continuous_fst
  have ov : IsOpen (region f V) := hv.preimage continuous_fst
  have he : pull j (res (show U ∩ V ⊆ U from Set.inter_subset_left)) a =
      pull j (res (show U ∩ V ⊆ V from Set.inter_subset_right)) b := by
    apply ext
    intro x hx
    rw [fiber_res,fiber_res,ha,hb]
  obtain ⟨c,⟨hc,hc'⟩,_⟩ := relative_openUnion_glue_unique ℤ ℤ (spacePair f) ou ov j zero a b he
  change H (graphRegionPair f (U ∪ V)) j at c
  change pull j (res (show U ⊆ U ∪ V from Set.subset_union_left)) c = a at hc
  change pull j (res (show V ⊆ U ∪ V from Set.subset_union_right)) c = b at hc'
  refine ⟨c,?_⟩
  intro x hx
  rcases hx with h|h
  · exact (fiber_res Set.subset_union_left j c x h).symm.trans
      ((congrArg (fun z => pull j (fiber f x h) z) hc).trans (ha x h))
  · exact (fiber_res Set.subset_union_right j c x h).symm.trans
      ((congrArg (fun z => pull j (fiber f x h) z) hc').trans (hb x h))

def slice (f : C(X,Y)) (x : X) : localPair Y (f x) ⟶ spacePair f :=
  ⟨TopCat.ofHom (SheetVertical.slice x), fun _ h e => h (Eq.symm e)⟩

lemma glue [CompactSpace X] {f : C(X,Y)} {j : ℤ} {α : ∀ x, H (localPair Y (f x)) j}
    (h : ∀ x : X, ∃ U, x ∈ U ∧ Good f j α U) :
    ∃ c : H (spacePair f) j, ∀ x, pull j (slice f x) c = α x := by
  choose U mem good using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun x => (good x).1)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,mem x⟩)
  have aux (t : Finset X) : ∃ c, HasValues f j α (⋃ x ∈ t, U x) c := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨0,?_⟩
      intro x hx
      simp at hx
    | @insert x t hx ih =>
      rw [Finset.set_biUnion_insert,Set.union_comm]
      exact union_values (isOpen_biUnion (fun y _ => (good y).1)) (good x) ih
  have hu : (⋃ x ∈ s, U x) = Set.univ := Set.eq_univ_of_univ_subset hs
  specialize aux s
  rw [hu] at aux
  obtain ⟨c,hc⟩ := aux
  let i : spacePair f ⟶ graphRegionPair f Set.univ :=
    ⟨TopCat.ofHom ⟨fun z => ⟨z,Set.mem_univ _⟩,continuous_id.subtype_mk _⟩,fun _ h => h⟩
  refine ⟨pull j i c,fun x => ?_⟩
  rw [pull_comp]
  exact hc x (Set.mem_univ _)

lemma excise {A B : Pair.{0}} (a : A ⟶ B) (op : IsOpen B.subspace)
    (emb : Topology.IsOpenEmbedding a.map) (cover : B.subspaceᶜ ⊆ Set.range a.map)
    (reflect : ∀ x, a.map x ∈ B.subspace → x ∈ A.subspace) (j : ℤ) :
    IsIso (pull j a) := by
  let e := pairIsoOfHomeomorph A (openPair B (Set.range a.map))
    emb.isEmbedding.toHomeomorph (fun x => ⟨fun hx => a.mapsTo hx,reflect x⟩)
  have he : a = e.hom ≫ openPairInclusion B (Set.range a.map) := PairMap.ext _ _ rfl
  have := openPairInclusion_isIso B op _ emb.isOpen_range cover ℤ j
  rw [he,pull,op_comp,CategoryTheory.Functor.map_comp]
  infer_instance

abbrev V (n : ℕ) := Fin n → ℝ
abbrev model (n : ℕ) := modelPair.{0} n
abbrev bundle (U : Set X) (n : ℕ) := secondProductPair (TopCat.of U) (model n)

lemma bundle_ext (U : Set X) (n : ℕ) (c d : H (bundle U n) n)
    (h : ∀ x : U, pull n (secondProductFiberInclusion (TopCat.of U) (model n) x) c =
      pull n (secondProductFiberInclusion (TopCat.of U) (model n) x) d) : c = d := by
  cases n with
  | succ k => exact secondProduct_model_cohomology_ext ℤ (TopCat.of U) k ℤ c d h
  | zero =>
    apply relativeCohomology_zero_ext ℤ ℤ (bundle U 0) c d
    intro x
    have e := congrArg (fun a => pull ((0 : ℕ) : ℤ) (pointToPair (model 0) x.2) a) (h x.1)
    dsimp only at e
    erw [pull_comp,pull_comp] at e
    exact e

lemma bundle_below (U : Set X) (n : ℕ) : IsZero (H (bundle U n) ((n : ℤ)-1)) := by
  cases n with
  | zero => exact ((P202.CohomologyPairs.negative ℤ ℤ).2 _ (-1) (by decide)).2
  | succ k => exact secondProduct_model_cohomology_below ℤ (TopCat.of U) k ℤ _ (by omega)

def prodRegion (U : Set X) (Y : Type) [TopologicalSpace Y] :
    U × Y ≃ₜ {z : X × Y | z.1 ∈ U} where
  toFun z := ⟨(z.1.val,z.2),z.1.property⟩
  invFun z := (⟨z.val.1,z.property⟩,z.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def shear {n : ℕ} (g : C(X,V n)) : X × V n ≃ₜ X × ULift.{0} (V n) where
  toFun z := (z.1,⟨g z.1 - z.2⟩)
  invFun z := (z.1,g z.1 - z.2.down)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.prodMk (Homeomorph.ulift.symm.continuous.comp
    ((g.continuous.comp continuous_fst).sub continuous_snd))
  continuous_invFun := continuous_fst.prodMk ((g.continuous.comp continuous_fst).sub
    (Homeomorph.ulift.continuous.comp continuous_snd))

variable {n : ℕ} (f : C(X,Y)) (e : OpenPartialHomeomorph Y (V n)) (U : Set X)

def patch : Pair.{0} := ⟨TopCat.of (U × e.source), {z | f z.1.val ≠ z.2.val}⟩

def sourceIn : patch f e U ⟶ graphRegionPair f U where
  map := TopCat.ofHom ⟨fun z => ⟨(z.1.val,z.2.val),z.1.property⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  mapsTo := fun _ h => h

variable (h : ∀ x ∈ U, f x ∈ e.source)

include h in
lemma source_iso [T2Space Y] (j : ℤ) : IsIso (pull j (sourceIn f e U)) := by
  apply excise
  · exact (isOpen_ne_fun (f.continuous.comp continuous_fst) continuous_snd).preimage
      continuous_subtype_val
  · exact (prodRegion U Y).isOpenEmbedding.comp
      (Topology.IsOpenEmbedding.id.prodMap e.open_source.isOpenEmbedding_subtypeVal)
  · intro z hz
    have hz' : f z.val.1 = z.val.2 := not_not.mp hz
    exact ⟨(⟨z.val.1,z.property⟩,⟨z.val.2,hz' ▸ h z.val.1 z.property⟩),rfl⟩
  · exact fun _ hx => hx

def centerMap (h : ∀ x ∈ U, f x ∈ e.source) : C(U,V n) :=
  ⟨fun x => e (f x.val),e.continuousOn.comp_continuous
    (f.continuous.comp continuous_subtype_val) (fun x => h _ x.property)⟩

def modelIn (h : ∀ x ∈ U, f x ∈ e.source) : patch f e U ⟶ bundle U n where
  map := TopCat.ofHom ⟨fun z => (z.1,⟨e (f z.1.val) - e z.2.val⟩),
    (shear (centerMap f e U h)).continuous.comp
      (continuous_id.prodMap e.isOpenEmbedding_restrict.continuous)⟩
  mapsTo := fun z hz he => hz (e.injOn (h _ z.1.property) z.2.property (sub_eq_zero.mp he))

lemma model_iso (j : ℤ) : IsIso (pull j (modelIn f e U h)) := by
  apply excise
  · exact isOpen_ne_fun (Homeomorph.ulift.continuous.comp continuous_snd) continuous_const
  · exact (shear (centerMap f e U h)).isOpenEmbedding.comp
      (Topology.IsOpenEmbedding.id.prodMap e.isOpenEmbedding_restrict)
  · intro z hz
    have hz' : z.2.down = 0 := not_not.mp hz
    refine ⟨(z.1,⟨f z.1.val,h _ z.1.property⟩),Prod.ext rfl ?_⟩
    apply ULift.ext
    exact (sub_self _).trans hz'.symm
  · intro z hz he
    exact hz (sub_eq_zero.mpr (congrArg e he))

def fiberDomain (e : OpenPartialHomeomorph Y (V n)) {y : Y} (hy : y ∈ e.source) :=
  localPair e.source ⟨y,hy⟩

def fiberIn (e : OpenPartialHomeomorph Y (V n)) {y : Y} (hy : y ∈ e.source) :
    fiberDomain e hy ⟶ localPair Y y :=
  SheetVertical.chartInclude e hy

lemma fiber_iso [T2Space Y] {y : Y} (hy : y ∈ e.source) (j : ℤ) :
    IsIso (pull j (fiberIn e hy)) := by
  apply excise
  · exact isOpen_ne_fun continuous_id continuous_const
  · exact e.open_source.isOpenEmbedding_subtypeVal
  · intro z hz
    have he : z = y := not_not.mp hz
    subst z
    exact ⟨⟨y,hy⟩,rfl⟩
  · exact fun _ h he => h (congrArg Subtype.val he)

def fiberCoord (e : OpenPartialHomeomorph Y (V n)) {y : Y} (hy : y ∈ e.source) :
    fiberDomain e hy ⟶ model n :=
  ⟨TopCat.ofHom ⟨fun z => ⟨e y - e z.val⟩, Homeomorph.ulift.symm.continuous.comp
    (continuous_const.sub e.isOpenEmbedding_restrict.continuous)⟩,
    fun z hz he => hz (Subtype.ext (e.injOn z.property hy (sub_eq_zero.mp he).symm))⟩

lemma coord_iso {y : Y} (hy : y ∈ e.source) (j : ℤ) :
    IsIso (pull j (fiberCoord e hy)) := by
  apply excise
  · exact isOpen_ne_fun Homeomorph.ulift.continuous continuous_const
  · exact Homeomorph.ulift.symm.isOpenEmbedding.comp
      ((Homeomorph.subLeft (e y)).isOpenEmbedding.comp e.isOpenEmbedding_restrict)
  · intro z hz
    have hz' : z.down = 0 := not_not.mp hz
    exact ⟨⟨y,hy⟩,ULift.ext ((sub_self _).trans hz'.symm)⟩
  · intro z hz he
    exact hz (sub_eq_zero.mpr (congrArg e (congrArg Subtype.val he).symm))

def patchFiber (x : U) (hx : f x.val ∈ e.source) :
    fiberDomain e hx ⟶ patch f e U :=
  ⟨TopCat.ofHom ⟨fun z => (x,z),continuous_const.prodMk continuous_id⟩,
    fun _ hz he => hz (Subtype.ext he.symm)⟩

abbrev incl (n : ℕ) (x : U) :=
  secondProductFiberInclusion (TopCat.of U) (model n) x

lemma compare_fiber {j : ℤ} (x : U) (c : H (graphRegionPair f U) j) (d : H (bundle U n) j)
    (eq : pull j (sourceIn f e U) c = pull j (modelIn f e U h) d) :
    pull j (fiberIn e (h _ x.property)) (pull j (fiber f x.val x.property) c) =
    pull j (fiberCoord e (h _ x.property)) (pull j (incl U n x) d) := by
  let a := patchFiber f e U x (h _ x.property)
  have l : fiberIn e (h _ x.property) ≫ fiber f x.val x.property =
      a ≫ sourceIn f e U := PairMap.ext _ _ rfl
  have r : fiberCoord e (h _ x.property) ≫ incl U n x =
      a ≫ modelIn f e U h := PairMap.ext _ _ rfl
  rw [pull_comp,pull_comp,l,r,← pull_comp,← pull_comp,eq]

include h in
theorem detected_chart [T2Space Y] : Detected f n U := by
  have si (j : ℤ) := source_iso f e U h j
  have mi (j : ℤ) := model_iso f e U h j
  constructor
  · let j := (n : ℤ)-1
    have := si j
    have := mi j
    exact ((bundle_below U n).of_iso (asIso (pull j (modelIn f e U h))).symm).of_iso
      (asIso (pull j (sourceIn f e U)))
  · intro c d he
    have := si n
    have := mi n
    obtain ⟨c',hc⟩ := (ConcreteCategory.bijective_of_isIso (pull n (modelIn f e U h))).surjective
      (pull n (sourceIn f e U) c)
    obtain ⟨d',hd⟩ := (ConcreteCategory.bijective_of_isIso (pull n (modelIn f e U h))).surjective
      (pull n (sourceIn f e U) d)
    have eq : c' = d' := by
      apply bundle_ext U n
      intro x
      have := coord_iso e (h _ x.property) n
      apply (ConcreteCategory.bijective_of_isIso (pull n (fiberCoord e (h _ x.property)))).injective
      rw [← compare_fiber f e U h x c c' hc.symm,← compare_fiber f e U h x d d' hd.symm,he]
    apply (ConcreteCategory.bijective_of_isIso (pull n (sourceIn f e U))).injective
    rw [← hc,← hd,eq]

def project (h : ∀ x ∈ U, f x ∈ e.source) : patch f e U ⟶ model n :=
  modelIn f e U h ≫ secondProductProjection (TopCat.of U) (model n)

def Compatible (h : ∀ x ∈ U, f x ∈ e.source)
    (α : ∀ x, H (localPair Y (f x)) n) (Q : H (model n) n) : Prop :=
  ∀ x (hx : x ∈ U), pull n (fiberIn e (h _ hx)) (α x) =
    pull n (fiberCoord e (h _ hx)) Q

lemma values_iff [T2Space Y] (α : ∀ x, H (localPair Y (f x)) n)
    (Q : H (model n) n) (comp : Compatible f e U h α Q) (c : H (graphRegionPair f U) n) :
    HasValues f n α U c ↔
      pull n (sourceIn f e U) c = pull n (project f e U h) Q := by
  let pr := secondProductProjection (TopCat.of U) (model n)
  have forward (d : H (graphRegionPair f U) n)
      (he : pull n (sourceIn f e U) d = pull n (project f e U h) Q) :
      HasValues f n α U d := by
    intro x hx
    have := fiber_iso e (h x hx) n
    apply (ConcreteCategory.bijective_of_isIso (pull n (fiberIn e (h x hx)))).injective
    have eq : pull n (sourceIn f e U) d = pull n (modelIn f e U h) (pull n pr Q) :=
      he.trans (pull_comp _ _ _ _).symm
    have ep : pull n (incl U n ⟨x,hx⟩) (pull n pr Q) = Q := by
      rw [pull_comp,show incl U n ⟨x,hx⟩ ≫ pr = 𝟙 _ from
        secondProductFiberInclusion_projection _ _ _,pull,op_id,CategoryTheory.Functor.map_id]
      rfl
    rw [compare_fiber f e U h ⟨x,hx⟩ d _ eq,ep,comp x hx]
  refine ⟨fun hc => ?_, forward c⟩
  have := source_iso f e U h n
  obtain ⟨d,hd⟩ := (ConcreteCategory.bijective_of_isIso (pull n (sourceIn f e U))).surjective
    (pull n (project f e U h) Q)
  have he := (detected_chart f e U h).2 c d (fun x hx => (hc x hx).trans (forward d hd x hx).symm)
  exact he.symm ▸ hd

lemma good_chart [T2Space Y] (α : ∀ x, H (localPair Y (f x)) n)
    (Q : H (model n) n) (comp : Compatible f e U h α Q) (hu : IsOpen U) :
    Good f n α U := by
  refine ⟨hu,?_,fun W _ sub => detected_chart f e W (fun x hx => h x (sub hx))⟩
  have := source_iso f e U h n
  obtain ⟨d,hd⟩ := (ConcreteCategory.bijective_of_isIso (pull n (sourceIn f e U))).surjective
    (pull n (project f e U h) Q)
  exact ⟨d,(values_iff f e U h α Q comp d).mpr hd⟩

end IndexGeometry.TOP08.IntersectionSheets.Graph
end
noncomputable section
namespace IndexGeometry.TOP08.IntersectionSheets.Graph
open P202Specs.SingularChains
open CategoryTheory CategoryTheory.Limits P202Specs.RelativeSingularChains
open P202Specs.CohomologyPairs P202Specs.LocalOrientation P202Specs.MayerVietoris
open P202.ThomClass P202Specs.ThomClass
open P202Specs.UniversalCoefficientsCohomology
open P202.UniversalCoefficientsCohomology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

abbrev Func (B : Pair.{0}) (n : ℕ) := relativeHomology ℤ ℤ B n →ₗ[ℤ] ℤ

def eval (B : Pair.{0}) (n : ℕ) : H B n →ₗ[ℤ] Func B n :=
  evaluation ℤ ℤ (ordinary ℤ ℤ B) n

lemma eval_natural {B C : Pair.{0}} (a : B ⟶ C) (n : ℕ) (u : H C n)
    (z : relativeHomology ℤ ℤ B n) :
    eval B n (pull n a u) z = eval C n u ((relativeHomologyFunctor ℤ ℤ n).map a z) := by
  have e := evaluation_natural ℤ ℤ ℤ (relativeMap (ordinaryFunctor ℤ ℤ) a)
    LinearMap.id n u z
  rw [dualMap_id] at e
  exact e

lemma eval_surj (B : Pair.{0}) (n : ℕ) : Function.Surjective (eval B n) := by
  obtain ⟨_,_,_,_,hs,_⟩ := (all_degrees ℤ ℤ).2 B n
  exact hs

lemma eval_inj (B : Pair.{0}) (n : ℕ)
    (hz : IsZero (relativeHomology ℤ ℤ B (previousDegree n))) :
    Function.Injective (eval B n) := by
  let C := ordinary ℤ ℤ B
  let j := previousDegree n
  have := ModuleCat.subsingleton_of_isZero hz
  let : Module.Free ℤ (C.homology j) := Module.Free.of_subsingleton ℤ _
  have ext0 : Subsingleton (actualExt ℤ ℤ C j) :=
    P103.Ch11.VanishingAndFlatness.ext_projective ℤ _ ℤ Module.Projective.of_free
      (AlgebraicExt.resolutionFamily ℤ (C.homology j)).val
      (AlgebraicExt.resolutionFamily ℤ (C.homology j)).property 0
  obtain ⟨a,_,_,hex,_,_⟩ := (all_degrees ℤ ℤ).2 B n
  intro u v huv
  have zero : eval B n (u-v) = 0 := by rw [map_sub,huv,sub_self]
  obtain ⟨w,hw⟩ := (hex (u-v)).mp zero
  rw [ext0.elim w 0,map_zero] at hw
  exact sub_eq_zero.mp hw.symm

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

def modelDown (n : ℕ) : model n ⟶ localPair (V n) 0 :=
  ⟨TopCat.ofHom ⟨ULift.down,Homeomorph.ulift.continuous⟩,fun _ h => h⟩

lemma fiber_eval_inj [T2Space Y] (e : OpenPartialHomeomorph Y (V n)) {y : Y} (hy : y ∈ e.source) :
    Function.Injective (eval (fiberDomain e hy) n) := by
  apply eval_inj
  cases n with
  | zero => exact (P202.RelativeSingularChains.ordinary_negative ℤ ℤ _ (-1) (by decide)).2
  | succ k =>
    let F := relativeHomologyFunctor ℤ ℤ k
    let a := P202.LocalOrientation.openLocalHomologyIso ℤ e.source e.open_source ⟨y,hy⟩ k
    let b := P202.LocalOrientation.partialHomeomorphLocalHomologyIso ℤ e ⟨y,hy⟩ k
    let t := (Homeomorph.subLeft (e y)).trans Homeomorph.ulift.symm
    let d : localPair (V (k+1)) (e y) ≅ model (k+1) :=
      pairIsoOfHomeomorph _ _ t (fun x => by
        change x ≠ e y ↔ e y - id (α:=V (k+1)) x ≠ 0
        rw [ne_eq,ne_eq,sub_eq_zero,eq_comm]; rfl)
    exact (modelHomology_isZero ℤ k k (by omega)).of_iso (a ≪≫ b ≪≫ F.mapIso d)

variable (f : C(X,Y)) (e : OpenPartialHomeomorph Y (V n)) (U : Set X)
  (h : ∀ x ∈ U, f x ∈ e.source)

def Normalized (h : ∀ x ∈ U, f x ∈ e.source)
    (α : ∀ x, Func (localPair Y (f x)) n) (Q : Func (localPair (V n) 0) n) : Prop :=
  ∀ x (hx : x ∈ U) (z : relativeHomology ℤ ℤ (fiberDomain e (h x hx)) n),
    α x ((relativeHomologyFunctor ℤ ℤ n).map (fiberIn e (h x hx)) z) =
      Q ((relativeHomologyFunctor ℤ ℤ n).map (fiberCoord e (h x hx) ≫ modelDown n) z)

lemma compatible_eval [T2Space Y] {α : ∀ x, H (localPair Y (f x)) n}
    {Q : H (localPair (V n) 0) n}
    (norm : Normalized f e U h (fun x => eval _ _ (α x)) (eval _ _ Q)) :
    Compatible f e U h α (pull n (modelDown n) Q) := by
  intro x hx
  apply fiber_eval_inj e (h x hx)
  apply LinearMap.ext
  intro z
  rw [pull_comp,eval_natural,eval_natural]
  exact norm x hx z

abbrev inclGlobal (f : C(X,Y)) (U : Set X) := pieceInclusion (spacePair f) (region f U)

lemma restrict_values {α : ∀ x, H (localPair Y (f x)) n} {c : H (spacePair f) n}
    (hc : ∀ x, pull n (slice f x) c = α x) :
    HasValues f n α U (pull n (inclGlobal f U) c) := by
  intro x hx
  rw [pull_comp,show fiber f x hx ≫ inclGlobal f U = slice f x from PairMap.ext _ _ rfl]
  exact hc x

lemma patch_eval [T2Space Y] {α : ∀ x, H (localPair Y (f x)) n}
    {c : H (spacePair f) n} (hc : ∀ x, pull n (slice f x) c = α x)
    {Q : Func (localPair (V n) 0) n}
    (norm : Normalized f e U h (fun x => eval _ _ (α x)) Q)
    (B : Pair.{0}) (a : B ⟶ spacePair f) (D : B ⟶ localPair (V n) 0)
    (ha : ∀ v, (a.map v).1 ∈ U ∧ (a.map v).2 ∈ e.source)
    (hd : ∀ v, D.map v = e (f (a.map v).1) - e (a.map v).2)
    (w : relativeHomology ℤ ℤ B n) :
    eval _ _ c ((relativeHomologyFunctor ℤ ℤ n).map a w) =
      Q ((relativeHomologyFunctor ℤ ℤ n).map D w) := by
  obtain ⟨q,rfl⟩ := eval_surj _ _ Q
  let b : B ⟶ patch f e U := {
    map := TopCat.ofHom ⟨fun v => (⟨(a.map v).1,(ha v).1⟩,⟨(a.map v).2,(ha v).2⟩),
      ((continuous_fst.comp a.map.hom.continuous).subtype_mk _).prodMk
      ((continuous_snd.comp a.map.hom.continuous).subtype_mk _)⟩
    mapsTo := fun _ hv => a.mapsTo hv }
  have ea : a = b ≫ sourceIn f e U ≫ inclGlobal f U := PairMap.ext _ _ rfl
  have ed : D = b ≫ project f e U h ≫ modelDown n :=
    PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext hd))
  have eq := (values_iff f e U h α _ (compatible_eval f e U h norm) _).mp
    (restrict_values f U hc)
  rw [← eval_natural,← eval_natural,ea,ed,← pull_comp,← pull_comp,← pull_comp,← pull_comp,eq]

theorem assemble [T2Space Y] [CompactSpace X]
    (α : ∀ x, Func (localPair Y (f x)) n)
    (localData : ∀ x, ∃ (U : Set X) (e : OpenPartialHomeomorph Y (V n))
      (h : ∀ x ∈ U, f x ∈ e.source) (Q : Func (localPair (V n) 0) n),
      x ∈ U ∧ IsOpen U ∧ Normalized f e U h α Q) :
    ∃ θ : Func (spacePair f) n,
      ∀ (U : Set X) (e : OpenPartialHomeomorph Y (V n))
        (h : ∀ x ∈ U, f x ∈ e.source) (Q : Func (localPair (V n) 0) n),
        Normalized f e U h α Q →
        ∀ (B : Pair.{0}) (a : B ⟶ spacePair f) (D : B ⟶ localPair (V n) 0),
          (∀ v, (a.map v).1 ∈ U ∧ (a.map v).2 ∈ e.source) →
          (∀ v, D.map v = e (f (a.map v).1) - e (a.map v).2) →
          ∀ w, θ ((relativeHomologyFunctor ℤ ℤ n).map a w) =
            Q ((relativeHomologyFunctor ℤ ℤ n).map D w) := by
  choose β hβ using fun x => eval_surj _ _ (α x)
  have eq : (fun x => eval _ _ (β x)) = α := funext hβ
  have loc (x : X) : ∃ U, x ∈ U ∧ Good f n β U := by
    obtain ⟨A,b,hb,Q,hx,ha,hn⟩ := localData x
    obtain ⟨q,hq⟩ := eval_surj _ _ Q
    rw [← eq,← hq] at hn
    exact ⟨A,hx,good_chart f b A hb β _ (compatible_eval f b A hb hn) ha⟩
  obtain ⟨c,hc⟩ := glue loc
  refine ⟨eval _ _ c,?_⟩
  intro A b hb Q hn
  rw [← eq] at hn
  exact patch_eval f b A hb hc hn

end IndexGeometry.TOP08.IntersectionSheets.Graph
end
noncomputable section
namespace IndexGeometry.TOP08.IntersectionSheets
open GEO12 IndexGeometry.TOP08.Geometry JointTopology.Homotopy.HCover.Spec IntersectionSpec
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open JointTopology
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {M : Space} {b : M} {X : Type} [TopologicalSpace X]

theorem graph_orientation_of_charts [T2Space (Total b)] [CompactSpace X]
    (o : GEO12.Orientation M) (f : C(X,Total b))
    (α : ∀ x, Graph.Func (localPair (Total b) (f x)) M.dim)
    (charts : ∀ x, ∃ (U : Set X) (e : OpenPartialHomeomorph (Total b) (E M.dim))
      (h : ∀ x ∈ U, f x ∈ e.source) (Q : Graph.Func (localPair (E M.dim) 0) M.dim),
      x ∈ U ∧ IsOpen U ∧ Graph.Normalized f e U h α Q ∧
      (∀ u, LinearSignSpec.Oriented ℤ (coords M.dim) 1 u →
        Q u = chartSign o (down (f x))) ∧
      ∀ᶠ t in 𝓝 (f x), e t = extChartAt M.model (down (f x)) (down t)) :
    ∃ θ : GraphGroup f →ₗ[ℤ] ℤ, GraphOrientation o f θ := by
  obtain ⟨θ,hθ⟩ := Graph.assemble f α (by
    intro x
    obtain ⟨U,e,h,Q,hx,ho,hn,_⟩ := charts x
    exact ⟨U,e,h,Q,hx,ho,hn⟩)
  refine ⟨θ,?_⟩
  intro x
  obtain ⟨U,e,h,Q,hx,ho,hn,hQ,he⟩ := charts x
  let A := {t | e t = extChartAt M.model (down (f x)) (down t)}
  have ha : A ∈ 𝓝 (f x) := he
  refine ⟨(U ∩ f ⁻¹' A) ×ˢ (e.source ∩ A), ?_,Q,hQ,?_⟩
  · exact prod_mem_nhds (Filter.inter_mem (ho.mem_nhds hx) (f.continuous.continuousAt ha))
      (Filter.inter_mem (e.open_source.mem_nhds (h x hx)) ha)
  intro B a D hw hd
  apply hθ U e h Q hn B a D (fun v => ⟨(hw v).1.1,(hw v).2.1⟩)
  intro v
  exact (hd v).trans (congrArg₂ (· - ·) (show e (f (a.map v).1) = _ from (hw v).1.2)
    (show e (a.map v).2 = _ from (hw v).2.2)).symm

end IndexGeometry.TOP08.IntersectionSheets
end
noncomputable section
namespace IndexGeometry.TOP08.IntersectionSheets.Graph
open GEO12 IndexGeometry.TOP08.Geometry JointTopology.Homotopy.HCover.Spec IntersectionSpec
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open JointTopology
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open SheetVertical (chartPatch chartBack chartForward forward_back)

lemma model_dual (n : ℕ) :
    ∃ Q : Func (localPair (E n) 0) n,
      ∀ u, LinearSignSpec.Oriented ℤ (coords n) 1 u → Q u = 1 := by
  obtain ⟨u,⟨hu,hg⟩,_⟩ := DLinearSign.generators ℤ n _ (coords n) 1
  let a := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ u) hg
  refine ⟨a.symm.toLinearMap, fun w hw => ?_⟩
  have eq := (DLinearSign.oriented_eq ℤ _ _ hw).trans (DLinearSign.oriented_eq ℤ _ _ hu).symm
  have one : a 1 = u := LinearMap.toSpanSingleton_apply_one ℤ _ u
  rw [eq,← one]
  exact a.symm_apply_apply 1

variable {Y : Type} [TopologicalSpace Y] {n : ℕ} {y : Y}

abbrev backToSpace (e : OpenPartialHomeomorph Y (E n)) (hy : y ∈ e.source) :=
  chartBack e hy ≫ fiberIn e hy

def reflection (n : ℕ) : localPair (E n) 0 ⟶ localPair (E n) 0 :=
  LinearSignSpec.induced (SheetVertical.reflMap n)

lemma coord_back (e : OpenPartialHomeomorph Y (E n)) (hy : y ∈ e.source) :
    chartBack e hy ≫ fiberCoord e hy ≫ modelDown n =
      (chartPatch e hy).cut.inclusion ≫ reflection n := by
  apply PairMap.ext
  ext v
  change e y - e (e.symm (id (α := E n) v.val + e y)) = -id (α := E n) v.val
  have hv : id (α := E n) v.val + e y ∈ e.target := not_not.mp v.property
  rw [e.right_inv hv]
  abel

def Reads (e : OpenPartialHomeomorph Y (E n)) (hy : y ∈ e.source)
    (α : Func (localPair Y y) n) (Q : Func (localPair (E n) 0) n) (s : ℤ) : Prop :=
  ∀ z, α ((relativeHomologyFunctor ℤ ℤ n).map (fiberIn e hy) z) =
    s • Q ((relativeHomologyFunctor ℤ ℤ n).map (fiberCoord e hy ≫ modelDown n) z)

lemma reads_exists [T2Space Y] (e : OpenPartialHomeomorph Y (E n)) (hy : y ∈ e.source)
    (Q : Func (localPair (E n) 0) n) (s : ℤ) :
    ∃ α, Reads e hy α Q s := by
  let i := P202.LocalOrientation.openLocalHomologyIso ℤ e.source e.open_source ⟨y,hy⟩ n
  let g := (relativeHomologyFunctor ℤ ℤ n).map (fiberCoord e hy ≫ modelDown n)
  refine ⟨s • (Q.comp (g.hom.comp i.inv.hom)), fun z => ?_⟩
  have eq : (relativeHomologyFunctor ℤ ℤ n).map (fiberIn e hy) = i.hom := by
    let d := P202.LocalOrientation.openLocalExcisionData e.source e.open_source ⟨y,hy⟩
    let a := P202.LocalOrientation.openLocalExcisionIso e.source e.open_source ⟨y,hy⟩
    rw [show fiberIn e hy = a.hom ≫ d.inclusion from PairMap.ext _ _ rfl,Functor.map_comp]
    rfl
  rw [eq,LinearMap.smul_apply]
  change s • Q (g (i.inv (i.hom z))) = s • Q (g z)
  rw [← ModuleCat.comp_apply,i.hom_inv_id]
  rfl

lemma reads_transition (e l : OpenPartialHomeomorph Y (E n)) (he : y ∈ e.source)
    (hl : y ∈ l.source) {α : Func (localPair Y y) n}
    {Q : Func (localPair (E n) 0) n} {s t : ℤ}
    (old : Reads l hl α Q t)
    (F : E n → E n) (A : E n ≃L[ℝ] E n) (germ : ChartSignSpec.Germ F A)
    (agree : ∀ᶠ v in 𝓝 (0 : E n), e.symm (v + e y) = l.symm (F v + l y))
    (hs : s = LinearSignSpec.sign (((coords n).trans A).trans (coords n).symm) * t) :
    Reads e he α Q s := by
  let H := relativeHomologyFunctor ℤ ℤ n
  let U := chartPatch e he
  let T := chartPatch l hl
  have i : IsIso (H.map U.cut.inclusion) := DChartSign.patchIso ℤ U n
  have j : IsIso (H.map T.cut.inclusion) := DChartSign.patchIso ℤ T n
  obtain ⟨u,⟨hu,hg⟩,_⟩ := DLinearSign.generators ℤ n _ (coords n) 1
  obtain ⟨a,ha⟩ := (ConcreteCategory.bijective_of_isIso (H.map U.cut.inclusion)).surjective u
  obtain ⟨b,hb⟩ := (ConcreteCategory.bijective_of_isIso (H.map T.cut.inclusion)).surjective u
  have tr := (DChartSign.transition ℤ n _ _ F A germ U T Y y
    (backToSpace e he) (backToSpace l hl) (by
      filter_upwards [agree] with v hv
      intro w hw z hz
      change e.symm (id (α := E n) w.val + e y) = l.symm (id (α := E n) z.val + l y)
      rw [hw,hz]; exact hv) (coords n) (coords n) 1 1 a b
      (by rw [ha]; exact hu) (by rw [hb]; exact hu)).1
  simp only [Units.val_one,one_mul] at tr
  have back (d : OpenPartialHomeomorph Y (E n)) (hd : y ∈ d.source)
      {B : Pair.{0}} (p : fiberDomain d hd ⟶ B) (w : relativeHomology ℤ ℤ (chartPatch d hd).cut.excised n) :
      H.map p (H.map (chartBack d hd) w) = H.map (chartBack d hd ≫ p) w := by
    rw [H.map_comp]; rfl
  have ref (d : OpenPartialHomeomorph Y (E n)) (hd : y ∈ d.source)
      (w : relativeHomology ℤ ℤ (chartPatch d hd).cut.excised n)
      (hw : H.map (chartPatch d hd).cut.inclusion w = u) :
      H.map (fiberCoord d hd ≫ modelDown n) (H.map (chartBack d hd) w) =
        H.map (reflection n) u := by
    rw [back,coord_back,H.map_comp,ModuleCat.comp_apply,hw]
    rfl
  intro z
  obtain ⟨r,hr⟩ := hg.2 (H.map U.cut.inclusion (H.map (chartForward e he) z))
  have eq : z = r • H.map (chartBack e he) a := by
    have eq' : r • a = H.map (chartForward e he) z := by
      apply (ConcreteCategory.bijective_of_isIso (H.map U.cut.inclusion)).injective
      rw [map_zsmul,ha,← Int.cast_smul_eq_zsmul ℤ,Int.cast_id]; exact hr
    erw [← map_zsmul,eq',← ModuleCat.comp_apply,← H.map_comp,forward_back,H.map_id]
    rfl
  change α (H.map _ z) = s • Q (H.map _ z)
  rw [eq,map_zsmul,map_zsmul,map_zsmul,map_zsmul,back e he (fiberIn e he),ref e he a ha]
  have ol := old (H.map (chartBack l hl) b)
  change α (H.map (fiberIn l hl) (H.map (chartBack l hl) b)) =
    t • Q (H.map (fiberCoord l hl ≫ modelDown n) (H.map (chartBack l hl) b)) at ol
  rw [back l hl (fiberIn l hl),ref l hl b hb] at ol
  unfold backToSpace at tr
  rw [tr,map_zsmul,ol,hs]
  simp only [zsmul_eq_mul,Int.cast_id]
  ring

variable {M : Space} {b : M} {X : Type} [TopologicalSpace X]

theorem orientation_of_transitions [T2Space (Total b)] [CompactSpace X]
    (o : GEO12.Orientation M) (f : C(X,Total b))
    (e : X → OpenPartialHomeomorph (Total b) (E M.dim))
    (he : ∀ x, f x ∈ (e x).source)
    (chart : ∀ x, ∀ᶠ t in 𝓝 (f x), e x t = extChartAt M.model (down (f x)) (down t))
    (transitions : ∀ x, ∀ᶠ z in 𝓝 x,
      ∃ (F : E M.dim → E M.dim) (A : E M.dim ≃L[ℝ] E M.dim),
        ChartSignSpec.Germ F A ∧
        (∀ᶠ v in 𝓝 (0 : E M.dim),
          (e x).symm (v + e x (f z)) = (e z).symm (F v + e z (f z))) ∧
        chartSign o (down (f x)) =
          LinearSignSpec.sign (((coords M.dim).trans A).trans (coords M.dim).symm) *
            chartSign o (down (f z))) :
    ∃ θ : GraphGroup f →ₗ[ℤ] ℤ, GraphOrientation o f θ := by
  obtain ⟨Q,hQ⟩ := model_dual M.dim
  choose α hα using fun x => reads_exists (e x) (he x) Q (chartSign o (down (f x)))
  apply graph_orientation_of_charts o f α
  intro x
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (Filter.inter_mem
    (f.continuous.continuousAt ((e x).open_source.mem_nhds (he x))) (transitions x))
  refine ⟨U,e x,fun z hz => (hU hz).1,chartSign o (down (f x)) • Q,hx,ho,?_,?_,chart x⟩
  · intro z hz w
    obtain ⟨F,A,g,ha,hs⟩ := (hU hz).2
    exact reads_transition (e x) (e z) (hU hz).1 (he z) (hα z) F A g ha hs w
  · intro u hu
    rw [LinearMap.smul_apply,hQ u hu,zsmul_eq_mul,mul_one,Int.cast_id]

end IndexGeometry.TOP08.IntersectionSheets.Graph
end

namespace IndexGeometry.TOP08.IntersectionSheets
open JointTopology.Homotopy.HCover.Spec P202Specs.LocalOrientation

/-- A dual of the second cycle evaluates the first cycle by the weighted
intersection count at the actual coincidences in the cover. -/
theorem evaluate : IntersectionSheetsSpec.evaluate := by
  apply evaluate_of_graph
  intro M _ b o p q h X _ _ _ f hf
  obtain ⟨hT,e,he,chart,transitions⟩ := SheetCharts.preferred M b o X f hf
  letI : T2Space (Total b) := hT
  obtain ⟨θ,ho⟩ := Graph.orientation_of_transitions o f e he chart transitions
  -- One cocycle represents the oriented graph for every support K and every cycle c.
  obtain ⟨τ,pair,closed,supp⟩ :=
    lift_functional (supportedPair _ (graphSet f)) M.dim θ
  apply graph_of_transfer ho
  intro c hc K hK hi v hv fund
  refine ⟨τ,pair,?_⟩
  have degree := SheetVertical.degree M b X f hf K hK hi v hv τ closed supp o fund θ ho pair
  exact SheetTransfer.compare M b X f hf K hK hi v hv τ closed supp degree p q h c hc

end IndexGeometry.TOP08.IntersectionSheets
