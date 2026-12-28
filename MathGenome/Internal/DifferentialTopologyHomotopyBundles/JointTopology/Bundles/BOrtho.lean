import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BOrtho
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
noncomputable section
open Bundle Set Filter Topology
open scoped Bundle
namespace JointTopology.Bundles.Frames
universe u
variable {𝕜 : Type} [RCLike 𝕜] {n k l : ℕ}
variable {A B C : Type} [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B]
  [AddCommGroup C] [Module 𝕜 C]

lemma map_comp (f : A ≃ₗ[𝕜] B) (g : B ≃ₗ[𝕜] C) (s : Submodule 𝕜 A) :
    (s.map f.toLinearMap).map g.toLinearMap = s.map (f.trans g).toLinearMap := by
  ext x
  constructor
  · rintro ⟨_,⟨y,h,rfl⟩,rfl⟩
    exact ⟨y,h,rfl⟩
  · rintro ⟨y,h,rfl⟩
    exact ⟨_,⟨y,h,rfl⟩,rfl⟩

lemma gl_eval {Y : Type*} [TopologicalSpace Y] {g : Y → GeneralLinear 𝕜 n}
    {v : Y → Std 𝕜 n} (hg : Continuous g) (hv : Continuous v) :
    Continuous fun y => g y (v y) := by
  have h : Continuous (fun y => LinearMap.toMatrix' (g y).toLinearMap) :=
    by rw [continuous_induced_rng] at hg; exact hg
  have z := h.matrix_mulVec hv
  simp only [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix'] at z
  exact z

lemma inv_at {M : Matrix (Fin k) (Fin k) 𝕜} (h : IsUnit M.det) :
    ContinuousAt Inv.inv M := by
  apply continuousAt_matrix_inv
  simp_rw [show (Ring.inverse : 𝕜 → 𝕜) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ h.ne_zero

private lemma graph_mem (e : (Std 𝕜 k × Std 𝕜 l) ≃ₗ[𝕜] A)
    (t : Matrix (Fin l) (Fin k) 𝕜) (a : A) :
    a ∈ graphChart e t ↔ ∃ v, e (v, Matrix.toLin' t v) = a := by
  constructor
  · rintro ⟨⟨v,w⟩,hw,rfl⟩
    change w = Matrix.toLin' t v at hw
    subst w
    exact ⟨v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_,(LinearMap.mem_graph_iff _ _).mpr rfl,rfl⟩

private lemma graph_move (e f : (Std 𝕜 k × Std 𝕜 l) ≃ₗ[𝕜] Std 𝕜 n)
    (g : GeneralLinear 𝕜 n) (t : Matrix (Fin l) (Fin k) 𝕜)
    (a : Matrix (Fin k) (Fin k) 𝕜) (b : Matrix (Fin l) (Fin k) 𝕜)
    (h : ∀ v, e.symm (g (f (v, Matrix.toLin' t v))) =
      (Matrix.toLin' a v, Matrix.toLin' b v)) (ha : IsUnit a.det) :
    (graphChart f t).map g.toLinearMap = graphChart e (b * a⁻¹) := by
  have hh (v) := (e.apply_symm_apply (g (f (v, Matrix.toLin' t v)))).symm.trans
    (congrArg e (h v))
  ext x
  rw [graph_mem]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨v,rfl⟩ := (graph_mem _ _ _).mp hy
    refine ⟨Matrix.toLin' a v, ?_⟩
    change _ = g _
    rw [hh, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ha, Matrix.mul_one]
  · rintro ⟨v,rfl⟩
    refine ⟨_,(graph_mem _ _ _).mpr ⟨Matrix.toLin' a⁻¹ v,rfl⟩,?_⟩
    change g _ = _
    rw [hh, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ ha,
      Matrix.toLin'_one, Matrix.toLin'_mul]
    rfl

lemma subspace_action :
    Continuous fun p : GeneralLinear 𝕜 n × Submodule 𝕜 (Std 𝕜 n) =>
      p.2.map p.1.toLinearMap := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨k,l,e,U,hU,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨g,s⟩ ⟨t,ht,he⟩
  change graphChart e t = s.map g.toLinearMap at he
  let f := e.trans g.symm
  have hs : graphChart f t = s := by
    unfold graphChart at *
    rw [← map_comp, he, map_comp]
    simp
  let Y := GeneralLinear 𝕜 n × Matrix (Fin l) (Fin k) 𝕜
  let D (p : Y) := e.symm.toLinearMap.comp (p.1.toLinearMap.comp
    (f.toLinearMap.comp ((LinearMap.id : Std 𝕜 k →ₗ[𝕜] _).prod (Matrix.toLin' p.2))))
  let a (p : Y) := LinearMap.toMatrix' ((LinearMap.fst _ _ _).comp (D p))
  let b (p : Y) := LinearMap.toMatrix' ((LinearMap.snd _ _ _).comp (D p))
  have hd (v : Std 𝕜 k) : Continuous fun p : Y => D p v := by
    apply e.symm.toContinuousLinearEquiv.continuous.comp
    apply gl_eval continuous_fst
    apply f.toContinuousLinearEquiv.continuous.comp
    exact continuous_const.prodMk (continuous_snd.matrix_mulVec continuous_const)
  have ca : Continuous a := continuous_matrix fun i j =>
    (continuous_apply i).comp (hd (Pi.single j 1)).fst
  have cb : Continuous b := continuous_matrix fun i j =>
    (continuous_apply i).comp (hd (Pi.single j 1)).snd
  have ha : a (g,t) = 1 := by
    rw [← LinearMap.toMatrix'_id]
    unfold a
    apply congrArg LinearMap.toMatrix'
    apply LinearMap.ext; intro v; funext i
    change (e.symm (g (g.symm (e (v,Matrix.toLin' t v))))).1 i = v i
    simp
  have hb : b (g,t) = t := by
    apply Matrix.toLin'.injective
    unfold b
    rw [Matrix.toLin'_toMatrix']
    apply LinearMap.ext; intro v; funext i
    change (e.symm (g (g.symm (e (v, Matrix.toLin' t v))))).2 i = _
    simp
  have hu : IsUnit (a (g,t)).det := by simp [ha]
  have cc : ContinuousAt (fun p : Y => b p * (a p)⁻¹) (g,t) :=
    (Continuous.matrix_mul continuous_fst continuous_snd).continuousAt.comp (cb.continuousAt.prodMk_nhds ((inv_at hu).comp ca.continuousAt))
  have hn : {p : Y | (a p).det ≠ 0 ∧ b p * (a p)⁻¹ ∈ U} ∈ 𝓝 (g,t) :=
    inter_mem (ca.matrix_det.continuousAt.preimage_mem_nhds (isOpen_ne_fun continuous_id
      continuous_const |>.mem_nhds hu.ne_zero))
      (cc.preimage_mem_nhds (hU.mem_nhds (by simp [ha,hb,ht])))
  obtain ⟨W,hW,T,hT,hsub⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨R,hR,ho,hr⟩ := mem_nhds_iff.mp hT
  have op : IsOpen (graphChart f '' R) :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨k,l,f,R,ho,rfl⟩
  apply mem_of_superset (prod_mem_nhds hW (op.mem_nhds ⟨t,hr,hs⟩))
  rintro ⟨q,_⟩ ⟨hq,z,hz,rfl⟩
  have h := hsub (show (q,z) ∈ W ×ˢ T from ⟨hq,hR hz⟩)
  refine ⟨_,h.2,(graph_move e f q z (a (q,z)) (b (q,z)) ?_ (isUnit_iff_ne_zero.mpr h.1)).symm⟩
  intro v
  unfold a b
  rw [Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
  rfl

lemma flag_ext {f g : FullFlag 𝕜 A n} (h : f.spaces = g.spaces) : f = g := by
  cases f; cases g; congr

lemma line_comp (e : A ≃ₗ[𝕜] B) (f : B ≃ₗ[𝕜] C) (a : Line 𝕜 A) :
    mapLine f (mapLine e a) = mapLine (e.trans f) a := Subtype.ext (map_comp e f _)

lemma flag_comp (e : A ≃ₗ[𝕜] B) (f : B ≃ₗ[𝕜] C) (a : FullFlag 𝕜 A n) :
    mapFlag f (mapFlag e a) = mapFlag (e.trans f) a :=
  flag_ext (funext fun _ => map_comp e f _)

@[simp] lemma line_id (a : Line 𝕜 A) : mapLine (LinearEquiv.refl 𝕜 A) a = a := by
  apply Subtype.ext
  simp [mapLine]

@[simp] lemma flag_id (a : FullFlag 𝕜 A n) : mapFlag (LinearEquiv.refl 𝕜 A) a = a := by
  apply flag_ext
  funext i
  simp [mapFlag]

theorem actions (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Actions 𝕜 n := by
  refine ⟨⟨?_,line_id,fun g h a => (line_comp h g a).symm⟩,
    ⟨?_,flag_id,fun g h a => (flag_comp h g a).symm⟩,fun P => ⟨?_,fun _ => rfl,fun _ _ _ => rfl⟩⟩
  · apply continuous_induced_rng.mpr
    exact subspace_action.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro i
    have hf : Continuous (FullFlag.spaces (𝕜 := 𝕜) (A := Std 𝕜 n) (n := n)) :=
      continuous_induced_dom
    exact subspace_action.comp (continuous_fst.prodMk ((continuous_apply i).comp
      (hf.comp continuous_snd)))
  · apply continuous_induced_rng.mpr
    exact gl_eval (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)

variable {X : Type u} [TopologicalSpace X] (V : JointTopology.VBundle 𝕜 X)
variable {Y : Type*} [TopologicalSpace Y]
variable {M : Type} [TopologicalSpace M] {D : Type u}

lemma chart_in (p : D → X)
    (c : ∀ e : Chart V, [MemTrivializationAtlas e] → ∀ a : D, p a ∈ e.baseSet → M)
    (f : Y → D) (hp : Continuous (p ∘ f))
    (hc : ∀ e : Chart V, [MemTrivializationAtlas e] →
      Continuous (fun y : {y // p (f y) ∈ e.baseSet} => c e (f y.val) y.property)) :
    Continuous[_, chartTopology V p c] f := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨e,he,U,hU,rfl⟩
  have h := (e.open_baseSet.preimage hp).isOpenMap_subtype_val _
    (hU.preimage ((hp.comp continuous_subtype_val).prodMk (hc e)))
  convert h using 1
  ext y
  constructor
  · rintro ⟨hy,hm⟩
    exact ⟨⟨y,hy⟩,hm,rfl⟩
  · rintro ⟨⟨y,hy⟩,hm,rfl⟩
    exact ⟨hy,hm⟩

lemma chart_out (p : D → X)
    (c : ∀ e : Chart V, [MemTrivializationAtlas e] → ∀ a : D, p a ∈ e.baseSet → M)
    (e : Chart V) [he : MemTrivializationAtlas e] :
    letI := chartTopology V p c
    Continuous fun a : {a // p a ∈ e.baseSet} =>
      ((⟨p a.val,a.property⟩ : e.baseSet),c e a.val a.property) := by
  let := chartTopology V p c
  have h : Continuous fun a : {a // p a ∈ e.baseSet} =>
      (p a.val,c e a.val a.property) := by
    rw [continuous_def]
    intro U hU
    have ho : IsOpen {a : D | ∃ h : p a ∈ e.baseSet, (p a,c e a h) ∈ U} :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨e,he,U,hU,rfl⟩
    convert ho.preimage (continuous_subtype_val (p := fun a => p a ∈ e.baseSet)) using 1
    ext a
    exact ⟨fun ha => ⟨a.property,ha⟩,fun ⟨_,ha⟩ => ha⟩
  exact (h.fst.subtype_mk _).prodMk h.snd

variable (e : Chart V) [MemTrivializationAtlas e]
lemma from_std {x : Y → X} (hx : Continuous x) (h : ∀ y, x y ∈ e.baseSet)
    {v : Y → Std 𝕜 V.rank} (hv : Continuous v) :
    Continuous fun y => (⟨x y,(coordinates V e (x y) (h y)).symm (v y)⟩ : V.Total) :=
  e.continuousOn_symm.comp_continuous (hx.prodMk (V.standard.symm.continuous.comp hv))
    (fun y => ⟨h y,mem_univ _⟩)

lemma to_std {x : Y → X} (h : ∀ y, x y ∈ e.baseSet)
    {v : ∀ y, V.E (x y)} (hv : Continuous fun y => (⟨x y,v y⟩ : V.Total)) :
    Continuous fun y => coordinates V e (x y) (h y) (v y) :=
  V.standard.continuous.comp (e.continuousOn.comp_continuous hv
    (fun y => e.mem_source.mpr (h y))).snd

lemma gl_cont {g : Y → GeneralLinear 𝕜 n}
    (h : ∀ v, Continuous fun y => g y v) : Continuous g := by
  rw [continuous_induced_rng]
  exact continuous_matrix fun i j => (continuous_apply i).comp (h (Pi.single j 1))

lemma transition (d : Chart V) [MemTrivializationAtlas d] {x : Y → X}
    (hx : Continuous x) (h : ∀ y, x y ∈ e.baseSet) (j : ∀ y, x y ∈ d.baseSet) :
    Continuous fun y => (coordinates V e (x y) (h y)).symm.trans (coordinates V d (x y) (j y)) :=
  gl_cont fun v => to_std V d j (from_std V e hx h (continuous_const (y := v)))

theorem linearCharts : LinearCharts V e := by
  constructor
  · refine ⟨{
      toFun := fun a => (⟨a.val.base,a.property⟩,lineCoordinates V e a.val a.property)
      invFun := fun a => ⟨⟨a.1.val,mapLine (coordinates V e _ a.1.property).symm a.2⟩,a.1.property⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := chart_out V Projective.base (lineCoordinates V) e
      continuous_invFun := ?_ },fun _ => rfl⟩
    · rintro ⟨⟨x,L⟩,h⟩
      simp [lineCoordinates,line_comp]
    · rintro ⟨⟨x,h⟩,L⟩
      simp [lineCoordinates,line_comp]
    · apply Continuous.subtype_mk
      apply chart_in V Projective.base (lineCoordinates V)
      · exact continuous_subtype_val.comp continuous_fst
      intro d hd
      simp only [lineCoordinates,line_comp]
      exact (actions 𝕜 V.rank).1.1.comp
        ((transition V e d ((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val)
          (fun y => y.val.1.property) (fun y => y.property)).prodMk
          (continuous_snd.comp continuous_subtype_val))
  · refine ⟨{
      toFun := fun a => (⟨a.val.base,a.property⟩,flagCoordinates V e a.val a.property)
      invFun := fun a => ⟨⟨a.1.val,mapFlag (coordinates V e _ a.1.property).symm a.2⟩,a.1.property⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := chart_out V Flag.base (flagCoordinates V) e
      continuous_invFun := ?_ },fun _ => rfl⟩
    · rintro ⟨⟨x,L⟩,h⟩
      simp [flagCoordinates,flag_comp]
    · rintro ⟨⟨x,h⟩,L⟩
      simp [flagCoordinates,flag_comp]
    · apply Continuous.subtype_mk
      apply chart_in V Flag.base (flagCoordinates V)
      · exact continuous_subtype_val.comp continuous_fst
      intro d hd
      simp only [flagCoordinates,flag_comp]
      exact (actions 𝕜 V.rank).2.1.1.comp
        ((transition V e d ((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val)
          (fun y => y.val.1.property) (fun y => y.property)).prodMk
          (continuous_snd.comp continuous_subtype_val))

variable (m : V.Metric)
open InnerProductSpace
@[instance_reducible] def metricCore (x : X) : InnerProductSpace.Core 𝕜 (V.E x) where
  inner := m.inner x
  conj_inner_symm u v := m.symm x v u
  re_inner_nonneg u := by
    by_cases h : u = 0
    · subst u
      have hz := m.smul x 0 0 0
      simp at hz
      simp [hz]
    exact (m.pos x u h).le
  add_left u v w := by
    rw [← m.symm x w, m.add, star_add, m.symm, m.symm]
  smul_left u v r := by
    rw [← m.symm x v, m.smul, star_mul, m.symm, mul_comm]
    rfl
  definite u h := by
    by_contra hn
    have hp := m.pos x u hn
    simp [h] at hp

def lengthScalar (x : X) (v : V.E x) : 𝕜 :=
  (Real.sqrt (RCLike.re (m.inner x v v)) : 𝕜)

lemma gs_fiber (x : X) (a : Std 𝕜 n ≃ₗ[𝕜] V.E x) :
    ∃ (w : Fin n → V.E x) (b : Std 𝕜 n ≃ₗ[𝕜] V.E x),
      (∀ i, lengthScalar V m x (w i) ≠ 0) ∧
      (∀ i, w i = a (Pi.single i 1) - ∑ j ∈ Finset.Iio i,
        (m.inner x (w j) (a (Pi.single i 1)) / lengthScalar V m x (w j) ^ 2) • w j) ∧
      (∀ i, b (Pi.single i 1) = (lengthScalar V m x (w i))⁻¹ • w i) ∧
      ∀ u v, m.inner x (b u) (b v) = pairing u v := by
  let : InnerProductSpace.Core 𝕜 (V.E x) := metricCore V m x
  let : NormedAddCommGroup (V.E x) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := 𝕜)
  let : InnerProductSpace 𝕜 (V.E x) := InnerProductSpace.ofCore (metricCore V m x).toCore
  let f := fun i : Fin n => a (Pi.single i 1)
  have hf : LinearIndependent 𝕜 f := by
    simpa [Module.Basis.coe_map,Function.comp_def,Pi.basisFun_apply,f] using
      ((Pi.basisFun 𝕜 (Fin n)).map a).linearIndependent
  have hd : Module.finrank 𝕜 (V.E x) = Fintype.card (Fin n) := by
    rw [← a.finrank_eq]
    exact Module.finrank_pi 𝕜
  let o := gramSchmidtOrthonormalBasis (𝕜 := 𝕜) hd f
  let r := (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin n => 𝕜)).symm.toLinearEquiv
  refine ⟨gramSchmidt 𝕜 f,r.trans o.repr.symm.toLinearEquiv,?_,?_,?_,?_⟩
  · intro i
    change (↑‖gramSchmidt 𝕜 f i‖ : 𝕜) ≠ 0
    exact RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hf))
  · intro i
    apply eq_sub_of_add_eq
    exact (gramSchmidt_def'' 𝕜 f i).symm
  · intro i
    change o.repr.symm (EuclideanSpace.single i 1) = gramSchmidtNormed 𝕜 f i
    rw [o.repr_symm_single]
    apply gramSchmidtOrthonormalBasis_apply
    exact norm_ne_zero_iff.mp (by rw [gramSchmidtNormed_unit_length i hf]; exact one_ne_zero)
  · intro u v
    change inner 𝕜 (o.repr.symm (r u)) (o.repr.symm (r v)) = _
    rw [o.repr.symm.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm (v i) (star (u i))

lemma gl_symm {g : Y → GeneralLinear 𝕜 n} (h : Continuous g) :
    Continuous fun y => (g y).symm := by
  let a := fun y => LinearMap.toMatrix' (g y).toLinearMap
  let b := fun y => LinearMap.toMatrix' (g y).symm.toLinearMap
  have he (y) : b y * a y = 1 := by
    unfold b a
    rw [← LinearMap.toMatrix'_comp]
    simp
  have ha : Continuous a := by rw [continuous_induced_rng] at h; exact h
  rw [continuous_induced_rng]
  change Continuous b
  rw [show b = fun y => (a y)⁻¹ from funext fun y => (Matrix.inv_eq_left_inv (he y)).symm]
  exact continuous_iff_continuousAt.mpr fun y =>
    (inv_at (Matrix.isUnit_det_of_left_inverse (he y))).comp ha.continuousAt

lemma inner_cont {x : Y → X} {v w : ∀ y, V.E (x y)}
    (hv : Continuous fun y => (⟨x y,v y⟩ : V.Total))
    (hw : Continuous fun y => (⟨x y,w y⟩ : V.Total)) :
    Continuous fun y => m.inner (x y) (v y) (w y) := by
  have h : Continuous fun y => (⟨x y,(v y,w y)⟩ : (V.sum V).Total) :=
    (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous_iff.mpr (hv.prodMk hw)
  exact m.continuous.comp h

lemma length_cont {x : Y → X} {v : ∀ y, V.E (x y)}
    (hv : Continuous fun y => (⟨x y,v y⟩ : V.Total)) :
    Continuous fun y => lengthScalar V m (x y) (v y) :=
  RCLike.continuous_ofReal.comp (RCLike.continuous_re.comp (inner_cont V m hv hv)).sqrt

lemma gs_chart :
    ∃ b : ∀ x : e.baseSet, Std 𝕜 V.rank ≃ₗ[𝕜] V.E x.val,
      (∀ x v w, m.inner x.val (b x v) (b x w) = pairing v w) ∧
      Continuous fun x => (b x).trans (coordinates V e x.val x.property) := by
  let c (x : e.baseSet) := coordinates V e x.val x.property
  choose w b hn hw hb ho using fun x : e.baseSet => gs_fiber V m x.val (c x).symm
  have lift (v : ∀ x : e.baseSet, V.E x.val)
      (h : Continuous fun x => c x (v x)) :
      Continuous fun x => (⟨x.val,v x⟩ : V.Total) := by
    have H := from_std V e continuous_subtype_val (fun x : e.baseSet => x.property) h
    simpa only [c,LinearEquiv.symm_apply_apply] using H
  have hwc (i : Fin V.rank) : Continuous fun x => c x (w x i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      simp_rw [hw _ i,map_sub,map_sum,map_smul,LinearEquiv.apply_symm_apply]
      apply continuous_const.sub
      apply continuous_finsetSum
      intro j hj
      have H := ih j (Finset.mem_Iio.mp hj)
      have L := lift (fun x => w x j) H
      have A := from_std V e continuous_subtype_val (fun x : e.baseSet => x.property)
        (continuous_const (y := (Pi.single i 1 : Std 𝕜 V.rank)))
      exact ((inner_cont V m L A).div ((length_cont V m L).pow 2)
        (fun x => pow_ne_zero _ (hn x j))).smul H
  refine ⟨b,ho,?_⟩
  rw [continuous_induced_rng]
  apply continuous_matrix
  intro i j
  have L := lift (fun x => w x j) (hwc j)
  change Continuous fun x => c x (b x (Pi.single j 1)) i
  simp_rw [hb,map_smul]
  exact (continuous_apply i).comp (((length_cont V m L).inv₀ (fun x => hn x j)).smul (hwc j))

lemma frame_cont (b : ∀ x : e.baseSet, Std 𝕜 V.rank ≃ₗ[𝕜] V.E x.val)
    (h : Continuous fun x => (b x).trans (coordinates V e x.val x.property)) :
    Continuous fun x => (⟨x.val,b x⟩ : Frame V) := by
  apply chart_in V Frame.base (matrix V)
  · exact continuous_subtype_val
  intro d hd
  apply continuous_matrix
  intro i j
  have L := gl_eval h (continuous_const (y := (Pi.single j 1 : Std 𝕜 V.rank)))
  have K := from_std V e continuous_subtype_val (fun x : e.baseSet => x.property) L
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at K
  exact (continuous_apply i).comp (to_std V d (fun y => y.property)
    (K.comp continuous_subtype_val))

theorem metricCharts : MetricCharts V e m := by
  obtain ⟨b,ho,h⟩ := gs_chart V e m
  refine ⟨b,ho,frame_cont V e b h,?_⟩
  intro P
  let R := Region 𝕜 V.rank P
  let S := {a : {a : V.Total // P (normSq V m a)} // a.val.1 ∈ e.baseSet}
  let x : S → e.baseSet := fun a => ⟨a.val.val.1,a.property⟩
  let v : ∀ a : S, V.E (x a).val := fun a => a.val.val.2
  let f : e.baseSet × R → S := fun a =>
    ⟨⟨⟨a.1.val,b a.1 a.2.val⟩,by
      unfold normSq
      rw [ho]
      exact a.2.property⟩,a.1.property⟩
  let g : S → e.baseSet × R := fun a =>
    (x a,⟨(b (x a)).symm (v a),by
      rw [← ho (x a),LinearEquiv.apply_symm_apply]
      exact a.val.property⟩)
  have cv : Continuous fun a : S => (⟨(x a).val,v a⟩ : V.Total) :=
    continuous_subtype_val.comp continuous_subtype_val
  have cx : Continuous x := ((FiberBundle.continuous_proj V.F V.E).comp cv).subtype_mk _
  refine ⟨{ toFun := f
            invFun := g
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun _ => rfl⟩
  · rintro ⟨a,z⟩
    simp [g,x,v,f]
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    change (⟨(x a).val,b (x a) ((b (x a)).symm (v a))⟩ : V.Total) = _
    rw [LinearEquiv.apply_symm_apply]
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have K := gl_eval (h.comp (continuous_fst (Y := R))) (continuous_subtype_val.comp continuous_snd)
    have L := from_std V e (continuous_subtype_val.comp continuous_fst)
      (fun a : e.baseSet × R => a.1.property) K
    simp only [Function.comp_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at L
    exact L
  · apply cx.prodMk
    apply Continuous.subtype_mk
    have K := to_std V e (fun a : S => (x a).property) cv
    have L := gl_eval ((gl_symm h).comp cx) K
    simp only [Function.comp_apply,LinearEquiv.symm_trans_apply,LinearEquiv.symm_apply_apply] at L
    exact L

/-- Change from one orthonormal frame to another on an overlap inside a
common ambient vector chart. The base map can be any parametrization. -/
lemma ortho_transition {x : Y → X} (hx : ∀ y, x y ∈ e.baseSet)
    (a b : ∀ y, Std 𝕜 V.rank ≃ₗ[𝕜] V.E (x y))
    (ha : Continuous fun y => (⟨x y,a y⟩ : Frame V))
    (hb : Continuous fun y => (⟨x y,b y⟩ : Frame V))
    (oa : ∀ y v w, m.inner (x y) (a y v) (a y w) = pairing v w)
    (ob : ∀ y v w, m.inner (x y) (b y v) (b y w) = pairing v w) :
    ∃ g : Y → isometryGroup 𝕜 V.rank, Continuous g ∧
      ∀ y v, b y ((g y).val v) = a y v := by
  let c y := coordinates V e (x y) (hx y)
  have H (d : ∀ y, Std 𝕜 V.rank ≃ₗ[𝕜] V.E (x y))
      (hd : Continuous fun y => (⟨x y,d y⟩ : Frame V)) :
      Continuous fun y => (d y).trans (c y) := by
    rw [continuous_induced_rng]
    exact ((chart_out V Frame.base (matrix V) e).comp (hd.subtype_mk hx)).snd
  have h : Continuous fun y => (a y).trans (b y).symm := by
    apply gl_cont
    intro v
    have K := gl_eval (gl_symm (H b hb)) (gl_eval (H a ha) (continuous_const (y := v)))
    simpa only [LinearEquiv.symm_trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply] using K
  have hg (y) : (a y).trans (b y).symm ∈ isometryGroup 𝕜 V.rank := by
    intro v w
    rw [← ob y]
    simp [oa]
  exact ⟨_,h.subtype_mk hg,fun y v => (b y).apply_symm_apply (a y v)⟩

end JointTopology.Bundles.Frames
