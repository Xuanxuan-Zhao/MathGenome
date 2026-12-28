import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjection
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameGram
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameMatrixModels
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FramePrincipalUpgrade
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.CoveringStructure
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.Frames
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.FreeProperQuotient
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.Frobenius
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.SmoothMaps
import Mathlib.Analysis.RCLike.Lemmas
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothGrass

noncomputable section
namespace JointTopology.Bundles.SmoothGrass
open Grass Frames
variable {K : Type} [RCLike K] {n : ℕ}

def emptyFrame (K : Type) [RCLike K] (N : ℕ) : Stiefel K 0 ↑N where
  eval := 0
  inj := fun _ _ _ => Subsingleton.elim _ _
  orth := ⟨0, WithTop.coe_le_coe.mpr (Nat.zero_le _), fun _ _ _ => rfl,
    by intro x y; simp [pairing]⟩

lemma frame_zero (a : Stiefel K 0 ↑n) : a = emptyFrame K n := by
  have h : a.eval = 0 := by
    ext x
    exact Fin.elim0 x
  obtain ⟨e,hi,ho⟩ := a
  change e = 0 at h
  subst e
  rfl

theorem rankZero : zeroStage := by
  intro N
  constructor
  · intro K _
    refine ⟨⟨⟨⟨emptyFrame K N⟩, frame_zero⟩⟩, ⟨⟨⟨spanMap (emptyFrame K N)⟩, ?_⟩⟩⟩
    rintro ⟨w, a, rfl⟩
    exact congrArg spanMap (frame_zero a)
  · refine ⟨⟨⟨orientedSpan (emptyFrame ℝ N)⟩, ?_⟩⟩
    intro x
    refine Quotient.inductionOn (s := rotationRel 0 ↑N) x ?_
    intro a
    exact congrArg orientedSpan (frame_zero a)

lemma column_mem (a : Projective.Frames1 K n) : columns a 0 ∈ (spanMap a).space :=
  ⟨_, rfl⟩

lemma nonzero (a : Projective.Frames1 K n) (i : Fin (n+1))
    (h : spanMap a ∈ Projective.domain i) : columns a 0 i.val ≠ 0 := by
  obtain ⟨v,hv,hne⟩ := h
  rw [Projective.frame_span, Submodule.mem_span_singleton] at hv
  obtain ⟨c,rfl⟩ := hv
  intro hz
  exact hne (by simp [hz])

lemma patch_eq (i : Fin (n+1)) :
    patch (K := K) (singleRow i) = Projective.domain i := by
  ext p
  constructor
  · rintro ⟨a,rfl,h⟩
    rw [Matrix.det_fin_one] at h
    exact ⟨_,column_mem a,h⟩
  · intro h
    obtain ⟨a,ha⟩ := p.represented
    have e : spanMap a = p := Projective.line_ext ha
    subst p
    refine ⟨a,rfl,?_⟩
    rw [Matrix.det_fin_one]
    exact nonzero a i h

theorem rankOne : affineAgreement := by
  intro K _ n d P i
  refine ⟨patch_eq i, ?_⟩
  intro a h
  rw [P.formula i _ _ (column_mem a) (nonzero a i h), P.coords.symm_apply_apply]
  funext j
  simp [normalized, Matrix.inv_subsingleton, Matrix.mul_diagonal, Ring.inverse_eq_inv,
    pivot, entries, singleRow, div_eq_mul_inv]
  exact Or.inl rfl

open SmoothManifolds.ModelData
open scoped Topology ContDiff

lemma lineCharts {d : ℕ} (P : Projective.Geometry K n d) (D : Geometry K (n+1) 1)
    (i : Fin (n+1)) :
    ∃ (c : ModelChart (dim K (n+1) 1) .euclidean (Projective.Lines K n))
      (e : (Fin n → Fin 1 → K) ≃L[ℝ] Euclidean (dim K (n+1) 1)),
      c ∈ D.model.smoothStructure.val ∧ c.source = Projective.domain i ∧
      ∀ p ∈ Projective.domain i, (c p).val =
        e (fun j _ => P.coords.symm (P.chart i p).val j) := by
  have hd : Disjoint (Set.range (singleRow i)) (Set.range i.succAboveEmb) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j,rfl⟩ ⟨k,hk⟩
    exact Fin.succAbove_ne i k hk
  obtain ⟨e,c,hc,hs,_,hf⟩ := D.graph (singleRow i) i.succAboveEmb hd
  rw [patch_eq] at hs
  refine ⟨c,e,hc,hs,?_⟩
  intro p hp
  obtain ⟨a,ha⟩ := p.represented
  have he : spanMap a = p := Projective.line_ext ha
  subst p
  rw [hf a (by rw [patch_eq]; exact hp), (rankOne P i).2 a hp]
  apply congrArg e
  funext j k
  rw [Subsingleton.elim k 0]
  rfl

theorem projectiveCompatible : compatible := by
  intro K _ n d P D
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨i,hx⟩ := P.covers x
    have h := hx
    rw [P.source] at h
    obtain ⟨c,e,hc,hs,hf⟩ := lineCharts P D i
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
      P.model.smoothStructure.property.1 D.model.smoothStructure.property.1 id x).2
    refine ⟨continuousAt_id,P.chart i,P.smooth i,c,hc,hx,hs.symm ▸ h,
      Set.univ,isOpen_univ,Set.mem_univ _,fun z => e (fun j _ => P.coords.symm z j),?_,?_⟩
    · apply ContDiff.contDiffOn
      fun_prop
    · filter_upwards [(Projective.domain_open i).mem_nhds h] with y hy
      exact (hf y hy).symm
  · intro x
    obtain ⟨i,hx⟩ := P.covers x
    have h := hx
    rw [P.source] at h
    obtain ⟨c,e,hc,hs,hf⟩ := lineCharts P D i
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
      D.model.smoothStructure.property.1 P.model.smoothStructure.property.1 id x).2
    refine ⟨continuousAt_id,c,hc,P.chart i,P.smooth i,hs.symm ▸ h,hx,
      Set.univ,isOpen_univ,Set.mem_univ _,fun z => P.coords (fun j => e.symm z j 0),?_,?_⟩
    · apply ContDiff.contDiffOn
      fun_prop
    · filter_upwards [(Projective.domain_open i).mem_nhds h] with y hy
      simp only [hf y hy, e.symm_apply_apply, P.coords.apply_symm_apply, id_eq]
  · intro i t ht
    rw [D.charts.formula _ _ (by rw [patch_eq]; exact ht), P.fiber _ _ ht]
    rfl

variable {N r : ℕ}
open Matrix

lemma entries_apply (a : Stiefel K r ↑N) (v : Std K r) :
    (entries a).mulVec v = fun i => a.eval v i.val := by
  let L : Std K r →ₗ[K] Std K N :=
    { toFun := fun w i => a.eval w i.val
      map_add' := by intros; simp; rfl
      map_smul' := by intros; simp; rfl }
  exact LinearMap.toMatrix'_mulVec L v

lemma eval_padded (a : Stiefel K r ↑N) (v : Std K r) (i : ℕ) :
    (if h : i < N then (entries a).mulVec v ⟨i,h⟩ else 0) = a.eval v i := by
  rw [entries_apply]
  split
  · rfl
  · next h =>
      obtain ⟨m,hm,hz,_⟩ := a.orth
      exact (hz v i ((WithTop.coe_le_coe.mp hm).trans (le_of_not_gt h))).symm

lemma entries_injective (a : Stiefel K r ↑N) : Function.Injective (entries a).mulVec := by
  intro v w h
  apply a.inj
  funext i
  rw [← eval_padded a v, ← eval_padded a w, h]

lemma entries_image (a : Stiefel K r ↑N) : imageSpace (entries a) = (spanMap a).space := by
  ext v
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨w,(funext (eval_padded a w)).symm⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,funext (eval_padded a w)⟩

lemma exists_pivot (A : Mat K N r) (ha : Function.Injective A.mulVec) :
    ∃ I : Fin r ↪ Fin N, (pivot I A).det ≠ 0 := by
  classical
  obtain ⟨ι,f,hf,hs,hl⟩ := exists_linearIndependent' K A.row
  let : Finite ι := hl.finite
  let : Fintype ι := Fintype.ofFinite ι
  have h : Fintype.card ι = r := by
    rw [← finrank_span_eq_card hl, hs, ← rank_eq_finrank_span_row, Matrix.rank,
      LinearMap.finrank_range_of_inj (show Function.Injective A.mulVecLin from ha),
      Module.finrank_pi, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq h).symm
  refine ⟨⟨f ∘ e, hf.comp e.injective⟩,?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← linearIndependent_row_iff_isUnit]
  exact hl.comp e e.injective

lemma patches_cover (p : Plane K r ↑N) : ∃ I, p ∈ patch I := by
  obtain ⟨w,⟨a,rfl⟩⟩ := p
  obtain ⟨I,h⟩ := exists_pivot _ (entries_injective a)
  exact ⟨I,a,rfl,h⟩

def restrictRows (I : Fin r ↪ Fin N) (p : Plane K r ↑N) : p.space →ₗ[K] Std K r where
  toFun v j := v.val (I j).val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma restrict_eval (I : Fin r ↪ Fin N) (a : Stiefel K r ↑N) (v : Std K r) :
    restrictRows I (spanMap a) (fiberEquiv a v) = (pivot I (entries a)).mulVec v := by
  funext i
  exact (congrFun (entries_apply a v) (I i)).symm

lemma restrict_inj (I : Fin r ↪ Fin N) (a : Stiefel K r ↑N) :
    Function.Injective (restrictRows I (spanMap a)) ↔ (pivot I (entries a)).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit,
    ← Matrix.mulVec_injective_iff]
  constructor
  · intro h x y he
    apply (fiberEquiv a).injective
    apply h
    rwa [restrict_eval, restrict_eval]
  · intro h x y he
    obtain ⟨u,rfl⟩ := (fiberEquiv a).surjective x
    obtain ⟨v,rfl⟩ := (fiberEquiv a).surjective y
    rw [restrict_eval, restrict_eval] at he
    exact congrArg _ (h he)

lemma patch_iff (I : Fin r ↪ Fin N) (a : Stiefel K r ↑N) :
    spanMap a ∈ patch I ↔ (pivot I (entries a)).det ≠ 0 := by
  refine ⟨?_, fun h => ⟨a,rfl,h⟩⟩
  rintro ⟨b,hb,h⟩
  rw [← restrict_inj, ← hb, restrict_inj]
  exact h

lemma fiber_chart (I : Fin r ↪ Fin N) (p : Plane K r ↑N) (h : p ∈ patch I) :
    ∃ e : p.space ≃ₗ[K] Std K r, ∀ v j, e v j = v.val (I j).val := by
  obtain ⟨a,rfl,ha⟩ := h
  have hi := (restrict_inj I a).mpr ha
  have hs : Function.Surjective (restrictRows I (spanMap a)) := by
    intro v
    refine ⟨fiberEquiv a (((pivot I (entries a))⁻¹).mulVec v),?_⟩
    rw [restrict_eval, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha), one_mulVec]
  exact ⟨LinearEquiv.ofBijective _ ⟨hi,hs⟩,fun _ _ => rfl⟩

open Topology

lemma span_quotient : IsQuotientMap (spanMap : Stiefel K r ↑N → Plane K r ↑N) := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro ⟨p,a,rfl⟩
  exact ⟨a,rfl⟩

lemma entries_cont : Continuous (entries : Stiefel K r ↑N → Mat K N r) := by
  have h : Continuous (columns : Stiefel K r ↑N → _) := continuous_induced_dom
  exact continuous_matrix fun i j => (continuous_apply i.val).comp ((continuous_apply j).comp h)

lemma pivot_cont (I : Fin r ↪ Fin N) :
    Continuous fun a : Stiefel K r ↑N => pivot I (entries a) :=
  entries_cont.matrix_submatrix I id

lemma patch_open (I : Fin r ↪ Fin N) : IsOpen (patch (K := K) I) := by
  apply span_quotient.isOpen_preimage.mp
  simp only [Set.preimage,patch_iff]
  exact isOpen_ne_fun (pivot_cont I).matrix_det continuous_const

lemma pivot_inverse_cont (I : Fin r ↪ Fin N) :
    Continuous fun a : spanMap ⁻¹' patch (K := K) I => (pivot I (entries a.val))⁻¹ := by
  apply continuous_iff_continuousAt.mpr
  intro a
  refine (continuousAt_matrix_inv (pivot I (entries a.val)) ?_).comp
    (f := fun b : spanMap ⁻¹' patch (K := K) I => pivot I (entries b.val))
    ((pivot_cont I).comp continuous_subtype_val).continuousAt
  simp only [funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ ((patch_iff I a.val).mp a.property)

def put (I : Fin r ↪ Fin N) (q : Plane K r ↑N × Std K r) : Tautological K r ↑N := by
  classical
  exact ⟨q.1, if h : q.1 ∈ patch I then (fiber_chart I q.1 h).choose.symm q.2 else 0⟩

lemma put_coord (I : Fin r ↪ Fin N) (p : Plane K r ↑N) (v : Std K r) (hp : p ∈ patch I) :
    restrictRows I p (put I (p,v)).vector = v := by
  classical
  let e := (fiber_chart I p hp).choose
  have he : ∀ w, restrictRows I p w = e w :=
    fun w => funext fun j => ((fiber_chart I p hp).choose_spec w j).symm
  simp only [put,dite_eq_left hp,he]
  exact e.apply_symm_apply v

lemma put_frame (I : Fin r ↪ Fin N) (a : Stiefel K r ↑N) (v : Std K r)
    (h : spanMap a ∈ patch I) : put I (spanMap a,v) =
    evaluate (a,((pivot I (entries a))⁻¹).mulVec v) := by
  have ha := (patch_iff I a).mp h
  apply congrArg (Tautological.mk (spanMap a))
  apply (restrict_inj I a).mpr ha
  change restrictRows I (spanMap a) (put I (spanMap a,v)).vector =
    restrictRows I (spanMap a) (fiberEquiv a (((pivot I (entries a))⁻¹).mulVec v))
  rw [put_coord I _ _ h, restrict_eval, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha), one_mulVec]

lemma put_cont (I : Fin r ↪ Fin N) :
    ContinuousOn (put (K := K) I) (patch I ×ˢ Set.univ) := by
  have hc : Continuous (fun z : patch (K := K) I × Std K r => put I (z.1.val,z.2)) := by
    apply (span_quotient.restrictPreimage_isOpen (patch_open I)).continuous_lift_prod_left
    have he : Continuous (evaluate : Stiefel K r ↑N × Std K r → Tautological K r ↑N) :=
      continuous_coinduced_rng
    exact (he.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (((pivot_inverse_cont I).comp continuous_fst).matrix_mulVec continuous_snd))).congr
        fun z => (put_frame I z.1.val z.2 z.1.property).symm
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact hc.comp ((Continuous.subtype_mk (continuous_subtype_val.fst) (fun z => z.property.1)).prodMk
    continuous_subtype_val.snd)

lemma taut_base_cont : Continuous (Tautological.base : Tautological K r ↑N → Plane K r ↑N) :=
  continuous_coinduced_dom.mpr (span_quotient.continuous.comp continuous_fst)

lemma taut_coord_cont (I : Fin r ↪ Fin N) :
    Continuous (fun t : Tautological K r ↑N => restrictRows I t.base t.vector) := by
  apply continuous_coinduced_dom.mpr
  exact (((pivot_cont I).comp continuous_fst).matrix_mulVec continuous_snd).congr
    fun z => (restrict_eval I z.1 z.2).symm

def tautChart (I : Fin r ↪ Fin N) :
    OpenPartialHomeomorph (Tautological K r ↑N) (Plane K r ↑N × Std K r) where
  toFun t := (t.base,restrictRows I t.base t.vector)
  invFun := put I
  source := Tautological.base ⁻¹' patch I
  target := patch I ×ˢ Set.univ
  map_source' _ h := ⟨h,Set.mem_univ _⟩
  map_target' _ h := h.1
  left_inv' := by
    rintro ⟨p,v⟩ h
    change p ∈ patch I at h
    obtain ⟨a,rfl,ha⟩ := h
    apply congrArg (Tautological.mk (spanMap a))
    apply (restrict_inj I a).mpr ha
    exact put_coord I _ _ ⟨a,rfl,ha⟩
  right_inv' := by
    rintro ⟨p,v⟩ h
    exact Prod.ext rfl (put_coord I _ _ h.1)
  open_source := (patch_open I).preimage taut_base_cont
  open_target := (patch_open I).prod isOpen_univ
  continuousOn_toFun := (taut_base_cont.prodMk (taut_coord_cont I)).continuousOn
  continuousOn_invFun := put_cont I


open SmoothManifolds.FrameData SmoothManifolds.BundleData

lemma complementaryRows (I : Fin r ↪ Fin N) :
    ∃ J : Fin (N-r) ↪ Fin N, Disjoint (Set.range I) (Set.range J) ∧
      ∀ i, i ∈ Set.range I ∨ i ∈ Set.range J := by
  classical
  let s := (Set.range I)ᶜ
  have hc : Fintype.card s = N-r := by
    unfold s
    rw [Fintype.card_compl_set, Fintype.card_range I, Fintype.card_fin, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩,
    Set.disjoint_left.mpr ?_,?_⟩
  · rintro _ hi ⟨j,rfl⟩
    exact (e j).property hi
  · intro i
    by_cases h : i ∈ Set.range I
    · exact Or.inl h
    · obtain ⟨j,hj⟩ := e.surjective ⟨i,h⟩
      exact Or.inr ⟨j,congrArg Subtype.val hj⟩

lemma put_entry (I : Fin r ↪ Fin N) (a : Stiefel K r ↑N)
    (ha : spanMap a ∈ patch I) (v : Std K r) (i : Fin N) :
    (put I (spanMap a,v)).vector.val i.val =
      (normalized I (entries a)).mulVec v i := by
  rw [put_frame I a v ha, normalized, ← mulVec_mulVec, entries_apply]
  rfl

lemma graph_transition {d : ℕ} (S : Manifold d .euclidean (Plane K r ↑N))
    (I L : Fin r ↪ Fin N) (v : Std K r)
    (graph : ∀ J : Fin (N-r) ↪ Fin N, Disjoint (Set.range I) (Set.range J) →
      ∃ (e : (Fin (N-r) → Fin r → K) ≃L[ℝ] Euclidean d)
        (c : ModelChart d .euclidean (Plane K r ↑N)),
      c ∈ S.smoothStructure.val ∧ c.source = patch I ∧ c.target = Set.univ ∧
      ∀ a : Stiefel K r ↑N, spanMap a ∈ patch I →
        (c (spanMap a)).val = e (fun i j => normalized I (entries a) (J i) j)) :
    SmoothOnBase S (fun x => (tautChart L ((tautChart I).symm (x,v))).2)
      (patch I) := by
  obtain ⟨J,hJ,cover⟩ := complementaryRows I
  obtain ⟨e,c,hc,hs,_,hf⟩ := graph J hJ
  intro p hp
  have hx : p ∈ c.source := hs.symm ▸ hp
  have hchart : VectorSmoothAt S.smoothStructure.val (fun y => (c y).val) p := by
    refine ⟨continuous_subtype_val.continuousAt.comp (c.continuousAt hx),?_⟩
    intro b hb hpb
    exact SmoothManifolds.chartContDiffAt_of_compatible
      (S.smoothStructure.property.1.2 b hb c hc) hpb hx
  apply VectorSmoothAt.pi
  intro j
  change VectorSmoothAt _ (fun x => (put I (x,v)).vector.val (L j).val) p
  rcases cover (L j) with ⟨i,hi⟩ | ⟨i,hi⟩
  · refine (VectorSmoothAt.const _ (v i) _).congr ?_
    filter_upwards [(patch_open I).mem_nhds hp] with y hy
    rw [← hi]
    exact (congrFun (put_coord I y v hy) i).symm
  · let F : Euclidean d → K := fun z => ∑ k, e.symm z i k * v k
    have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
      unfold F
      fun_prop
    refine (hchart.postcomp hF).congr ?_
    filter_upwards [(patch_open I).mem_nhds hp] with y hy
    obtain ⟨a,rfl⟩ := span_quotient.surjective y
    unfold F
    rw [hf a hy,e.symm_apply_apply,← hi,put_entry I a hy]
    rfl


open private unitVec length pointwise smoothLength smoothForm invAt from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameGram

def flagSpace (u : Fin r → Std K N) (k : ℕ) :=
  Submodule.span K {v | ∃ j : Fin r, j.val < k ∧ v = u j}

lemma flag_eq (A : Mat K N r) (w : Fin r → Std K r) (b : GeneralLinear K r)
    (s : Fin r → K) (hs : ∀ i, s i ≠ 0)
    (c : Fin r → Fin r → K)
    (hw : ∀ i, w i = unitVec i - ∑ j ∈ Finset.Iio i, c i j • w j)
    (hb : ∀ i, b (unitVec i) = (s i)⁻¹ • w i) (k : ℕ) :
    flagSpace (fun j => A.mulVec (b (unitVec j))) k = flagSpace A.col k := by
  let L := A.mulVecLin
  have col (i : Fin r) : L (unitVec i) = A.col i := mulVec_single_one A i
  have terms (W : Submodule K (Std K N)) (i : Fin r)
      (hh : ∀ j, j < i → L (w j) ∈ W) :
      L (∑ j ∈ Finset.Iio i, c i j • w j) ∈ W := by
    rw [map_sum]
    apply W.sum_mem
    intro j hj
    rw [map_smul]
    exact W.smul_mem _ (hh j (Finset.mem_Iio.mp hj))
  apply le_antisymm
  · have hwk (i : Fin r) (hi : i.val < k) : L (w i) ∈ flagSpace A.col k := by
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        rw [hw i,map_sub,col]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨i,hi,rfl⟩)
          (terms _ i fun j hj => ih j hj (lt_trans hj hi))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change L (b (unitVec i)) ∈ _
    rw [hb,map_smul]
    exact Submodule.smul_mem _ _ (hwk i hi)
  · let W := flagSpace (fun j => A.mulVec (b (unitVec j))) k
    have hwk (i : Fin r) (hi : i.val < k) : L (w i) ∈ W := by
      have h : L (b (unitVec i)) ∈ W := Submodule.subset_span ⟨i,hi,rfl⟩
      rw [hb,map_smul] at h
      simpa only [smul_inv_smul₀ (hs i)] using W.smul_mem (s i) h
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [← col,sub_eq_iff_eq_add.mp (hw i).symm,map_add]
    exact W.add_mem (hwk i hi) (terms W i fun j hj => hwk j (lt_trans hj hi))


section Images
variable {Y : Type} [TopologicalSpace Y] {m : ℕ}
  (M : Manifold m .euclidean Y) (A : Y → Mat K N r)
  (hA : ∀ i j, SmoothOnBase M (fun y => A y i j) Set.univ)
  (hinj : ∀ y, Function.Injective (A y).mulVec)

def padMap (K : Type) [RCLike K] (N : ℕ) : Std K N →ₗ[K] (ℕ → K) where
  toFun v i := if h : i < N then v ⟨i,h⟩ else 0
  map_add' := by intros; ext; simp; split <;> simp
  map_smul' := by intros; ext; simp

lemma padMap_apply (v : Std K N) (i : Fin N) : padMap K N v i.val = v i :=
  dite_eq_left i.isLt

lemma padMap_injective : Function.Injective (padMap K N) := by
  intro u v h
  funext i
  rw [← padMap_apply u i, ← padMap_apply v i, h]

include hA in
lemma smooth_mulVec (v : Y → Std K r) (hv : SmoothOnBase M v Set.univ) (i : Fin N) :
    SmoothOnBase M (fun y => (A y).mulVec (v y) i) Set.univ := by
  intro p hp
  unfold Matrix.mulVec dotProduct
  apply VectorSmoothAt.sum
  intro j
  have hj := VectorSmoothAt.postcomp (hv p hp)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => K) j).contDiff
  exact (VectorSmoothAt.prod (hA i j p hp) hj).postcomp contDiff_mul

open scoped InnerProductSpace in
lemma positive_pair (v : Std K N) (hv : v ≠ 0) : 0 < RCLike.re (pairing v v) := by
  let x : EuclideanSpace K (Fin N) := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
  have he : pairing v v = ⟪x,x⟫_K := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  exact (re_inner_self_pos (𝕜 := K)).mpr hx

/-- Track the triangular Gram–Schmidt recurrence together with smoothness. This preserves the flag of initial columns required by the projected-frame charts. -/
lemma adapted_basis (H : Y → Std K r → Std K r → K)
    (hs : ∀ y ∈ Set.univ, ∀ v w, star (H y v w) = H y w v)
    (ha : ∀ y ∈ Set.univ, ∀ u v w, H y u (v+w) = H y u v + H y u w)
    (hm : ∀ y ∈ Set.univ, ∀ u (c : K) v, H y u (c • v) = c * H y u v)
    (hp : ∀ y ∈ Set.univ, ∀ v, v ≠ 0 → 0 < RCLike.re (H y v v))
    (hh : ∀ v w, SmoothOnBase M (fun y => H y v w) Set.univ) :
    ∃ b : Y → GeneralLinear K r,
      (∀ y ∈ Set.univ, ∀ v w, H y (b y v) (b y w) = pairing v w) ∧
      (∀ i, SmoothOnBase M (fun y => b y (unitVec i)) Set.univ) ∧
      ∀ y k, flagSpace (fun j => (A y).mulVec (b y (unitVec j))) k =
        flagSpace (A y).col k := by
  classical
  choose w b hn hw hb ho using fun y => pointwise (H y) (hs y trivial)
    (ha y trivial) (hm y trivial) (hp y trivial)
  let l := fun i y => length (H y) (w y i)
  let U := Set.univ (α := Y)
  have sm (i : Fin r) : SmoothOnBase M (fun y => w y i) U := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro p h
      let term := fun (j : ↥(Finset.Iio i)) y =>
        (H y (w y j.val) (unitVec i) / l j.val y ^ 2) • w y j.val
      have ht (j : ↥(Finset.Iio i)) : VectorSmoothAt M.smoothStructure.val (term j) p := by
        have hj := ih j.val (Finset.mem_Iio.mp j.property)
        have num := smoothForm isOpen_univ hs ha hm hh hj
          (fun z _ => VectorSmoothAt.const _ (unitVec i) z)
        have dl : SmoothOnBase M (l j.val) U := smoothLength
          (smoothForm isOpen_univ hs ha hm hh hj hj) (fun y _ => hn y j.val)
        have di := invAt (S := M) (VectorSmoothAt.postcomp (dl p h)
          (h := fun z : K => z^2) (contDiff_id.pow 2)) (pow_ne_zero 2 (hn p j.val))
        simp only [term,div_eq_mul_inv]
        exact ((VectorSmoothAt.prod (num p h) di).postcomp contDiff_mul |>.prod
          (hj p h)).postcomp contDiff_smul
      have hsum := VectorSmoothAt.sum ht
      refine ((VectorSmoothAt.const _ (unitVec i) p |>.prod hsum).postcomp
        (h := fun z => z.1 - z.2) (contDiff_fst.sub contDiff_snd)).congr ?_
      exact Filter.Eventually.of_forall fun y => by
        change unitVec i - ∑ j, term j y = w y i
        rw [hw y i]
        exact congrArg (unitVec i - ·) (Finset.sum_attach (Finset.Iio i)
          (fun j => (H y (w y j) (unitVec i) / l j y ^ 2) • w y j))
  refine ⟨b,fun y _ => ho y,?_,?_⟩
  · intro i p h
    have dl : SmoothOnBase M (l i) U := smoothLength
      (smoothForm isOpen_univ hs ha hm hh (sm i) (sm i)) (fun y _ => hn y i)
    have di := invAt (S := M) (f := l i) (dl p h) (hn p i)
    exact ((di.prod (sm i p h)).postcomp contDiff_smul).congr
      (Filter.Eventually.of_forall fun y => (hb y i).symm)
  · intro y k
    exact flag_eq (A y) (w y) (b y) (fun i => l i y) (hn y)
      (fun i j => H y (w y j) (unitVec i) / l j y ^ 2) (hw y) (hb y) k

include hA hinj in
lemma smooth_flag :
    ∃ a : Y → Stiefel K r ↑N,
      (∀ i j, SmoothOnBase M (fun y => entries (a y) i j) Set.univ) ∧
      (∀ y, (spanMap (a y)).space = imageSpace (A y)) ∧
      ∀ y k, flagSpace (entries (a y)).col k = flagSpace (A y).col k := by
  let H := fun y (v w : Std K r) => pairing ((A y).mulVec v) ((A y).mulVec w)
  have hs (y) (_ : y ∈ Set.univ) (u v : Std K r) : star (H y u v) = H y v u := by
    simp [H,pairing,star_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have ha (y) (_ : y ∈ Set.univ) (u v w : Std K r) :
      H y u (v+w) = H y u v + H y u w := by
    simp [H,pairing,mulVec_add,mul_add,Finset.sum_add_distrib]
  have hm (y) (_ : y ∈ Set.univ) (u : Std K r) (c : K) (v : Std K r) :
      H y u (c • v) = c * H y u v := by
    simp only [H,pairing,mulVec_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hp (y) (_ : y ∈ Set.univ) (v : Std K r) (hv : v ≠ 0) :
      0 < RCLike.re (H y v v) :=
    positive_pair _ (fun h => hv (hinj y (h.trans (mulVec_zero _).symm)))
  have hh (v w : Std K r) : SmoothOnBase M (fun y => H y v w) Set.univ := by
    intro p h
    have f (u : Std K r) (i : Fin N) : VectorSmoothAt M.smoothStructure.val
        (fun y => (A y).mulVec u i) p :=
      smooth_mulVec M A hA (fun _ => u) (fun q _ => VectorSmoothAt.const _ u q) i p h
    unfold H pairing
    apply VectorSmoothAt.sum
    intro i
    exact ((VectorSmoothAt.postcomp (h := (RCLike.conjCLE : K ≃L[ℝ] K)) (f v i)
      (RCLike.conjCLE : K ≃L[ℝ] K).toContinuousLinearMap.contDiff).prod (f w i)).postcomp contDiff_mul
  obtain ⟨b,hb,hbs,hflag⟩ := adapted_basis M A H hs ha hm hp hh
  let a : Y → Stiefel K r ↑N := fun y => {
    eval := (padMap K N).comp ((A y).mulVecLin.comp (b y).toLinearMap)
    inj := padMap_injective.comp ((hinj y).comp (b y).injective)
    orth := by
      refine ⟨N, le_rfl, ?_, ?_⟩
      · intro v i hi
        simp [padMap,Nat.not_lt.mpr hi]
      · intro v w
        simp only [LinearMap.comp_apply,padMap_apply]
        exact hb y (Set.mem_univ _) v w }
  refine ⟨a,?_,?_,?_⟩
  · intro i j
    have he (y : Y) : entries (a y) i j =
        (A y).mulVec (b y (Pi.single j 1)) i := padMap_apply _ i
    simp_rw [he]
    exact smooth_mulVec M A hA _ (hbs j) i
  · intro y
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨_,⟨b y w,rfl⟩,rfl⟩
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      obtain ⟨u,rfl⟩ := (b y).surjective w
      exact ⟨u,rfl⟩

  · intro y k
    have e : (entries (a y)).col = fun j => (A y).mulVec (b y (unitVec j)) := by
      funext j i
      exact padMap_apply _ i
    rw [e]
    exact hflag y k

include hA hinj in
lemma smooth_orthonormalization :
    ∃ a : Y → Stiefel K r ↑N,
      (∀ i j, SmoothOnBase M (fun y => entries (a y) i j) Set.univ) ∧
      ∀ y, (spanMap (a y)).space = imageSpace (A y) := by
  obtain ⟨a,ha,he,_⟩ := smooth_flag M A hA hinj
  exact ⟨a,ha,he⟩

include hA hinj in
theorem smooth_image {d : ℕ} (S : Manifold d .euclidean (Plane K r ↑N))
    (C : Charts S spanMap id (MonoidHom.id (isometryGroup K r))
      Tautological.base (fun t => t.vector.val)) :
    ∃ f, IsSmooth M S f ∧ ∀ y, (f y).space = imageSpace (A y) := by
  obtain ⟨a,ha,he⟩ := smooth_orthonormalization M A hA hinj
  refine ⟨spanMap ∘ a,?_,he⟩
  have hs := C.bundle.smooth_proj
  rw [C.projection] at hs
  exact SmoothManifolds.manifoldContDiff_comp _ _ _ _
    C.bundle.totalManifold.smoothStructure.property.1.1 _ _ ((C.test M a).mpr ha) hs

end Images

section Graph
open SmoothManifolds.FreeProperQuotient
variable {d : ℕ}

lemma continuous_image (A : Euclidean d → Mat K N r)
    (hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun y => A y i j))
    (hinj : ∀ y, Function.Injective (A y).mulVec) :
    ∃ f : Euclidean d → Plane K r ↑N, Continuous f ∧ ∀ y, (f y).space = imageSpace (A y) := by
  let M := euclideanManifold d
  obtain ⟨c,hc,hs,_,he⟩ := euclideanManifold_identity d
  have hid (p : Euclidean d) : VectorSmoothAt M.smoothStructure.val id p := by
    refine ⟨continuousAt_id,?_⟩
    intro b hb hpb
    have hx : p ∈ c.source := hs.symm ▸ Set.mem_univ _
    have h := SmoothManifolds.chartContDiffAt_of_compatible
      (M.smoothStructure.property.1.2 b hb c hc) hpb hx
    simp only [SmoothManifolds.ChartContDiffAt,SmoothManifolds.MapData.ChartContDiffAt,
      he,id_eq] at h
    exact h
  obtain ⟨a,ha,h⟩ := smooth_orthonormalization M A
    (fun i j p _ => (hid p).postcomp (hA i j)) hinj
  refine ⟨spanMap ∘ a,span_quotient.continuous.comp ?_,h⟩
  apply continuous_induced_rng.mpr
  refine continuous_pi fun j => continuous_pi fun i => ?_
  change Continuous fun y => (a y).eval (Pi.single j 1) i
  simp_rw [← eval_padded (a _) _ i]
  by_cases hi : i < N
  · simp only [dite_eq_left hi]
    rw [show (fun y => (entries (a y)).mulVec (Pi.single j 1) ⟨i,hi⟩) =
      (fun y => entries (a y) ⟨i,hi⟩ j) by funext y; simp]
    exact continuous_iff_continuousAt.mpr fun p => (ha _ _ p (Set.mem_univ p)).1
  · simp only [dite_eq_right hi]
    exact continuous_const

variable (I : Fin r ↪ Fin N) (J : Fin (N-r) ↪ Fin N)

lemma rows_cover (hd : Disjoint (Set.range I) (Set.range J)) (i : Fin N) :
    i ∈ Set.range I ∨ i ∈ Set.range J := by
  classical
  have h : Set.range J = (Set.range I)ᶜ := by
    apply Set.eq_of_subset_of_ncard_le (fun _ hx => Set.disjoint_right.mp hd hx)
    change (Set.range I)ᶜ.ncard ≤ (Set.range J).ncard
    rw [← Set.fintypeCard_eq_ncard,← Set.fintypeCard_eq_ncard,Fintype.card_compl_set,
      Fintype.card_range I,Fintype.card_range J,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  rw [h]
  exact Classical.em _

def graphMatrix (z : Fin (N-r) → Fin r → K) : Mat K N r := by
  classical
  exact Matrix.of fun i j => if h : i ∈ Set.range I then (1 : Mat K r r) h.choose j
    else if l : i ∈ Set.range J then z l.choose j else 0

lemma graph_top (z : Fin (N-r) → Fin r → K) (i j : Fin r) :
    graphMatrix I J z (I i) j = (1 : Mat K r r) i j := by
  classical
  have h : I i ∈ Set.range I := ⟨i,rfl⟩
  simp only [graphMatrix,of_apply,dite_eq_left h]
  exact congrArg (fun t => (1 : Mat K r r) t j) (I.injective h.choose_spec)

lemma graph_bottom (hd : Disjoint (Set.range I) (Set.range J))
    (z : Fin (N-r) → Fin r → K) (i : Fin (N-r)) (j : Fin r) :
    graphMatrix I J z (J i) j = z i j := by
  classical
  have h : J i ∈ Set.range J := ⟨i,rfl⟩
  have hn : J i ∉ Set.range I := Set.disjoint_right.mp hd h
  simp only [graphMatrix,of_apply,dite_eq_right hn,dite_eq_left h,J.injective h.choose_spec]

lemma graph_apply (z : Fin (N-r) → Fin r → K) (v : Std K r) (i : Fin r) :
    (graphMatrix I J z).mulVec v (I i) = v i := by
  change (fun j => graphMatrix I J z (I i) j) ⬝ᵥ v = _
  simp_rw [graph_top]
  exact congrFun (one_mulVec v) i

lemma graph_image (e : (Fin (N-r) → Fin r → K) ≃L[ℝ] Euclidean d) :
    ∃ f : Euclidean d → Plane K r ↑N, Continuous f ∧
      ∀ y, (f y).space = imageSpace (graphMatrix I J (e.symm y)) := by
  apply continuous_image
  · intro i j
    classical
    by_cases h : i ∈ Set.range I
    · simp only [graphMatrix,of_apply,dite_eq_left h]; exact contDiff_const
    by_cases l : i ∈ Set.range J
    · simp only [graphMatrix,of_apply,dite_eq_right h,dite_eq_left l]; fun_prop
    · simp only [graphMatrix,of_apply,dite_eq_right h,dite_eq_right l]; exact contDiff_const
  · intro y u v huv
    funext i
    simpa only [graph_apply] using congrFun huv (I i)

def readGraph (p : Plane K r ↑N) : Fin (N-r) → Fin r → K :=
  fun i j => (put I (p,Pi.single j 1)).vector.val (J i).val

lemma read_frame (a : Stiefel K r ↑N) (ha : spanMap a ∈ patch I) :
    readGraph I J (spanMap a) = fun i j => normalized I (entries a) (J i) j := by
  funext i j
  rw [readGraph, put_entry I a ha, mulVec_single_one]
  rfl

lemma read_cont : ContinuousOn (readGraph (K := K) I J) (patch I) := by
  rw [span_quotient.continuousOn_isOpen_iff (patch_open I)]
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h := (entries_cont.comp continuous_subtype_val).matrix_mul
    (pivot_inverse_cont (K := K) I)
  refine Continuous.congr (continuous_pi fun i => continuous_pi fun j =>
    h.matrix_elem (J i) j) ?_
  intro a
  exact (read_frame I J a.val a.property).symm

lemma read_image (hd : Disjoint (Set.range I) (Set.range J))
    (p : Plane K r ↑N) (hp : p ∈ patch I) :
    imageSpace (graphMatrix I J (readGraph I J p)) = p.space := by
  obtain ⟨a,rfl,ha⟩ := hp
  have h : graphMatrix I J (readGraph I J (spanMap a)) = normalized I (entries a) := by
    ext i j
    rcases rows_cover I J hd i with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · rw [graph_top]
      exact (congrArg (fun B : Mat K r r => B k j)
        (mul_nonsing_inv (pivot I (entries a)) (isUnit_iff_ne_zero.mpr ha))).symm
    · rw [graph_bottom I J hd,read_frame I J a ⟨a,rfl,ha⟩]
  rw [h,← entries_image a]
  unfold imageSpace
  apply congrArg (fun W : Submodule K (Std K N) => W.map (padMap K N))
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,mulVec_mulVec w (entries a) (pivot I (entries a))⁻¹⟩
  · rintro ⟨w,rfl⟩
    refine ⟨(pivot I (entries a)).mulVec w,?_⟩
    change (normalized I (entries a)).mulVec _ = (entries a).mulVec w
    rw [normalized,mulVec_mulVec,Matrix.mul_assoc,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),Matrix.mul_one]

lemma image_read (hd : Disjoint (Set.range I) (Set.range J))
    (p : Plane K r ↑N) (z : Fin (N-r) → Fin r → K)
    (hp : p.space = imageSpace (graphMatrix I J z)) :
    p ∈ patch I ∧ readGraph I J p = z := by
  let g := fun v => padMap K N ((graphMatrix I J z).mulVec v)
  have rep (x : p.space) : ∃ v, g v = x.val := by
    have hx := hp.le x.property
    obtain ⟨_,⟨v,rfl⟩,h⟩ := hx
    exact ⟨v,h⟩
  have coord (v : Std K r) (i : Fin r) : g v (I i).val = v i :=
    (padMap_apply _ _).trans (graph_apply I J z v i)
  have he (x : p.space) : g (restrictRows I p x) = x.val := by
    obtain ⟨v,hv⟩ := rep x
    have hr : restrictRows I p x = v := by
      funext i
      change x.val (I i).val = _
      rw [← hv,coord]
    rwa [hr]
  have h : p ∈ patch I := by
    have hinj : Function.Injective (restrictRows I p) := by
      intro x y h
      exact Subtype.ext ((he x).symm.trans ((congrArg g h).trans (he y)))
    obtain ⟨a,rfl⟩ := span_quotient.surjective p
    exact (patch_iff I a).mpr ((restrict_inj I a).mp hinj)
  refine ⟨h,?_⟩
  funext i j
  have hx := he (put I (p,Pi.single j 1)).vector
  rw [put_coord I _ _ h] at hx
  unfold readGraph
  rw [← hx]
  unfold g
  rw [padMap_apply,mulVec_single_one]
  exact graph_bottom I J hd z i j

lemma graph_chart (hd : Disjoint (Set.range I) (Set.range J))
    (e : (Fin (N-r) → Fin r → K) ≃L[ℝ] Euclidean d) :
    ∃ c : ModelChart d .euclidean (Plane K r ↑N),
      c.source = patch I ∧ c.target = Set.univ ∧
      (∀ p, (c p).val = e (readGraph I J p)) ∧
      ∀ x, (c.symm x).space = imageSpace (graphMatrix I J (e.symm x.val)) := by
  obtain ⟨f,hf,he⟩ := graph_image I J e
  let c : ModelChart d .euclidean (Plane K r ↑N) := {
    toFun := fun p => ⟨e (readGraph I J p),Set.mem_univ _⟩
    invFun := fun x => f x.val
    source := patch I
    target := Set.univ
    map_source' := fun _ _ => Set.mem_univ _
    map_target' := fun x _ => (image_read I J hd _ _ (he x.val)).1
    left_inv' := by
      intro p hp
      have h : (f (e (readGraph I J p))).space = p.space := by
        rw [he,e.symm_apply_apply,read_image I J hd p hp]
      change f (e (readGraph I J p)) = p
      generalize f (e (readGraph I J p)) = q at *
      cases p
      cases q
      congr
    right_inv' := by
      intro x _
      apply Subtype.ext
      change e (readGraph I J (f x.val)) = x.val
      rw [(image_read I J hd _ _ (he x.val)).2,e.apply_symm_apply]
    open_source := patch_open I
    open_target := isOpen_univ
    continuousOn_toFun := continuousOn_iff_continuous_domRestrict.mpr
      (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp
        (e.continuous.comp_continuousOn (read_cont I J))) _)
    continuousOn_invFun := (hf.comp continuous_subtype_val).continuousOn }
  exact ⟨c,rfl,rfl,fun _ => rfl,fun x => he x.val⟩

end Graph
end JointTopology.Bundles.SmoothGrass

namespace JointTopology.Bundles.SmoothGrass
open Grass Frames Matrix SmoothManifolds.ModelData SmoothManifolds.BundleData
open Topology SmoothManifolds.FrameData
open scoped ContDiff
variable {K : Type} [RCLike K] {N r d : ℕ}

/-- On a pivot patch, solving for the vector with prescribed pivot entries gives the normalized matrix, even when the input is not orthonormal. -/
lemma read_general (I : Fin r ↪ Fin N) (J : Fin (N-r) ↪ Fin N)
    (p : Plane K r ↑N) (hp : p ∈ patch I) (A : Mat K N r)
    (hi : Function.Injective A.mulVec) (he : p.space = imageSpace A) :
    (pivot I A).det ≠ 0 ∧ readGraph I J p = fun i j => normalized I A (J i) j := by
  obtain ⟨a,rfl,ha⟩ := hp
  have hm (v : Std K r) : padMap K N (A.mulVec v) ∈ (spanMap a).space :=
    he.ge (show padMap K N (A.mulVec v) ∈ imageSpace A from ⟨_,⟨v,rfl⟩,rfl⟩)
  let u := fun v => (⟨_,hm v⟩ : (spanMap a).space)
  have hu (v) : restrictRows I (spanMap a) (u v) = (pivot I A).mulVec v :=
    funext fun i => padMap_apply (A.mulVec v) (I i)
  have h := (restrict_inj I a).mpr ha
  have hd : (pivot I A).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit,
      ← Matrix.mulVec_injective_iff]
    intro v w e
    rw [← hu,← hu] at e
    exact hi (padMap_injective (congrArg Subtype.val (h e)))
  refine ⟨hd,?_⟩
  funext i j
  let v : Std K r := Pi.single j 1
  have eq : (put I (spanMap a,v)).vector = u ((pivot I A)⁻¹ *ᵥ v) := by
    apply h
    rw [put_coord I _ _ ⟨a,rfl,ha⟩,hu,mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]
  change (put I (spanMap a,v)).vector.val (J i).val = _
  rw [eq]
  change padMap K N (A *ᵥ ((pivot I A)⁻¹ *ᵥ Pi.single j 1)) (J i).val = _
  rw [padMap_apply,mulVec_mulVec,mulVec_single_one]
  rfl

section Calculus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma det_smooth (A : E → Mat K r r)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)) :
    ContDiff ℝ ∞ (fun z => (A z).det) := by
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  exact contDiff_const.mul (contDiff_prod fun i _ => hA (σ i) i)

lemma inverse_smooth (A : E → Mat K r r)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)) (i j : Fin r) :
    ContDiffOn ℝ ∞ (fun z => (A z)⁻¹ i j) {z | (A z).det ≠ 0} := by
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,adjugate_apply]
  refine ((det_smooth A hA).contDiffOn.inv (fun _ h => h)).mul
    (det_smooth (fun z => (A z).updateRow j (Pi.single i 1)) ?_).contDiffOn
  intro a b
  by_cases ha : a = j
  · subst a; simp; exact contDiff_const
  · simp only [Matrix.updateRow_ne ha]; exact hA _ _

lemma normalized_smooth (I : Fin r ↪ Fin N) (A : E → Mat K N r)
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)) (i : Fin N) (j : Fin r) :
    ContDiffOn ℝ ∞ (fun z => normalized I (A z) i j) {z | (pivot I (A z)).det ≠ 0} := by
  simp only [normalized,Matrix.mul_apply]
  apply ContDiffOn.sum
  intro k _
  exact (hA i k).contDiffOn.mul
    (inverse_smooth (fun z => pivot I (A z)) (fun l b => hA (I l) b) k j)
end Calculus

abbrev Rows (N r : ℕ) := {p : (Fin r ↪ Fin N) × (Fin (N-r) ↪ Fin N) //
  Disjoint (Set.range p.1) (Set.range p.2)}

def modelEquiv (K : Type) [RCLike K] (N r : ℕ) :
    (Fin (N-r) → Fin r → K) ≃L[ℝ] Euclidean (dim K N r) :=
  (LinearEquiv.ofFinrankEq _ _ (by
    simp [Euclidean,dim,Module.finrank_pi_fintype,mul_assoc])).toContinuousLinearEquiv

abbrev graphChart (K : Type) [RCLike K] (u : Rows N r) :=
  (graph_chart u.val.1 u.val.2 u.property (modelEquiv K N r)).choose

lemma graph_spec (K : Type) [RCLike K] (u : Rows N r) :
    (graphChart K u).source = patch u.val.1 ∧ (graphChart K u).target = Set.univ ∧
    (∀ p, (graphChart K u p).val = modelEquiv K N r (readGraph u.val.1 u.val.2 p)) ∧
    ∀ x, ((graphChart K u).symm x).space =
      imageSpace (graphMatrix u.val.1 u.val.2 ((modelEquiv K N r).symm x.val)) :=
  (graph_chart u.val.1 u.val.2 u.property (modelEquiv K N r)).choose_spec

lemma matrix_smooth (I : Fin r ↪ Fin N) (J : Fin (N-r) ↪ Fin N)
    (e : (Fin (N-r) → Fin r → K) ≃L[ℝ] Euclidean d) (i : Fin N) (j : Fin r) :
    ContDiff ℝ ∞ (fun z => graphMatrix I J (e.symm z) i j) := by
  classical
  by_cases h : i ∈ Set.range I
  · simp only [graphMatrix,of_apply,dite_eq_left h]; exact contDiff_const
  by_cases l : i ∈ Set.range J
  · simp only [graphMatrix,of_apply,dite_eq_right h,dite_eq_left l]; fun_prop
  · simp only [graphMatrix,of_apply,dite_eq_right h,dite_eq_right l]; exact contDiff_const

/-- The ambient extension on an overlap is defined wherever the new pivot is invertible. -/
lemma graph_change (K : Type) [RCLike K] (u v : Rows N r) :
    SmoothManifolds.AtlasData.ContDiffOnModel ⊤ ((graphChart K u).symm.trans (graphChart K v))
      ((graphChart K u).symm.trans (graphChart K v)).source := by
  let e := modelEquiv K N r
  let A := fun z => graphMatrix u.val.1 u.val.2 (e.symm z)
  have hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j) := matrix_smooth _ _ e
  have hi (z) : Function.Injective (A z).mulVec := by
    intro a b hab
    funext i
    simpa only [A,graph_apply] using congrFun hab (u.val.1 i)
  have calcChart (x) (hx : x ∈ ((graphChart K u).symm.trans (graphChart K v)).source) :=
    read_general v.val.1 v.val.2 ((graphChart K u).symm x)
      (by rw [← (graph_spec K v).1]; exact hx.2) (A x.val) (hi x.val)
      ((graph_spec K u).2.2.2 x)
  intro x hx
  let U := {z | (pivot v.val.1 (A z)).det ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun (det_smooth (fun z => pivot v.val.1 (A z))
    (fun i j => hA (v.val.1 i) j)).continuous continuous_const
  refine ⟨U,ho,(calcChart x hx).1,
    fun z => e (fun i j => normalized v.val.1 (A z) (v.val.2 i) j),?_,?_⟩
  · exact e.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr
      fun j => normalized_smooth v.val.1 A hA (v.val.2 i) j)
  · intro y hy _
    change _ = (graphChart K v ((graphChart K u).symm y)).val
    rw [(graph_spec K v).2.2.1,(calcChart y hy).2]

lemma graph_atlas (K : Type) [RCLike K] (N r : ℕ) :
    SmoothManifolds.AtlasData.IsContDiffAtlas ⊤ (Set.range (graphChart (N := N) (r := r) K)) := by
  constructor
  · intro p
    obtain ⟨I,hI⟩ := patches_cover p
    obtain ⟨J,hJ,_⟩ := complementaryRows I
    let u : Rows N r := ⟨(I,J),hJ⟩
    exact ⟨_,Set.mem_range_self u,by rw [(graph_spec K u).1]; exact hI⟩
  · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact ⟨graph_change K u v,graph_change K v u⟩

def projector (p : Plane K r ↑N) : Mat K N N :=
  Projection.ortho (entries p.represented.choose)

lemma projector_eq (p : Plane K r ↑N) (A : Mat K N r)
    (h : Function.Injective A.mulVec) (e : p.space = imageSpace A) :
    projector p = Projection.ortho A := by
  apply Projection.independent _ _ (entries_injective _) h
  apply Submodule.map_injective_of_injective (padMap_injective (K := K) (N := N))
  exact (entries_image p.represented.choose).trans (p.represented.choose_spec.trans e)

lemma projector_frame (a : Stiefel K r ↑N) :
    projector (spanMap a) = Projection.ortho (entries a) :=
  projector_eq _ _ (entries_injective a) (entries_image a).symm

lemma projector_cont : Continuous (projector : Plane K r ↑N → Mat K N N) := by
  rw [span_quotient.continuous_iff]
  exact (Projection.orthogonal entries entries_cont entries_injective).1.congr
    (fun a => (projector_frame a).symm)

lemma plane_ext {p q : Plane K r ↑N} (h : p.space = q.space) : p = q := by
  cases p; cases q; congr

lemma projector_inj : Function.Injective (projector : Plane K r ↑N → Mat K N N) := by
  intro p q
  obtain ⟨a,rfl⟩ := span_quotient.surjective p
  obtain ⟨b,rfl⟩ := span_quotient.surjective q
  intro h
  rw [projector_frame,projector_frame] at h
  have hr := (Projection.orthogonal (entries : Stiefel K r ↑N → _) entries_cont
    entries_injective).2.2
  have he : LinearMap.range (entries a).mulVecLin = LinearMap.range (entries b).mulVecLin := by
    rw [← (hr a).2.1,← (hr b).2.1,h]
  apply plane_ext
  rw [← entries_image,← entries_image,imageSpace,imageSpace,he]

lemma plane_t2 : T2Space (Plane K r ↑N) := by
  constructor
  intro p q hpq
  obtain ⟨u,v,hu,hv,hp,hq,h⟩ := t2_separation (projector_inj.ne hpq)
  exact ⟨_,_,hu.preimage projector_cont,hv.preimage projector_cont,hp,hq,
    Set.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp h h₁ h₂⟩

lemma plane_second : SecondCountableTopology (Plane K r ↑N) := by
  classical
  let U := fun u : Rows N r => (graphChart K u).source
  let : ∀ u, SecondCountableTopology (U u) :=
    fun u => (graphChart K u).toHomeomorphSourceTarget.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := U) (fun u => (graphChart K u).open_source)
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨_,⟨u,rfl⟩,h⟩ := (graph_atlas K N r).1 p
  exact Set.mem_iUnion.mpr ⟨u,h⟩

def grassModel (K : Type) [RCLike K] (N r : ℕ) :
    Manifold (dim K N r) .euclidean (Plane K r ↑N) where
  topologicalManifold := ⟨plane_t2,plane_second,_,(graph_atlas K N r).1⟩
  smoothStructure := ⟨_,SmoothManifolds.maximalExtension_isMaximal (graph_atlas K N r)⟩

lemma graph_member (K : Type) [RCLike K] (u : Rows N r) :
    graphChart K u ∈ (grassModel K N r).smoothStructure.val :=
  SmoothManifolds.subset_maximalExtension (graph_atlas K N r) (Set.mem_range_self u)

lemma graph_data (K : Type) [RCLike K] (I : Fin r ↪ Fin N) (J : Fin (N-r) ↪ Fin N)
    (hd : Disjoint (Set.range I) (Set.range J)) :
    ∃ (e : (Fin (N-r) → Fin r → K) ≃L[ℝ] Euclidean (dim K N r))
      (c : ModelChart (dim K N r) .euclidean (Plane K r ↑N)),
    c ∈ (grassModel K N r).smoothStructure.val ∧
    c.source = patch I ∧ c.target = Set.univ ∧
    ∀ a : Stiefel K r ↑N, spanMap a ∈ patch I →
      (c (spanMap a)).val = e (fun i j => normalized I (entries a) (J i) j) := by
  let u : Rows N r := ⟨(I,J),hd⟩
  obtain ⟨hs,ht,hf,_⟩ := graph_spec K u
  refine ⟨modelEquiv K N r,_,graph_member K u,hs,ht,?_⟩
  intro a ha
  exact (hf _).trans (congrArg (modelEquiv K N r) (read_frame I J a ha))

lemma taut_transition (I L : Fin r ↪ Fin N) (v : Std K r) :
    SmoothOnBase (grassModel K N r)
      (fun p => (tautChart L ((tautChart I).symm (p,v))).2) (patch I ∩ patch L) :=
  fun p hp => graph_transition _ I L v (graph_data K I) p hp.1

section Span
variable {Y : Type} [TopologicalSpace Y] {m : ℕ}
  (M : Manifold m .euclidean Y)

lemma continuous_of_entries {a : Y → Stiefel K r ↑N}
    (ha : ∀ i j, Continuous (fun y => entries (a y) i j)) : Continuous a := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun j => continuous_pi fun i => ?_
  change Continuous fun y => (a y).eval (Pi.single j 1) i
  simp_rw [← eval_padded (a _) _ i]
  by_cases hi : i < N
  · simp only [dite_eq_left hi,mulVec_single_one]
    exact ha _ _
  · simp only [dite_eq_right hi]
    exact continuous_const

lemma smooth_span (a : Y → Stiefel K r ↑N)
    (ha : ∀ i j, SmoothOnBase M (fun y => entries (a y) i j) Set.univ) :
    IsSmooth M (grassModel K N r) (spanMap ∘ a) := by
  have hc := span_quotient.continuous.comp (continuous_of_entries (a := a) fun i j =>
    continuous_iff_continuousAt.mpr fun y => (ha i j y (Set.mem_univ _)).1)
  intro x
  obtain ⟨I,hI⟩ := patches_cover (spanMap (a x))
  obtain ⟨J,hJ,_⟩ := complementaryRows I
  let u : Rows N r := ⟨(I,J),hJ⟩
  let A : (Fin N → Fin r → K) → Mat K N r := Matrix.of
  have hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j) := by
    intro i j
    change ContDiff ℝ ∞ (fun z : Fin N → Fin r → K => z i j)
    fun_prop
  have he : VectorSmoothAt M.smoothStructure.val (fun y i j => entries (a y) i j) x :=
    VectorSmoothAt.pi fun i => VectorSmoothAt.pi fun j => ha i j x (Set.mem_univ _)
  let F := fun z => modelEquiv K N r (fun i j => normalized I (A z) (J i) j)
  have hF : ContDiffOn ℝ ∞ F {z | (pivot I (A z)).det ≠ 0} :=
    (modelEquiv K N r).contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i =>
      contDiffOn_pi.mpr fun j => normalized_smooth I A hA (J i) j)
  have ho : IsOpen {z | (pivot I (A z)).det ≠ 0} :=
    isOpen_ne_fun (det_smooth (fun z => pivot I (A z)) (fun i j => hA (I i) j)).continuous
      continuous_const
  have hchart : VectorSmoothAt M.smoothStructure.val
      (fun y => (graphChart K u (spanMap (a y))).val) x := by
    refine (he.postcompOn ho ((patch_iff I (a x)).mp hI) hF).congr ?_
    filter_upwards [((patch_open I).preimage hc).mem_nhds hI] with y hy
    rw [(graph_spec K u).2.2.1]
    exact congrArg (modelEquiv K N r) (read_frame I J (a y) hy).symm
  obtain ⟨b,hb,hx⟩ := M.smoothStructure.property.1.1 x
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    M.smoothStructure.property.1 (grassModel K N r).smoothStructure.property.1 _ x).2
  exact ⟨hc.continuousAt,b,hb,_,graph_member K u,hx,by rw [(graph_spec K u).1]; exact hI,
    hchart.2 b hb hx⟩

theorem grass_image (A : Y → Mat K N r)
    (ha : ∀ i j, SmoothOnBase M (fun y => A y i j) Set.univ)
    (hi : ∀ y, Function.Injective (A y).mulVec) :
    ∃ f, IsSmooth M (grassModel K N r) f ∧ ∀ y, (f y).space = imageSpace (A y) := by
  obtain ⟨a,h,hf⟩ := smooth_orthonormalization M A ha hi
  exact ⟨_,smooth_span M a h,hf⟩

end Span

end JointTopology.Bundles.SmoothGrass

namespace JointTopology.Bundles.SmoothGrass
open Grass Frames Matrix SmoothManifolds.ModelData SmoothManifolds.BundleData
open Topology SmoothManifolds.FrameData
open scoped ContDiff
variable {K : Type} [RCLike K] {N r d : ℕ}

lemma entries_pair (a : Stiefel K r ↑N) (v w : Std K r) :
    pairing ((entries a).mulVec v) ((entries a).mulVec w) = pairing v w := by
  obtain ⟨m,hm,hz,h⟩ := a.orth
  rw [entries_apply,entries_apply,← h v w]
  unfold pairing
  rw [← Finset.sum_range (fun i => star (a.eval v i) * a.eval w i),
    ← Finset.sum_range (fun i => star (a.eval v i) * a.eval w i)]
  symm
  apply Finset.sum_subset (Finset.range_mono (WithTop.coe_le_coe.mp hm))
  intro i _ hi
  rw [hz w i (le_of_not_gt (mt Finset.mem_range.mpr hi)),mul_zero]

lemma entries_orth (a : Stiefel K r ↑N) :
    (entries a)ᴴ * entries a = 1 := by
  ext i j
  have h := entries_pair a (Pi.single i 1) (Pi.single j 1)
  rw [mulVec_single_one,mulVec_single_one] at h
  change pairing ((entries a).col i) ((entries a).col j) = _
  rw [h]
  simp [pairing,Pi.single_apply,Matrix.one_apply,eq_comm]

def isoMat (g : isometryGroup K r) := LinearMap.toMatrix' g.val.toLinearMap

lemma right_entries (a : Stiefel K r ↑N) (g : isometryGroup K r) :
    entries (Grass.right a g) = entries a * isoMat g := by
  ext i j
  exact (congrFun (entries_apply a (g.val (Pi.single j 1))) i).symm

lemma span_right (a : Stiefel K r ↑N) (g : isometryGroup K r) :
    spanMap (Grass.right a g) = spanMap a := by
  apply plane_ext
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨g.val u,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨g.val.symm u,congrArg a.eval (g.val.apply_symm_apply u)⟩

lemma frame_ext {a b : Stiefel K r ↑N} (h : a.eval = b.eval) : a = b := by
  cases a; cases b; congr

lemma frame_change (a b : Stiefel K r ↑N) (h : spanMap a = spanMap b) :
    ∃ g : isometryGroup K r, Grass.right a g = b := by
  let e := (fiberEquiv b).trans ((LinearEquiv.ofEq _ _ (congrArg Plane.space h.symm)).trans
    (fiberEquiv a).symm)
  have he (v : Std K r) : a.eval (e v) = b.eval v := congrArg Subtype.val
    ((fiberEquiv a).apply_symm_apply
      (LinearEquiv.ofEq _ _ (congrArg Plane.space h.symm) (fiberEquiv b v)))
  have hmat (v : Std K r) : (entries a).mulVec (e v) = (entries b).mulVec v := by
    rw [entries_apply,entries_apply,he]
  have hg : e ∈ isometryGroup K r := by
    intro v w
    change pairing (e v) (e w) = pairing v w
    rw [← entries_pair a (e v) (e w),hmat,hmat,entries_pair]
  exact ⟨⟨e,hg⟩,frame_ext (LinearMap.ext he)⟩

lemma frame_free (a : Stiefel K r ↑N) : Function.Injective (Grass.right a) := by
  intro g h e
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  exact a.inj (congrArg (fun b : Stiefel K r ↑N => b.eval v) e)

lemma isoMat_change (a : Stiefel K r ↑N) (g : isometryGroup K r) :
    (entries a)ᴴ * entries (Grass.right a g) = isoMat g := by
  rw [right_entries,← Matrix.mul_assoc,entries_orth,Matrix.one_mul]

lemma continuous_right (g : isometryGroup K r) :
    Continuous (fun a : Stiefel K r ↑N => Grass.right a g) := by
  apply continuous_of_entries
  intro i j
  simp_rw [right_entries]
  exact (entries_cont.matrix_mul continuous_const).matrix_elem _ _

lemma span_open : IsOpenMap (spanMap : Stiefel K r ↑N → Plane K r ↑N) := by
  intro U hU
  apply span_quotient.isOpen_preimage.mp
  have he : spanMap ⁻¹' (spanMap '' U) =
      ⋃ g : isometryGroup K r, (fun a => Grass.right a g) ⁻¹' U := by
    ext a
    constructor
    · rintro ⟨b,hb,h⟩
      obtain ⟨g,rfl⟩ := frame_change a b h.symm
      exact Set.mem_iUnion.mpr ⟨g,hb⟩
    · intro h
      obtain ⟨g,hg⟩ := Set.mem_iUnion.mp h
      exact ⟨_,hg,span_right a g⟩
  rw [he]
  exact isOpen_iUnion fun g => hU.preimage (continuous_right g)

lemma oriented_quotient : IsQuotientMap (orientedSpan : Stiefel ℝ r ↑N → Oriented r ↑N) :=
  ⟨⟨rfl⟩,fun x => Quotient.exists_rep (s := rotationRel r ↑N) x⟩

lemma forget_cont : Continuous (forget : Oriented r ↑N → Plane ℝ r ↑N) :=
  oriented_quotient.continuous_iff.mpr span_quotient.continuous

lemma forget_open : IsOpenMap (forget : Oriented r ↑N → Plane ℝ r ↑N) := by
  intro U hU
  have h : forget '' U = spanMap '' (orientedSpan ⁻¹' U) := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨a,rfl⟩ := oriented_quotient.surjective x
      exact ⟨a,hx,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨orientedSpan a,ha,rfl⟩
  rw [h]
  exact span_open _ (hU.preimage oriented_quotient.continuous)

lemma rotation_det (g : isometryGroup ℝ r) :
    g ∈ rotationGroup r ↔ (isoMat g).det = 1 := by
  change LinearEquiv.det g.val = 1 ↔ _
  rw [← Units.val_inj,LinearEquiv.coe_det,isoMat,LinearMap.det_toMatrix']
  rfl

lemma det_cases (g : isometryGroup ℝ r) :
    (isoMat g).det = 1 ∨ (isoMat g).det = -1 := by
  have he : (isoMat g)ᵀ * isoMat g = 1 := by
    ext i j
    have h := g.property (Pi.single i 1) (Pi.single j 1)
    change pairing (g.val (Pi.single i 1)) (g.val (Pi.single j 1)) = _ at h
    simp only [Matrix.mul_apply,transpose_apply,isoMat,LinearMap.toMatrix'_apply,
      LinearEquiv.coe_coe]
    simp only [pairing,star_trivial] at h
    rw [h]
    simp [Pi.single_apply,Matrix.one_apply,eq_comm]
  have e := congrArg Matrix.det he
  rw [Matrix.det_mul,det_transpose,det_one] at e
  exact sq_eq_one_iff.mp (by rw [sq]; exact e)

lemma pivot_right (I : Fin r ↪ Fin N) (a : Stiefel ℝ r ↑N) (g : isometryGroup ℝ r) :
    (pivot I (entries (Grass.right a g))).det =
      (pivot I (entries a)).det * (isoMat g).det := by
  rw [right_entries,← Matrix.det_mul]
  rfl

/-- A signed minor descends through rotations. Its sign distinguishes the two local sheets in positive rank. -/
def minor (I : Fin r ↪ Fin N) : Oriented r ↑N → ℝ :=
  Quotient.lift (fun a => (pivot I (entries a)).det) (by
    rintro a _ ⟨g,rfl⟩
    rw [pivot_right,(rotation_det g.val).mp g.property,mul_one])

lemma minor_cont (I : Fin r ↪ Fin N) : Continuous (minor I) :=
  oriented_quotient.continuous_iff.mpr (pivot_cont I).matrix_det

lemma minor_patch (I : Fin r ↪ Fin N) (x : Oriented r ↑N) :
    forget x ∈ patch I ↔ minor I x ≠ 0 := by
  obtain ⟨a,rfl⟩ := oriented_quotient.surjective x
  exact patch_iff I a

lemma minor_ext (I : Fin r ↪ Fin N) (x y : Oriented r ↑N) (h : forget x = forget y)
    (hs : 0 < minor I x * minor I y) : x = y := by
  obtain ⟨a,rfl⟩ := oriented_quotient.surjective x
  obtain ⟨b,rfl⟩ := oriented_quotient.surjective y
  obtain ⟨g,rfl⟩ := frame_change a b h
  rcases det_cases g with hg|hg
  · exact Quotient.sound (s := rotationRel r ↑N) ⟨⟨g,(rotation_det g).mpr hg⟩,rfl⟩
  · change 0 < (pivot I (entries a)).det * (pivot I (entries (Grass.right a g))).det at hs
    rw [pivot_right,hg,mul_neg_one,mul_neg] at hs
    exact False.elim ((not_lt.mpr (neg_nonpos.mpr (mul_self_nonneg _))) hs)

def sheet (I : Fin r ↪ Fin N) (s : ℝ) := {x : Oriented r ↑N | 0 < s * minor I x}

lemma sheet_open (I : Fin r ↪ Fin N) (s : ℝ) : IsOpen (sheet I s) :=
  isOpen_lt continuous_const (continuous_const.mul (minor_cont I))

lemma sheet_inj (I : Fin r ↪ Fin N) (s : ℝ) : Set.InjOn forget (sheet I s) := by
  intro x hx y hy h
  apply minor_ext I x y h
  have hp : 0 < (s * minor I x) * (s * minor I y) := mul_pos hx hy
  rw [mul_mul_mul_comm] at hp
  exact pos_of_mul_pos_right hp (mul_self_nonneg s)

lemma oriented_t2 : T2Space (Oriented r ↑N) := by
  let _ : T2Space (Plane ℝ r ↑N) := plane_t2
  constructor
  intro x y h
  by_cases he : forget x = forget y
  · obtain ⟨I,hI⟩ := patches_cover (forget x)
    have hm : minor I x ≠ minor I y := by
      intro eq
      exact h (minor_ext I x y he (by rw [← eq]; exact mul_self_pos.mpr ((minor_patch I x).mp hI)))
    obtain ⟨u,v,hu,hv,hp,hq,hd⟩ := t2_separation hm
    exact ⟨_,_,hu.preimage (minor_cont I),hv.preimage (minor_cont I),hp,hq,
      Set.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp hd h₁ h₂⟩
  · obtain ⟨u,v,hu,hv,hp,hq,hd⟩ := t2_separation he
    exact ⟨_,_,hu.preimage forget_cont,hv.preimage forget_cont,hp,hq,
      Set.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp hd h₁ h₂⟩

def branch [Nonempty (Oriented r ↑N)] (I : Fin r ↪ Fin N) (s : ℝ) :
    OpenPartialHomeomorph (Oriented r ↑N) (Plane ℝ r ↑N) :=
  OpenPartialHomeomorph.ofContinuousOpen ((sheet_inj I s).toPartialEquiv forget (sheet I s))
    forget_cont.continuousOn forget_open (sheet_open I s)

lemma sheet_cover (x : Oriented r ↑N) :
    ∃ I : Fin r ↪ Fin N, ∃ b : Bool, x ∈ sheet I (if b then 1 else -1) := by
  obtain ⟨I,hI⟩ := patches_cover (forget x)
  rcases ((minor_patch I x).mp hI).lt_or_gt with h|h
  · exact ⟨I,false,by simpa [sheet] using h⟩
  · exact ⟨I,true,by simpa [sheet] using h⟩

lemma forget_local : IsLocalHomeomorph (forget : Oriented r ↑N → Plane ℝ r ↑N) := by
  intro x
  let : Nonempty (Oriented r ↑N) := ⟨x⟩
  obtain ⟨I,b,h⟩ := sheet_cover x
  exact ⟨branch I (if b then 1 else -1),h,rfl⟩

lemma oriented_second : SecondCountableTopology (Oriented r ↑N) := by
  classical
  let _ : SecondCountableTopology (Plane ℝ r ↑N) := plane_second
  let U := fun t : (Fin r ↪ Fin N) × Bool => sheet t.1 (if t.2 then 1 else -1)
  have hu : ∀ t, SecondCountableTopology (U t) := by
    intro t
    cases isEmpty_or_nonempty (Oriented r ↑N) with
    | inl h => infer_instance
    | inr h =>
      exact (branch t.1 (if t.2 then 1 else -1)).toHomeomorphSourceTarget.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := U) (fun _ => sheet_open _ _)
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨I,b,h⟩ := sheet_cover x
  exact Set.mem_iUnion.mpr ⟨(I,b),h⟩

open SmoothManifolds.CoveringStructure

variable (S : Manifold d .euclidean (Plane ℝ r ↑N))

lemma oriented_atlas : SmoothManifolds.AtlasData.IsContDiffAtlas ⊤
    (liftedAtlas S.smoothStructure.val (forget : Oriented r ↑N → _)) :=
  liftedAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 forget_local

def orientedModel : Manifold d .euclidean (Oriented r ↑N) where
  topologicalManifold := ⟨oriented_t2,oriented_second,_,(oriented_atlas S).1⟩
  smoothStructure := ⟨_,SmoothManifolds.maximalExtension_isMaximal (oriented_atlas S)⟩

lemma sheets (x : Oriented r ↑N) :
    ∃ (c : ModelChart d .euclidean (Oriented r ↑N))
      (b : ModelChart d .euclidean (Plane ℝ r ↑N)),
    c ∈ (orientedModel S).smoothStructure.val ∧ b ∈ S.smoothStructure.val ∧ x ∈ c.source ∧
    c.target = b.target ∧ ∀ y ∈ c.source, forget y ∈ b.source ∧ c y = b (forget y) := by
  obtain ⟨q,hx,he⟩ := forget_local x
  obtain ⟨b,hb,hp⟩ := S.smoothStructure.property.1.1 (forget x)
  refine ⟨q.trans b,b.restr q.target,?_,SmoothManifolds.Frobenius.chart_restr_mem S b hb _,
    ⟨hx,by change q x ∈ b.source; rw [← he]; exact hp⟩,?_,?_⟩
  · apply SmoothManifolds.subset_maximalExtension (oriented_atlas S)
    exact ⟨q,fun y _ => congrFun he.symm y,b,hb,rfl⟩
  · rw [OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.restr_target,
      q.open_target.interior_eq]
  · intro y hy
    rw [b.restr_source' _ q.open_target,he]
    exact ⟨⟨hy.2,q.map_source hy.1⟩,rfl⟩

lemma smooth_forget : IsSmooth (orientedModel S) S forget := by
  intro x
  obtain ⟨c,b,hc,hb,hx,_,h⟩ := sheets S x
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    (orientedModel S).smoothStructure.property.1 S.smoothStructure.property.1 _ x).2
  refine ⟨forget_cont.continuousAt,c,hc,b,hb,hx,(h x hx).1,Set.univ,isOpen_univ,
    Set.mem_univ _,id,contDiffOn_id,?_⟩
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  exact congrArg Subtype.val (h y hy).2

lemma oriented_lift {m : ℕ} {Y : Type} [TopologicalSpace Y] (M : Manifold m .euclidean Y)
    (f : Y → Oriented r ↑N) (hc : Continuous f) (hs : IsSmooth M S (forget ∘ f)) :
    IsSmooth M (orientedModel S) f := by
  intro x
  obtain ⟨c,b,hc',hb,hx,_,h⟩ := sheets S (f x)
  obtain ⟨a,ha,hxa⟩ := M.smoothStructure.property.1.1 x
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    M.smoothStructure.property.1 (orientedModel S).smoothStructure.property.1 _ x).2
  refine ⟨hc.continuousAt,a,ha,c,hc',hxa,hx,?_⟩
  have he := (hs x).2 a ha b hb hxa (h _ hx).1
  refine SmoothManifolds.LocalCoordinateExtension.congr he ?_
  filter_upwards [(c.open_source.preimage hc).mem_nhds hx] with y hy
  exact congrArg Subtype.val (h _ hy).2.symm

def orientedPut (I : Fin r ↪ Fin N) (q : Oriented r ↑N × Std ℝ r) :
    OrientedTautological r ↑N := ⟨q.1,(put I (forget q.1,q.2)).vector⟩

lemma orientedPut_frame (I : Fin r ↪ Fin N) (a : Stiefel ℝ r ↑N) (v : Std ℝ r)
    (h : spanMap a ∈ patch I) : orientedPut I (orientedSpan a,v) =
    evaluateOriented (a,((pivot I (entries a))⁻¹).mulVec v) := by
  apply congrArg (OrientedTautological.mk (orientedSpan a))
  apply Subtype.ext
  exact congrArg (fun t : Tautological ℝ r ↑N => t.vector.val) (put_frame I a v h)

lemma orientedPut_cont (I : Fin r ↪ Fin N) :
    ContinuousOn (orientedPut I) ((forget ⁻¹' patch I) ×ˢ Set.univ) := by
  have ho := (patch_open (K := ℝ) I).preimage forget_cont
  have hc : Continuous (fun z : (forget ⁻¹' patch I) × Std ℝ r =>
      orientedPut I (z.1.val,z.2)) := by
    apply (oriented_quotient.restrictPreimage_isOpen ho).continuous_lift_prod_left
    have he : Continuous (evaluateOriented : Stiefel ℝ r ↑N × Std ℝ r → OrientedTautological r ↑N) :=
      continuous_coinduced_rng
    exact (he.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (((pivot_inverse_cont I).comp continuous_fst).matrix_mulVec continuous_snd))).congr
        fun z => (orientedPut_frame I z.1.val z.2 z.1.property).symm
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact hc.comp ((Continuous.subtype_mk (continuous_subtype_val.fst) (fun z => z.property.1)).prodMk
    continuous_subtype_val.snd)

lemma orientedBase_cont : Continuous
    (OrientedTautological.base : OrientedTautological r ↑N → Oriented r ↑N) :=
  continuous_coinduced_dom.mpr (oriented_quotient.continuous.comp continuous_fst)

lemma orientedCoord_cont (I : Fin r ↪ Fin N) :
    Continuous (fun t : OrientedTautological r ↑N => restrictRows I (forget t.base) t.vector) := by
  apply continuous_coinduced_dom.mpr
  exact (((pivot_cont I).comp continuous_fst).matrix_mulVec continuous_snd).congr
    fun z => (restrict_eval I z.1 z.2).symm

def orientedTautChart (I : Fin r ↪ Fin N) :
    OpenPartialHomeomorph (OrientedTautological r ↑N) (Oriented r ↑N × Std ℝ r) where
  toFun t := (t.base,restrictRows I (forget t.base) t.vector)
  invFun := orientedPut I
  source := OrientedTautological.base ⁻¹' (forget ⁻¹' patch I)
  target := (forget ⁻¹' patch I) ×ˢ Set.univ
  map_source' _ h := ⟨h,Set.mem_univ _⟩
  map_target' _ h := h.1
  left_inv' := by
    rintro ⟨p,v⟩ h
    apply congrArg (OrientedTautological.mk p)
    apply Subtype.ext
    exact congrArg (fun t : Tautological ℝ r ↑N => t.vector.val)
      ((tautChart I).left_inv (x := ⟨forget p,v⟩) h)
  right_inv' := by
    rintro ⟨p,v⟩ h
    exact Prod.ext rfl (put_coord I (forget p) v h.1)
  open_source := ((patch_open I).preimage forget_cont).preimage orientedBase_cont
  open_target := ((patch_open I).preimage forget_cont).prod isOpen_univ
  continuousOn_toFun := (orientedBase_cont.prodMk (orientedCoord_cont I)).continuousOn
  continuousOn_invFun := orientedPut_cont I

lemma oriented_transition (I L : Fin r ↪ Fin N) (v : Std ℝ r) :
    SmoothOnBase (orientedModel (grassModel ℝ N r))
      (fun p => (orientedTautChart L ((orientedTautChart I).symm (p,v))).2)
      (forget ⁻¹' (patch I ∩ patch L)) := by
  intro x hx
  exact VectorSmoothAt.comp (g := forget) (f := fun p => (tautChart L ((tautChart I).symm (p,v))).2) (grassModel ℝ N r).smoothStructure.property.1.1
    (taut_transition I L v (forget x) hx) (smooth_forget _ x)

lemma negative_isometry (i : Fin r) :
    ∃ g : isometryGroup ℝ r, (isoMat g).det = -1 ∧
      ∀ j, ∃ c : ℝ, c ≠ 0 ∧ g.val (Pi.single j 1) = c • Pi.single j 1 := by
  classical
  let s := fun j : Fin r => if j = i then (-1 : ℝ) else 1
  let t : Std ℝ r →ₗ[ℝ] Std ℝ r := (diagonal s).mulVecLin
  have ht (v : Std ℝ r) (j) : t v j = s j * v j := by simp [t, Matrix.mulVec, dotProduct, diagonal_apply]
  have hi : Function.Involutive t := by
    intro v
    funext j
    simp only [ht,s]
    split <;> simp
  let e : GeneralLinear ℝ r := LinearEquiv.ofInvolutive t hi
  have he : e ∈ isometryGroup ℝ r := by
    intro v w
    change pairing (t v) (t w) = pairing v w
    apply Finset.sum_congr rfl
    intro j _
    simp only [ht,s,star_trivial]
    split <;> simp
  refine ⟨⟨e,he⟩,?_,?_⟩
  · change (LinearMap.toMatrix' (diagonal s).toLin').det = _
    rw [LinearMap.toMatrix'_toLin',det_diagonal]
    simp [s]
  · intro j
    refine ⟨s j,by unfold s; split <;> simp,?_⟩
    change t (Pi.single j 1) = _
    funext k
    rw [ht]
    by_cases h : k = j <;> simp [h]

lemma cross_nonzero (a : Stiefel ℝ r ↑N) (A : Mat ℝ N r)
    (hi : Function.Injective A.mulVec) (he : (spanMap a).space = imageSpace A) :
    ((entries a)ᴴ * A).det ≠ 0 := by
  have hr : LinearMap.range (entries a).mulVecLin = LinearMap.range A.mulVecLin :=
    Submodule.map_injective_of_injective (padMap_injective (K := ℝ) (N := N))
      ((entries_image a).trans he)
  have h (v : Std ℝ r) : (entries a) *ᵥ (((entries a)ᴴ * A) *ᵥ v) = A *ᵥ v := by
    have hv : A *ᵥ v ∈ LinearMap.range (entries a).mulVecLin := hr.ge ⟨v,rfl⟩
    obtain ⟨w,hw⟩ := hv
    rw [← mulVec_mulVec,← hw,mulVecLin_apply,mulVec_mulVec _ (entries a)ᴴ,
      entries_orth,one_mulVec]
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← linearIndependent_col_iff_isUnit,
    ← Matrix.mulVec_injective_iff]
  intro v w e
  apply hi
  rw [← h v,← h w,e]

theorem oriented_image {m : ℕ} {Y : Type} [TopologicalSpace Y] (M : Manifold m .euclidean Y)
    (A : Y → Mat ℝ N r) (ha : ∀ i j, SmoothOnBase M (fun y => A y i j) Set.univ)
    (hi : ∀ y, Function.Injective (A y).mulVec) :
    ∃ f, IsSmooth M (orientedModel (grassModel ℝ N r)) f ∧
      ∀ y, (forget (f y)).space = imageSpace (A y) ∧
        ∃ a : Stiefel ℝ r ↑N, orientedSpan a = f y ∧ 0 < ((entries a)ᴴ * A y).det := by
  obtain ⟨a,h,hf⟩ := smooth_orthonormalization M A ha hi
  let D := fun y => ((entries (a y))ᴴ * A y).det
  have hn (y) : D y ≠ 0 := cross_nonzero _ _ (hi y) (hf y)
  have hc := continuous_of_entries (a := a) fun i j =>
    continuous_iff_continuousAt.mpr fun y => (h i j y (Set.mem_univ _)).1
  have hA : Continuous A := continuous_matrix fun i j =>
    continuous_iff_continuousAt.mpr fun y => (ha i j y (Set.mem_univ _)).1
  have hd : Continuous D := ((entries_cont.comp hc).matrix_conjTranspose.matrix_mul hA).matrix_det
  have aux : ∃ b : Y → Stiefel ℝ r ↑N, Continuous b ∧
      (∀ y, spanMap (b y) = spanMap (a y)) ∧ ∀ y, 0 < ((entries (b y))ᴴ * A y).det := by
    cases isEmpty_or_nonempty (Fin r) with
    | inl hr => exact ⟨a,hc,fun _ => rfl,fun _ => by rw [det_isEmpty]; exact zero_lt_one⟩
    | inr hr =>
      obtain ⟨g,hg,_⟩ := negative_isometry hr.some
      let b := fun y => if 0 < D y then a y else Grass.right (a y) g
      refine ⟨b,?_,?_,?_⟩
      · apply continuous_iff_continuousAt.mpr
        intro y
        rcases (hn y).lt_or_gt with hy|hy
        · apply ((continuous_right g).comp hc).continuousAt.congr_of_eventuallyEq
          filter_upwards [(isOpen_lt hd continuous_const).mem_nhds hy] with z hz
          exact ite_eq_right (not_lt.mpr (le_of_lt hz))
        · apply hc.continuousAt.congr_of_eventuallyEq
          filter_upwards [(isOpen_lt continuous_const hd).mem_nhds hy] with z hz
          exact ite_eq_left hz
      · intro y
        unfold b
        split
        · rfl
        · exact span_right _ _
      · intro y
        unfold b
        split
        · assumption
        · next hy =>
          rw [right_entries,conjTranspose_mul,Matrix.mul_assoc,det_mul,
            det_conjTranspose,star_trivial,hg,neg_one_mul]
          exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hy) (hn y))
  obtain ⟨b,hb,he,hpos⟩ := aux
  refine ⟨orientedSpan ∘ b,oriented_lift _ M _ (oriented_quotient.continuous.comp hb) ?_,?_⟩
  · change IsSmooth M _ (spanMap ∘ b)
    rw [show spanMap ∘ b = spanMap ∘ a from funext he]
    exact smooth_span M a h
  · intro y
    exact ⟨(congrArg Plane.space (he y)).trans (hf y),b y,rfl,hpos y⟩

end JointTopology.Bundles.SmoothGrass

namespace JointTopology.Bundles.SmoothGrass
open Grass Frames Matrix SmoothManifolds.ModelData SmoothManifolds.BundleData
open Topology SmoothManifolds.FrameData
open scoped ContDiff
variable {K : Type} [RCLike K] {N r d : ℕ}
def projectCols (I : Fin r ↪ Fin N) (a : Stiefel K r ↑N) :=
  entries a * (pivot I (entries a))ᴴ

lemma projectCols_apply (I : Fin r ↪ Fin N) (a : Stiefel K r ↑N) (j : Fin r) :
    (projectCols I a).col j = (Projection.ortho (entries a)).col (I j) := by
  unfold Projection.ortho
  rw [entries_orth,inv_one,Matrix.mul_one]
  rfl

lemma projectCols_full (I : Fin r ↪ Fin N) (a : Stiefel K r ↑N)
    (h : spanMap a ∈ patch I) :
    Function.Injective (projectCols I a).mulVec ∧
      imageSpace (projectCols I a) = (spanMap a).space := by
  let T := (pivot I (entries a))ᴴ
  have hu : IsUnit T.det := by
    rw [isUnit_iff_ne_zero]
    simpa [T,Matrix.det_conjTranspose] using (patch_iff I a).mp h
  constructor
  · have ht : Function.Injective T.mulVec := Matrix.mulVec_injective_iff.mpr
      (linearIndependent_col_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det T).mpr hu))
    intro v w hv
    apply ht
    apply entries_injective a
    rw [mulVec_mulVec,mulVec_mulVec]
    exact hv
  · rw [← entries_image]
    apply congrArg (fun W : Submodule K (Std K N) => W.map (padMap K N))
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨_,mulVec_mulVec w (entries a) T⟩
    · rintro ⟨w,rfl⟩
      refine ⟨T⁻¹ *ᵥ w,?_⟩
      change (entries a * T) *ᵥ (T⁻¹ *ᵥ w) = entries a *ᵥ w
      rw [mulVec_mulVec,Matrix.mul_assoc,mul_nonsing_inv T hu,Matrix.mul_one]

abbrev FrameSmooth {Y : Type} [TopologicalSpace Y] {m : ℕ} (M : Manifold m .euclidean Y)
    (a : Y → Stiefel K r ↑N) :=
  ∀ i j, SmoothOnBase M (fun y => entries (a y) i j) Set.univ

/-- Apply flag-preserving orthonormalization to the projections of the selected coordinate axes. -/
lemma projected_family {Y : Type} [TopologicalSpace Y] {m : ℕ} (M : Manifold m .euclidean Y)
    (I : Fin r ↪ Fin N) (a : Y → Stiefel K r ↑N)
    (ha : FrameSmooth M a) (h : ∀ y, spanMap (a y) ∈ patch I) :
    ∃ b : Y → Stiefel K r ↑N, FrameSmooth M b ∧
      ∀ y, spanMap (b y) = spanMap (a y) ∧ Projected I (b y) := by
  have hs (i j) : SmoothOnBase M (fun y => projectCols I (a y) i j) Set.univ := by
    intro p hp
    simp only [projectCols,Matrix.mul_apply,Matrix.conjTranspose_apply,pivot,submatrix_apply,id_eq]
    apply VectorSmoothAt.sum
    intro k
    exact (VectorSmoothAt.prod (ha i k p hp)
      (VectorSmoothAt.postcomp (h := (RCLike.conjCLE : K ≃L[ℝ] K))
        (ha (I j) k p hp) (RCLike.conjCLE : K ≃L[ℝ] K).toContinuousLinearMap.contDiff)).postcomp contDiff_mul
  obtain ⟨b,hb,he,hf⟩ := smooth_flag M (fun y => projectCols I (a y)) hs
    (fun y => (projectCols_full I _ (h y)).1)
  refine ⟨b,hb,?_⟩
  intro y
  have e := plane_ext ((he y).trans (projectCols_full I _ (h y)).2)
  refine ⟨e,fun k => (hf y k).trans ?_⟩
  rw [← projector_frame,e,projector_frame]
  exact congrArg (fun u => flagSpace u k) (funext (projectCols_apply I (a y)))

open Specs.Geo0702.Core.Principal

lemma projected_section (K : Type) [RCLike K] (I : Fin r ↪ Fin N) :
    ∃ b : patch (K := K) I → Stiefel K r ↑N,
      FrameSmooth (openManifold (grassModel K N r) _ (patch_open I)) b ∧
      ∀ y, spanMap (b y) = y.val ∧ Projected I (b y) := by
  obtain ⟨J,hJ,_⟩ := complementaryRows I
  let u : Rows N r := ⟨(I,J),hJ⟩
  let M := grassModel K N r
  let T := openManifold M _ (patch_open (K := K) I)
  let c := graphChart K u
  let A := fun y : patch (K := K) I => graphMatrix I J (readGraph I J y.val)
  have hc : IsSmooth T M Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold M _ (patch_open I)).choose_spec.2.2
  have hA (i j) : SmoothOnBase T (fun y => A y i j) Set.univ := by
    intro p _
    have hx : p.val ∈ c.source := by
      rw [show c.source = patch I from (graph_spec K u).1]
      exact p.property
    have h : VectorSmoothAt M.smoothStructure.val (fun z => (c z).val) p.val := by
      refine ⟨continuous_subtype_val.continuousAt.comp (c.continuousAt hx),?_⟩
      intro q hq hz
      exact SmoothManifolds.chartContDiffAt_of_compatible
        (M.smoothStructure.property.1.2 q hq c (graph_member K u)) hz hx
    have hf := VectorSmoothAt.comp M.smoothStructure.property.1.1 h (hc p)
    refine (hf.postcomp (matrix_smooth I J (modelEquiv K N r) i j)).congr ?_
    exact Filter.Eventually.of_forall fun y => by
      simp only [c,(graph_spec K u).2.2.1,ContinuousLinearEquiv.symm_apply_apply]
      rfl
  have hi (y) : Function.Injective (A y).mulVec := by
    intro v w h
    funext i
    simpa only [A,graph_apply] using congrFun h (I i)
  obtain ⟨a,ha,he⟩ := smooth_orthonormalization T A hA hi
  have h (y) : spanMap (a y) = y.val :=
    plane_ext ((he y).trans (read_image I J hJ y.val y.property))
  obtain ⟨b,hb,hf⟩ := projected_family T I a ha (fun y => (h y).symm ▸ y.property)
  exact ⟨b,hb,fun y => ⟨(hf y).1.trans (h y),(hf y).2⟩⟩

end JointTopology.Bundles.SmoothGrass

namespace JointTopology.Bundles.SmoothGrass
open Grass Frames Matrix SmoothManifolds.ModelData SmoothManifolds.BundleData
open Topology SmoothManifolds.FrameData SmoothFrames Specs.Geo0702.Core.Principal
open private openChart_mem smooth_comp smooth_to_open smooth_of_restrictions smooth_pair lieGroup_topological from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private chart_action from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced
open scoped ContDiff
variable {K G X Y : Type} [RCLike K] [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y] {N r d m : ℕ}

lemma iso_inducing : IsInducing (isoMat : isometryGroup K r → Mat K r r) := by
  have h : IsInducing (fun g : GeneralLinear K r => LinearMap.toMatrix' g.toLinearMap) := ⟨rfl⟩
  exact h.comp IsInducing.subtypeVal

def isoModel (K : Type) [RCLike K] (r : ℕ) :
    MatrixModel (isometryGroup K r).subtype := by
  let h := (FrameMatrixModels.result K r).2
  exact ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1.some,
    h.choose_spec.choose_spec.2⟩

lemma rotation_open (r : ℕ) : IsOpen (rotationGroup r : Set (isometryGroup ℝ r)) := by
  have h : (rotationGroup r : Set (isometryGroup ℝ r)) =
      {g | 0 < (isoMat g).det} := by
    ext g
    change g ∈ rotationGroup r ↔ 0 < (isoMat g).det
    rw [rotation_det]
    rcases det_cases g with e|e <;> rw [e] <;> norm_num
  rw [h]
  exact isOpen_lt continuous_const iso_inducing.continuous.matrix_det

def openSubgroupModel {ρ : G →* GeneralLinear K r} (C : MatrixModel ρ)
    (H : Subgroup G) (ho : IsOpen (H : Set G)) : MatrixModel (ρ.comp H.subtype) := by
  let L := openManifold C.L H ho
  have inc : IsSmooth L C.L (fun g : H => g.val) :=
    (SmoothManifolds.exists_openSubset_smoothManifold C.L _ ho).choose_spec.2.2
  let P := principalProduct L L C.H.productCoordinates
  let Q : PrincipalProduct (c := .euclidean) C.L C.L :=
    ⟨C.H.productCoordinates,C.H.productManifold,C.H.productAtlas⟩
  have h := SmoothManifolds.differential_product L L P.coordinates P.manifold P.atlas_eq
  have mul : IsSmooth P.manifold L (fun p => p.1 * p.2) := by
    have pair := smooth_pair Q (fun z : H × H => z.1.val) (fun z => z.2.val)
      (smooth_comp h.1 inc) (smooth_comp h.2.1 inc)
    exact smooth_to_open ho _ (smooth_comp pair C.H.multiplication_smooth)
      (fun z => H.mul_mem z.1.property z.2.property)
  have inv : IsSmooth L L (fun x => x⁻¹) :=
    smooth_to_open ho _ (smooth_comp inc C.H.inversion_smooth) (fun z => H.inv_mem z.property)
  refine ⟨C.dim,L,⟨P.coordinates,P.manifold,P.atlas_eq,mul,inv⟩,?_⟩
  intro t Z _ T f
  constructor
  · intro hf
    exact (C.test T (fun z => (f z).val)).mp (smooth_comp hf inc)
  · intro hf
    exact smooth_to_open ho _ ((C.test T (fun z => (f z).val)).mpr hf)
      (fun z => (f z).property)

def rotationModel (r : ℕ) :
    MatrixModel ((isometryGroup ℝ r).subtype.comp (rotationGroup r).subtype) :=
  openSubgroupModel (isoModel ℝ r) _ (rotation_open r)

variable {S : Manifold d .euclidean X} {M : Manifold m .euclidean Y}

lemma FrameSmooth.comp {a : X → Stiefel K r ↑N} (h : FrameSmooth S a)
    {f : Y → X} (hf : IsSmooth M S f) : FrameSmooth M (fun y => a (f y)) :=
  fun i j p _ => VectorSmoothAt.comp (g := f) (f := fun x => entries (a x) i j)
    S.smoothStructure.property.1.1 (h i j _ trivial) (hf p)

lemma FrameSmooth.continuous {a : X → Stiefel K r ↑N} (h : FrameSmooth S a) :
    Continuous a := continuous_of_entries fun i j =>
  continuous_iff_continuousAt.mpr fun x => (h i j x trivial).1

lemma FrameSmooth.act {a : X → Stiefel K r ↑N} (h : FrameSmooth S a)
    {g : X → isometryGroup K r} (hg : ∀ v, SmoothOnBase S (fun x => (g x).val v) Set.univ) :
    FrameSmooth S (fun x => Grass.right (a x) (g x)) := by
  intro i j
  have he (x) : entries (Grass.right (a x) (g x)) i j =
      (entries (a x)).mulVec ((g x).val (Pi.single j 1)) i := by
    rw [entries_apply]; rfl
  simp_rw [he]
  exact smooth_mulVec S (entries ∘ a) h _ (hg _) i

lemma smooth_change {a b : X → Stiefel K r ↑N} (ha : FrameSmooth S a) (hb : FrameSmooth S b)
    (g : X → isometryGroup K r) (he : ∀ x, Grass.right (a x) (g x) = b x)
    (v : Std K r) : SmoothOnBase S (fun x => (g x).val v) Set.univ := by
  have hm (x) : (g x).val v = ((entries (a x))ᴴ * entries (b x)) *ᵥ v := by
    rw [← he x,isoMat_change,isoMat,LinearMap.toMatrix'_mulVec]
    rfl
  simp_rw [hm]
  intro p hp
  apply VectorSmoothAt.pi
  intro i
  refine smooth_mulVec S (fun x => (entries (a x))ᴴ * entries (b x)) ?_
    (fun _ => v) (fun z _ => VectorSmoothAt.const _ _ z) i p hp
  intro j k z hz
  simp only [Matrix.mul_apply,conjTranspose_apply]
  apply VectorSmoothAt.sum
  intro l
  exact ((VectorSmoothAt.postcomp (h := (RCLike.conjCLE : K ≃L[ℝ] K)) (ha l j z hz)
    (RCLike.conjCLE : K ≃L[ℝ] K).toContinuousLinearMap.contDiff).prod (hb l k z hz)).postcomp contDiff_mul

structure LocalFrame (S : Manifold d .euclidean X) (π : Stiefel K r ↑N → X)
    (under : X → Plane K r ↑N) where
  U : Set X
  ho : IsOpen U
  s : U → Stiefel K r ↑N
  proj : ∀ x, π (s x) = x.val
  smooth : FrameSmooth (openManifold S U ho) s
  I : Fin r ↪ Fin N
  within_patch : U ⊆ under ⁻¹' patch I
  projected : ∀ x, Projected I (s x)

/-- Common hypotheses for the full isometry and rotation actions. The chart cover retains every projected section, including its chosen pivot. -/
structure SpanData (S : Manifold d .euclidean X) (π : Stiefel K r ↑N → X)
    (under : X → Plane K r ↑N) (ρ : G →* isometryGroup K r) where
  C : MatrixModel ((isometryGroup K r).subtype.comp ρ)
  inj : Function.Injective ρ
  ind : IsInducing ρ
  cont : Continuous π
  act : ∀ a g, π (Grass.right a (ρ g)) = π a
  orbit : ∀ a b, π a = π b → ∃ g, Grass.right a (ρ g) = b
  smooth : ∀ {m : ℕ} {Y : Type} [TopologicalSpace Y] (M : Manifold m .euclidean Y)
    (a : Y → Stiefel K r ↑N), FrameSmooth M a → IsSmooth M S (π ∘ a)
  section_at : ∀ I (x : X), under x ∈ patch I →
    ∃ c : LocalFrame S π under, c.I = I ∧ x ∈ c.U

namespace SpanData
variable {π : Stiefel K r ↑N → X} {under : X → Plane K r ↑N}
    {ρ : G →* isometryGroup K r} (D : SpanData S π under ρ)

def action (ρ : G →* isometryGroup K r) : RightAction G (Stiefel K r ↑N) where
  act a g := Grass.right a (ρ g)
  act_one a := by rw [map_one]; rfl
  act_mul a g h := by rw [map_mul]; rfl

include D in
lemma action_cont : Continuous (fun z : Stiefel K r ↑N × G => Grass.right z.1 (ρ z.2)) := by
  apply continuous_of_entries
  intro i j
  simp_rw [right_entries]
  exact ((entries_cont.comp continuous_fst).matrix_mul
    (iso_inducing.continuous.comp (D.ind.continuous.comp continuous_snd))).matrix_elem i j

def coord (a b : Stiefel K r ↑N) : G := by
  classical
  exact if h : π a = π b then (D.orbit a b h).choose else 1

lemma coord_spec (a b : Stiefel K r ↑N) (h : π a = π b) :
    Grass.right a (ρ (D.coord a b)) = b := by
  classical
  rw [coord,dite_eq_left h]
  exact (D.orbit _ _ h).choose_spec

lemma coord_unique (a b : Stiefel K r ↑N) (g : G)
    (h : Grass.right a (ρ g) = b) : D.coord a b = g := by
  apply D.inj
  apply frame_free a
  rw [D.coord_spec _ _ (by rw [← h,D.act]),h]

lemma coord_cont {a b : Y → Stiefel K r ↑N} (ha : Continuous a) (hb : Continuous b)
    (he : ∀ y, π (a y) = π (b y)) : Continuous fun y => D.coord (a y) (b y) := by
  apply (iso_inducing.comp D.ind).continuous_iff.mpr
  refine ((entries_cont.comp ha).matrix_conjTranspose.matrix_mul (entries_cont.comp hb)).congr ?_
  intro y
  exact (congrArg (fun z => (entries (a y))ᴴ * entries z)
    (D.coord_spec _ _ (he y)).symm).trans (isoMat_change _ _)

variable (c : LocalFrame S π under)

def forward (D : SpanData S π under ρ) (c : LocalFrame S π under) (a : π ⁻¹' c.U) :
    c.U × G := (⟨π a.val,a.property⟩,D.coord (c.s ⟨π a.val,a.property⟩) a.val)

def backward (D : SpanData S π under ρ) (c : LocalFrame S π under) (z : c.U × G) :
    π ⁻¹' c.U := ⟨Grass.right (c.s z.1) (ρ z.2),
      show π (Grass.right (c.s z.1) (ρ z.2)) ∈ c.U by rw [D.act,c.proj]; exact z.1.property⟩

def triv (D : SpanData S π under ρ) (c : LocalFrame S π under) :
    (π ⁻¹' c.U) ≃ₜ (c.U × G) := by
  refine ⟨⟨D.forward c,D.backward c,?_,?_⟩,?_,?_⟩
  · intro a
    exact Subtype.ext (D.coord_spec _ _ (c.proj ⟨π a.val,a.property⟩))
  · intro z
    have e : (D.forward c (D.backward c z)).1 = z.1 :=
      Subtype.ext ((D.act _ _).trans (c.proj z.1))
    refine Prod.ext e ?_
    change D.coord (c.s (D.forward c (D.backward c z)).1) (Grass.right (c.s z.1) (ρ z.2)) = z.2
    rw [e]
    exact D.coord_unique _ _ _ rfl
  · have h : Continuous (fun a : π ⁻¹' c.U => (⟨π a.val,a.property⟩ : c.U)) :=
      (D.cont.comp continuous_subtype_val).subtype_mk _
    exact h.prodMk (D.coord_cont (c.smooth.continuous.comp h) continuous_subtype_val
      (fun a => c.proj ⟨π a.val,a.property⟩))
  · apply Continuous.subtype_mk
    exact D.action_cont.comp ((c.smooth.continuous.comp continuous_fst).prodMk continuous_snd)

def chart (D : SpanData S π under ρ) (c : LocalFrame S π under) : PrincipalChart π (action ρ) where
  baseSet := c.U
  isOpen_baseSet := c.ho
  trivialization := D.triv c
  over_base := fun _ => rfl
  equivariant := by
    intro a g h
    let x : c.U := ⟨π a.val,a.property⟩
    let y : c.U := ⟨π (Grass.right a.val (ρ g)),h⟩
    have e : y = x := Subtype.ext (D.act a.val g)
    change D.coord (c.s y) (Grass.right a.val (ρ g)) = D.coord (c.s x) a.val * g
    rw [e]
    apply D.coord_unique
    rw [map_mul]
    exact congrArg (fun b => Grass.right b (ρ g)) (D.coord_spec _ _ (c.proj x))

lemma chart_section (x : c.U) : (D.chart c).section x = c.s x := by
  change Grass.right (c.s x) (ρ 1) = _
  rw [map_one]; rfl

def bundle : PrincipalBundle G X (Stiefel K r ↑N) where
  group_topology := lieGroup_topological D.C.H
  proj := π
  continuous_proj := D.cont
  action := action ρ
  continuous_action := D.action_cont
  proj_act := D.act
  charts := Set.range D.chart
  covers x := by
    obtain ⟨I,hI⟩ := patches_cover (under x)
    obtain ⟨c,_,hx⟩ := D.section_at I x hI
    exact ⟨D.chart c,⟨c,rfl⟩,hx⟩

lemma bundle_sections (i : PrincipalChart D.bundle.proj D.bundle.action) (hi : i ∈ D.bundle.charts) :
    FrameSmooth (openManifold S _ i.isOpen_baseSet) i.section := by
  obtain ⟨c,rfl⟩ := hi
  exact (show (D.chart c).section = c.s from funext (D.chart_section c)).symm ▸ c.smooth

lemma transition (i : PrincipalChart D.bundle.proj D.bundle.action) (hi : i ∈ D.bundle.charts)
    (j : PrincipalChart D.bundle.proj D.bundle.action) (hj : j ∈ D.bundle.charts) :
    IsSmooth (openManifold S _ (i.isOpen_baseSet.inter j.isOpen_baseSet)) D.C.L (i.transition j) := by
  let U := i.baseSet ∩ j.baseSet
  have ho := i.isOpen_baseSet.inter j.isOpen_baseSet
  let T := openManifold S U ho
  have inc : IsSmooth T S Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold S _ ho).choose_spec.2.2
  have h₁ := (D.bundle_sections i hi).comp
    (smooth_to_open i.isOpen_baseSet _ inc (fun x => x.property.1))
  have h₂ := (D.bundle_sections j hj).comp
    (smooth_to_open j.isOpen_baseSet _ inc (fun x => x.property.2))
  apply (D.C.test T _).mpr
  exact smooth_change h₁ h₂ (fun x => ρ (i.transition j x))
    (fun x => (Geo0702.sectionTransition D.bundle i j x).symm)

lemma upgrade : ∃ B : Principal D.C S (Stiefel K r ↑N), B.toPrincipalBundle = D.bundle :=
  FramePrincipalUpgrade.result S D.C.H D.bundle D.transition

end SpanData

lemma FrameSmooth.localize {ι : Type} (U : ι → Set Y) (ho : ∀ i, IsOpen (U i))
    (cover : ∀ y, ∃ i, y ∈ U i) (a : Y → Stiefel K r ↑N)
    (h : ∀ i, FrameSmooth (openManifold M _ (ho i)) (fun z => a z.val)) :
    FrameSmooth M a := by
  intro j k y _
  obtain ⟨i,hy⟩ := cover y
  let z : U i := ⟨y,hy⟩
  have H := h i j k z trivial
  have ct : ContinuousAt ((fun y => entries (a y) j k) ∘ (Subtype.val : U i → Y)) z := H.1
  refine ⟨(ho i).isOpenEmbedding_subtypeVal.continuousAt_iff.mp ct,?_⟩
  intro c hc hcy
  obtain ⟨W,hW,hw,F,hF,he⟩ := H.2 _ (openChart_mem (S := M) (ho i) z c hc)
    (by simpa only [OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage] using hcy)
  refine ⟨W,hW,hw,F,hF,?_⟩
  change _ =ᶠ[𝓝 z.val] _
  rw [← (ho i).isOpenEmbedding_subtypeVal.map_nhds_eq z]
  exact he

namespace SpanData
variable {π : Stiefel K r ↑N → X} {under : X → Plane K r ↑N}
    {ρ : G →* isometryGroup K r} (D : SpanData S π under ρ)
    (B : Principal D.C S (Stiefel K r ↑N)) (eq : B.toPrincipalBundle = D.bundle)

include eq in
lemma proj_eq : B.proj = π := congrArg PrincipalBundle.proj eq
include eq in
lemma act_eq : B.action = action ρ := congrArg PrincipalBundle.action eq

include eq in
lemma sections (i : B.charts) : FrameSmooth (openManifold S _ i.val.isOpen_baseSet) i.val.section := by
  suffices ∀ F : PrincipalBundle G X (Stiefel K r ↑N), F = D.bundle →
      ∀ j : F.charts, FrameSmooth (openManifold S _ j.val.isOpen_baseSet) j.val.section from
    this _ eq i
  rintro _ rfl j
  exact D.bundle_sections _ j.property

include eq in
/-- Use local sections and group coordinates to compare the glued principal atlas with entrywise smoothness. -/
lemma criterion (M : Manifold m .euclidean Y) (a : Y → Stiefel K r ↑N)
    (hb : IsSmooth M S (B.proj ∘ a)) :
    IsSmooth M B.totalManifold a ↔ FrameSmooth M a := by
  let U := fun i : B.charts => (B.proj ∘ a) ⁻¹' i.val.baseSet
  have ho (i) : IsOpen (U i) := i.val.isOpen_baseSet.preimage
    (continuous_iff_continuousAt.mpr fun x => (hb x).1)
  have cover (x) : ∃ i, x ∈ U i := by
    obtain ⟨i,hi,hx⟩ := B.covers (B.proj (a x))
    exact ⟨⟨i,hi⟩,hx⟩
  let T (i) := openManifold M _ (ho i)
  have inc (i) : IsSmooth (T i) M Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold M _ (ho i)).choose_spec.2.2
  let base (i : B.charts) (z : U i) : i.val.baseSet := ⟨B.proj (a z.val),z.property⟩
  have hbase (i) : IsSmooth (T i) (openManifold S _ i.val.isOpen_baseSet) (base i) :=
    smooth_to_open i.val.isOpen_baseSet _ (smooth_comp (inc i) hb) (fun z => z.property)
  let s (i : B.charts) (z : U i) := i.val.section (base i z)
  have hs (i) : FrameSmooth (T i) (s i) := (D.sections B eq i).comp (hbase i)
  let g (i : B.charts) (z : U i) := (i.val.trivialization ⟨a z.val,z.property⟩).2
  have he (i) (z : U i) : B.action.act (s i z) (g i z) = a z.val :=
    (chart_action (D := B) i _ z.property).symm
  have hr (i) (z : U i) : Grass.right (s i z) (ρ (g i z)) = a z.val := by
    have h := he i z
    rw [D.act_eq B eq] at h
    exact h
  constructor
  · intro ha
    apply FrameSmooth.localize U ho cover
    intro i
    have hg : IsSmooth (T i) D.C.L (g i) :=
      Geo0702.Holonomy.Induced.smooth_group_coordinate B i _ (smooth_comp (inc i) ha)
        (fun z => z.property)
    have hh := (hs i).act (g := fun z => ρ (g i z)) ((D.C.test (T i) _).mp hg)
    simp_rw [hr i] at hh
    exact hh
  · intro ha
    apply smooth_of_restrictions U ho cover
    intro i
    have hg : IsSmooth (T i) D.C.L (g i) :=
      (D.C.test (T i) _).mpr (smooth_change (hs i) (ha.comp (inc i)) _ (hr i))
    have hsec : IsSmooth (T i) B.totalManifold (s i) :=
      smooth_comp (hbase i) (Geo0702.Holonomy.Induced.smooth_chart_section B i _
        i.val.isOpen_baseSet rfl)
    have h := smooth_comp (smooth_pair B.actionProduct (s i) (g i) hsec hg) B.smooth_action
    exact (show (fun z : U i => B.action.act (s i z) (g i z)) = (fun z => a z.val)
      from funext (he i)) ▸ h

include eq in
lemma test (M : Manifold m .euclidean Y) (a : Y → Stiefel K r ↑N) :
    IsSmooth M B.totalManifold a ↔ FrameSmooth M a := by
  constructor
  · intro h
    exact (D.criterion B eq M a (smooth_comp (f := a) (g := B.proj) h B.smooth_proj)).mp h
  · intro h
    apply (D.criterion B eq M a ?_).mpr h
    rw [D.proj_eq B eq]
    exact D.smooth M a h

include eq in
lemma principal_projected (I : Fin r ↪ Fin N) (x : X) (hx : under x ∈ patch I) :
    ∃ c ∈ B.charts, ∃ _h : x ∈ c.baseSet,
      c.baseSet ⊆ under ⁻¹' patch I ∧ ∀ y : c.baseSet,
        Projected I (c.trivialization.symm (y,1)).val := by
  rw [eq]
  obtain ⟨c,rfl,hc⟩ := D.section_at I x hx
  refine ⟨D.chart c,⟨c,rfl⟩,hc,c.within_patch,?_⟩
  intro y
  change Projected c.I ((D.chart c).section y)
  rw [D.chart_section c y]
  exact c.projected y

end SpanData

lemma ordinary_data (K : Type) [RCLike K] (N r : ℕ) :
    Nonempty (SpanData (grassModel K N r) spanMap id (MonoidHom.id (isometryGroup K r))) := by
  refine ⟨⟨isoModel K r,Function.injective_id,IsInducing.id,span_quotient.continuous,
    span_right,frame_change,fun M a h => smooth_span M a h,?_⟩⟩
  intro I x hx
  obtain ⟨b,hb,he⟩ := projected_section K I
  exact ⟨⟨patch I,patch_open _,b,fun y => (he y).1,hb,I,fun _ h => h,fun y => (he y).2⟩,rfl,hx⟩

def ordinaryGeometry (K : Type) [RCLike K] (N r : ℕ) : Geometry K N r := by
  let D := (ordinary_data K N r).some
  let B := D.upgrade.choose
  have h : B.toPrincipalBundle = D.bundle := D.upgrade.choose_spec
  exact {
    model := grassModel K N r
    cover := patches_cover
    graph := graph_data K
    image := fun M A => grass_image M A
    charts := {
      groupModel := D.C
      bundle := B
      projection := D.proj_eq B h
      action := by intro a g; rw [D.act_eq B h]; rfl
      test := fun M f => D.test B h M f
      projected := D.principal_projected B h
      taut := tautChart
      source := fun _ => rfl
      target := fun _ => rfl
      formula := fun _ _ _ => rfl
      linear := fiber_chart
      transition := taut_transition } }

lemma projected_sign (I : Fin r ↪ Fin N) (a : Stiefel ℝ r ↑N) (ha : Projected I a)
    (g : isometryGroup ℝ r) (hg : ∀ j, ∃ c : ℝ, c ≠ 0 ∧
      g.val (Pi.single j 1) = c • Pi.single j 1) :
    Projected I (Grass.right a g) := by
  have hc (j : Fin r) : ∃ c : ℝ, c ≠ 0 ∧
      (entries (Grass.right a g)).col j = c • (entries a).col j := by
    obtain ⟨c,h,he⟩ := hg j
    refine ⟨c,h,?_⟩
    funext i
    change a.eval (g.val (Pi.single j 1)) i.val = _
    rw [he,map_smul]
    rfl
  intro k
  rw [← projector_frame,span_right,projector_frame,← ha k]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨c,_,he⟩ := hc j
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨c,hn,he⟩ := hc j
    have eq : (entries a).col j = c⁻¹ • (entries (Grass.right a g)).col j := by
      rw [he,inv_smul_smul₀ hn]
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)

lemma choose_sheet (I : Fin r ↪ Fin N) (x : Oriented r ↑N) (hx : forget x ∈ patch I) :
    ∃ b : patch (K := ℝ) I → Stiefel ℝ r ↑N,
      FrameSmooth (openManifold (grassModel ℝ N r) _ (patch_open I)) b ∧
      (∀ y, spanMap (b y) = y.val ∧ Projected I (b y)) ∧
      orientedSpan (b ⟨forget x,hx⟩) = x := by
  obtain ⟨b,hb,h⟩ := projected_section ℝ I
  obtain ⟨a,rfl⟩ := oriented_quotient.surjective x
  let y : patch (K := ℝ) I := ⟨spanMap a,hx⟩
  obtain ⟨g,hg⟩ := frame_change (b y) a (h y).1
  rcases det_cases g with hpos|hneg
  · exact ⟨b,hb,h,Quotient.sound (s := rotationRel r ↑N)
      ⟨⟨g,(rotation_det g).mpr hpos⟩,hg⟩⟩
  cases isEmpty_or_nonempty (Fin r) with
  | inl hr => norm_num [det_isEmpty] at hneg
  | inr hr =>
    obtain ⟨f,hf,hcol⟩ := negative_isometry hr.some
    refine ⟨fun z => Grass.right (b z) f,hb.act (g := fun _ => f)
      (fun v p _ => VectorSmoothAt.const _ _ p),fun z =>
      ⟨(span_right _ _).trans (h z).1,projected_sign I _ (h z).2 f hcol⟩,?_⟩
    apply minor_ext I (orientedSpan (Grass.right (b y) f)) (orientedSpan a) ((span_right (b y) f).trans (h y).1)
    change 0 < (pivot I (entries (Grass.right (b y) f))).det * (pivot I (entries a)).det
    have e := pivot_right I (b y) g
    rw [hg,hneg] at e
    rw [pivot_right,hf,← e]
    exact mul_self_pos.mpr ((patch_iff I a).mp hx)

abbrev orientedGrass (N r : ℕ) := orientedModel (grassModel ℝ N r)

/-- Choose the correct orientation at the center and restrict to the open set on which the signs still agree. -/
lemma oriented_section (I : Fin r ↪ Fin N) (x : Oriented r ↑N) (hx : forget x ∈ patch I) :
    ∃ c : LocalFrame (orientedGrass N r) orientedSpan forget, c.I = I ∧ x ∈ c.U := by
  obtain ⟨b,hb,he,hx'⟩ := choose_sheet I x hx
  let V := forget ⁻¹' (patch (K := ℝ) I)
  have hv : IsOpen V := (patch_open I).preimage forget_cont
  let p : V → patch (K := ℝ) I := fun z => ⟨forget z.val,z.property⟩
  have hp : Continuous p := (forget_cont.comp continuous_subtype_val).subtype_mk _
  let W := {z : V | 0 < minor I (orientedSpan (b (p z))) * minor I z.val}
  have hw : IsOpen W := isOpen_lt continuous_const
    (((minor_cont I).comp (oriented_quotient.continuous.comp (hb.continuous.comp hp))).mul
      ((minor_cont I).comp continuous_subtype_val))
  let U := (Subtype.val : V → _) '' W
  have hu : IsOpen U := hv.isOpenEmbedding_subtypeVal.isOpenMap W hw
  have hsub : U ⊆ V := by rintro _ ⟨z,_,rfl⟩; exact z.property
  let f : U → patch (K := ℝ) I := fun z => ⟨forget z.val,hsub z.property⟩
  have inc : IsSmooth (openManifold (orientedGrass N r) U hu) (orientedGrass N r) Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold _ _ hu).choose_spec.2.2
  have hf : IsSmooth (openManifold (orientedGrass N r) U hu)
      (openManifold (grassModel ℝ N r) _ (patch_open I)) f :=
    smooth_to_open (patch_open I) _ (smooth_comp inc (smooth_forget _)) (fun z => hsub z.property)
  have hproj (z : U) : orientedSpan (b (f z)) = z.val := by
    apply minor_ext I (orientedSpan (b (f z))) z.val (he (f z)).1
    obtain ⟨_,⟨w,hw,rfl⟩⟩ := z
    exact hw
  refine ⟨⟨U,hu,fun z => b (f z),hproj,hb.comp hf,I,hsub,fun z => (he (f z)).2⟩,rfl,?_⟩
  refine ⟨⟨x,hx⟩,?_,rfl⟩
  change 0 < minor I (orientedSpan (b ⟨forget x,hx⟩)) * minor I x
  rw [hx']
  exact mul_self_pos.mpr ((minor_patch I x).mp hx)

def orientedData (N r : ℕ) :
    SpanData (orientedGrass N r) orientedSpan forget (rotationGroup r).subtype where
  C := rotationModel r
  inj := Subtype.val_injective
  ind := IsInducing.subtypeVal
  cont := oriented_quotient.continuous
  act a g := (Quotient.sound (s := rotationRel r ↑N) ⟨g,rfl⟩ :
    orientedSpan a = orientedSpan (Grass.right a g.val)).symm
  orbit _ _ h := Quotient.exact h
  smooth M a h := oriented_lift _ M _ (oriented_quotient.continuous.comp h.continuous)
    (smooth_span M a h)
  section_at := oriented_section

def orientedGeometry (N r : ℕ) : OrientedGeometry (ordinaryGeometry ℝ N r) := by
  let D := orientedData N r
  let B := D.upgrade.choose
  have h : B.toPrincipalBundle = D.bundle := D.upgrade.choose_spec
  exact {
    model := orientedGrass N r
    smooth := smooth_forget (grassModel ℝ N r)
    sheets := sheets (grassModel ℝ N r)
    image := fun M A => oriented_image M A
    charts := {
      groupModel := D.C
      bundle := B
      projection := D.proj_eq B h
      action := by intro a g; rw [D.act_eq B h]; rfl
      test := fun M f => D.test B h M f
      projected := D.principal_projected B h
      taut := orientedTautChart
      source := fun _ => rfl
      target := fun _ => rfl
      formula := fun _ _ _ => rfl
      linear := fun I x => fiber_chart I (forget x)
      transition := oriented_transition } }

theorem models : finiteModels := by
  intro N r
  exact ⟨⟨ordinaryGeometry ℂ N r⟩,ordinaryGeometry ℝ N r,⟨orientedGeometry N r⟩⟩

end JointTopology.Bundles.SmoothGrass
