import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SmallChainHomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StdSimplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FlagComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.AlexanderWhitney
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology

noncomputable section
open Classical P202Specs.SingularChains SmoothManifolds.ModelData
namespace IndexGeometry.TOP08.FlagComparison
open DualCells LocalSpec Structures
open P202Specs.AlexanderWhitney P202.AlexanderWhitney
universe v
variable {X V : Type} [TopologicalSpace X] {K : Structures.Complex V}
  {h : Triangulation K X} {n k : ℕ}

lemma of_flag {s : S X n} (hs : flag h s) : simplex h s := by
  obtain ⟨f,hf,hK,he⟩ := hs
  exact ⟨f,hf,fun i => ⟨(hK i).1,Finset.card_pos.mp (by rw [(hK i).2]; omega)⟩,he⟩

lemma simplex_restrict {s : S X n} {r : S X k} (hs : simplex h s)
    (j : Fin (k+1) → Fin (n+1)) (hj : StrictMono j)
    (g : D k → D n) (hg : ∀ t, (g t).weights = t.weights.mapDomain j)
    (hr : ∀ t, eval r t = eval s (g t)) : simplex h r := by
  obtain ⟨f,hf,hK,he⟩ := hs
  refine ⟨f ∘ j,hf.comp hj,fun i => hK _,fun t v => ?_⟩
  rw [hr,he,hg]
  let u (i) := if v ∈ f i then ((f i).card : ℝ)⁻¹ else 0
  have H : (t.weights.mapDomain j).sum (fun i z => z * u i) =
      t.weights.sum (fun i z => z * u (j i)) :=
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)] at H
  exact H

lemma simplex_face {s : S X (n+1)} (hs : simplex h s) (i : Fin (n+2)) :
    simplex h (face i s) :=
  simplex_restrict hs i.succAbove (Fin.strictMono_succAbove i) (faceInclusion i)
    (P202.SingularChains.faceInclusion_weights i) (fun _ => rfl)

lemma simplex_interval {s : S X n} (hs : simplex h s) (a k : ℕ) (e : a+k ≤ n) :
    simplex h (interval s a k e) := by
  apply simplex_restrict (k := k) hs (fun i : Fin (k+1) => ⟨a+i.val,by omega⟩) _ 
    (SimplexCategory.toTop₀.map (intervalInclusion a k n e)).hom
    (interval_weights a k n e) (fun _ => rfl)
  intro i j hij
  exact Nat.add_lt_add_left hij a

theorem closure : closureStatement := by
  intro X V _ K h
  exact ⟨fun _ hs => simplex_face hs,fun e s hs =>
    ⟨simplex_interval (of_flag hs) _ _ _,simplex_interval (of_flag hs) _ _ _⟩⟩

-- Geometry adapted from the split draft, independently of the parent module.
open Set
open scoped Topology
/-- A subcomplex contains every face of the carrier of each of its points. -/
def faceClosed (h : Triangulation K X) (B : Set X) :=
  ∀ x ∈ B, ∀ y : X, (∀ v, (h.symm x).val v = 0 → (h.symm y).val v = 0) → y ∈ B

/-- Any injective local map defined around a chart-interior point takes that
point to the interior. The zero dimensional model has empty boundary. -/
lemma interior_image (M : PLManifold) {U : Set M} (ho : IsOpen U)
    (f : U → M) (hc : Continuous f) (hi : Function.Injective f) (z : U)
    (c : ModelChart M.dim M.kind M) (hz : z.val ∈ c.source)
    (hz' : (c z.val).val ∈ interior (modelSet M.dim M.kind)) : f z ∉ bd M := by
  rintro ⟨d,_,hd,hn⟩
  have hdim : 1 ≤ M.dim := by
    by_contra! h
    have H : ∀ (n : ℕ) (k : SmoothManifolds.ModelKind), n < 1 → modelSet n k = univ := by
      intro n k hk
      have : n = 0 := by omega
      subst n
      cases k <;> rfl
    have hu : interior (modelSet M.dim M.kind) = univ := by rw [H _ _ h, interior_univ]
    exact hn (hu.symm ▸ (mem_univ _ : (d (f z)).val ∈ (univ : Set (Euclidean M.dim))))
  let A := Subtype.val '' (f ⁻¹' d.source)
  have hA : IsOpen A := ho.isOpenMap_subtype_val _ (d.open_source.preimage hc)
  obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp (c.isOpen_inter_preimage_symm hA)
  let e : EuclideanSpace ℝ (Fin M.dim) ≃ₜ Euclidean M.dim :=
    PiLp.homeomorph 2 (fun _ => ℝ)
  let V := e ⁻¹' (W ∩ interior (modelSet M.dim M.kind))
  have hV : IsOpen V := (hW.inter isOpen_interior).preimage e.continuous
  have hw : (c z.val).val ∈ W := by
    change c z.val ∈ Subtype.val ⁻¹' W
    rw [he]
    exact ⟨c.map_source hz, z, hd, (c.left_inv hz).symm⟩
  let u : V := ⟨e.symm (c z.val).val, by
    change e (e.symm (c z.val).val) ∈ W ∩ interior (modelSet M.dim M.kind)
    rw [e.apply_symm_apply]
    exact ⟨hw,hz'⟩⟩
  let g : V → ModelSpace M.dim M.kind := fun t => ⟨e t.val, interior_subset t.property.2⟩
  have hg : Continuous g := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have G (t : V) : g t ∈ c.target ∩ c.symm ⁻¹' A := by
    rw [← he]
    exact t.property.1
  let j : V → U := fun t => ⟨c.symm (g t), by
    obtain ⟨y,_,hy⟩ := (G t).2
    exact hy ▸ y.property⟩
  have hj : Continuous j := (c.symm.continuousOn.comp_continuous hg (fun t => (G t).1)).subtype_mk _
  have ij : Function.Injective j := by
    intro t s h
    have H := c.symm.injOn (G t).1 (G s).1 (congrArg Subtype.val h)
    exact Subtype.ext (e.injective (congrArg Subtype.val H))
  have hjd (t : V) : f (j t) ∈ d.source := by
    obtain ⟨y,hy,heq⟩ := (G t).2
    rwa [← show y = j t from Subtype.ext heq]
  let F : V → EuclideanSpace ℝ (Fin M.dim) := fun t => e.symm (d (f (j t))).val
  have hF : Continuous F := e.symm.continuous.comp (continuous_subtype_val.comp
    (d.continuousOn.comp_continuous (hc.comp hj) hjd))
  have iF : Function.Injective F := fun t s h =>
    ij (hi (d.injOn (hjd t) (hjd s) (Subtype.ext (e.symm.injective h))))
  have op := (P202.InvarianceDomain.invarianceDomain _ hdim V hV F hF iF).2.1
  apply hn
  apply interior_maximal (show e '' range F ⊆ modelSet M.dim M.kind from by
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    unfold F
    rw [e.apply_symm_apply]
    exact (d (f (j t))).property) (e.isOpenMap _ op)
  have gu : g u = c z.val := Subtype.ext (e.apply_symm_apply _)
  have ju : j u = z := Subtype.ext ((congrArg c.symm gu).trans (c.left_inv hz))
  exact ⟨F u, mem_range_self _, (e.apply_symm_apply _).trans (by rw [ju])⟩
lemma carrier_face (x : ↥(realization K)) (s : Finset V) (h : ∀ v, v ∉ s → x.val v = 0) :
    x.val ∈ faceSet s := by
  obtain ⟨t,_,ht⟩ := Set.mem_iUnion₂.mp x.property
  refine ⟨ht.1,h,?_⟩
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := t)) (fun v _ hv => h v hv),
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := s)) (fun v _ hv => ht.2.1 v hv)]
  exact ht.2.2

/-- Translate in barycentric coordinates near a point of the same open face. -/
lemma local_translation (x z : ↥(realization K)) (s : Finset V)
    (hx : x.val ∈ faceSet s) (hz : z.val ∈ faceSet s)
    (px : ∀ i ∈ s, 0 < x.val i) (pz : ∀ i ∈ s, 0 < z.val i) :
    ∃ U : Set ↥(realization K), IsOpen U ∧ ∃ h : z ∈ U, ∃ f : U → ↥(realization K), Continuous f ∧
      Function.Injective f ∧ f ⟨z,h⟩ = x := by
  let U := ⋂ i ∈ s, {w : ↥(realization K) | 0 < w.val i ∧ z.val i < w.val i + x.val i}
  have ho : IsOpen U := by
    apply isOpen_biInter_finset
    intro i _
    have hc : Continuous (fun w : ↥(realization K) => w.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt continuous_const (hc.add continuous_const))
  have h : z ∈ U := by
    simp only [U, mem_iInter, mem_ofPred_eq]
    exact fun i hi => ⟨pz i hi, lt_add_of_pos_right _ (px i hi)⟩
  let F (w : U) := w.val.val + x.val - z.val
  have HF (w : U) : F w ∈ realization K := by
    obtain ⟨t,ht,hw⟩ := mem_iUnion₂.mp w.val.property
    have H (i) (hi : i ∈ s) : 0 < w.val.val i ∧ z.val i < w.val.val i + x.val i :=
      mem_iInter₂.mp w.property i hi
    have sub : s ⊆ t := fun i hi => by
      by_contra hn
      exact (H i hi).1.ne' (hw.2.1 i hn)
    have X := carrier_face x t (fun i hi => hx.2.1 i (mt (@sub i) hi))
    have Z := carrier_face z t (fun i hi => hz.2.1 i (mt (@sub i) hi))
    refine mem_iUnion₂.mpr ⟨t,ht,?_,?_,?_⟩
    · intro i
      by_cases hi : i ∈ s
      · exact (sub_pos.mpr (H i hi).2).le
      · simpa [F,hx.2.1 i hi,hz.2.1 i hi] using hw.1 i
    · intro i hi
      simp [F, hw.2.1 i hi, X.2.1 i hi, Z.2.1 i hi]
    · simp only [F,Pi.sub_apply,Pi.add_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,
        hw.2.2,X.2.2,Z.2.2,add_sub_cancel_right]
  refine ⟨U,ho,h,fun w => ⟨F w,HF w⟩,?_,?_,?_⟩
  · exact (((continuous_subtype_val.comp continuous_subtype_val).add continuous_const).sub
      continuous_const).subtype_mk _
  · intro a b hab
    exact Subtype.ext (Subtype.ext (add_right_cancel (sub_left_inj.mp (congrArg Subtype.val hab))))
  · exact Subtype.ext (add_sub_cancel_left _ _)

lemma approach_face (x y : ↥(realization K)) (h : ∀ v, x.val v = 0 → y.val v = 0)
    (O : Set ↥(realization K)) (ho : IsOpen O) (hy : y ∈ O) :
    ∃ z ∈ O, ∃ s : Finset V, x.val ∈ faceSet s ∧ z.val ∈ faceSet s ∧
      (∀ i ∈ s, 0 < x.val i) ∧ (∀ i ∈ s, 0 < z.val i) := by
  obtain ⟨t,ht,xt⟩ := mem_iUnion₂.mp x.property
  let s := t.filter (fun i => x.val i ≠ 0)
  have hs : s ∈ K.faces := K.down ht (Finset.filter_subset _ _)
  have hx : ∀ i, i ∉ s → x.val i = 0 := fun i hi => by
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Classical.byContradiction fun e => hn (xt.2.1 i e), hn⟩)
  have X := carrier_face x s hx
  have Y := carrier_face y s (fun i hi => h i (hx i hi))
  have px : ∀ i ∈ s, 0 < x.val i := fun i hi =>
    lt_of_le_of_ne (X.1 i) (Ne.symm (Finset.mem_filter.mp hi).2)
  obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp ho
  let f (u : ℝ) := u • x.val + (1-u) • y.val
  have cf : Continuous f := by unfold f; fun_prop
  have H : f 0 ∈ W := by simpa [f] using (show y.val ∈ W from hy)
  obtain ⟨u,hu,hu'⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)
    (mem_nhdsWithin_of_mem_nhds
      (((hw.preimage cf).inter isOpen_Iio).mem_nhds ⟨H,(zero_lt_one : (0:ℝ) < 1)⟩)))
  have hu0 : 0 < u := hu
  have hu1 : 0 ≤ 1-u := sub_nonneg.mpr (le_of_lt hu'.2)
  have Z : f u ∈ faceSet s := by
    refine ⟨fun i => add_nonneg (mul_nonneg hu0.le (X.1 i)) (mul_nonneg hu1 (Y.1 i)),?_,?_⟩
    · intro i hi
      simp [f,hx i hi,Y.2.1 i hi]
    · simp [f,Finset.sum_add_distrib,← Finset.mul_sum,X.2.2,Y.2.2]
  refine ⟨⟨f u,mem_iUnion₂.mpr ⟨s,hs,Z⟩⟩,hu'.1,s,X,Z,px,?_⟩
  exact fun i hi => add_pos_of_pos_of_nonneg (mul_pos hu0 (px i hi)) (mul_nonneg hu1 (Y.1 i))

lemma interior_patch (M : PLManifold) {y : M} (hy : y ∉ bd M) :
    ∃ c : ModelChart M.dim M.kind M, ∃ O : Set M, IsOpen O ∧ y ∈ O ∧
      ∀ z ∈ O, z ∈ c.source ∧ (c z).val ∈ interior (modelSet M.dim M.kind) := by
  obtain ⟨c,hc,h⟩ := M.data.covers y
  refine ⟨c,_,c.isOpen_inter_preimage (isOpen_interior.preimage continuous_subtype_val),
    ⟨h,?_⟩,fun _ hz => hz⟩
  exact Classical.byContradiction (fun hn => hy ⟨c,hc,h,hn⟩)

theorem boundary_closed (M : PLManifold) : IsClosed (bd M) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨c,O,ho,hy,h⟩ := interior_patch M hy
  apply Filter.mem_of_superset (ho.mem_nhds hy)
  intro z hz
  exact interior_image M ho Subtype.val continuous_subtype_val Subtype.val_injective
    ⟨z,hz⟩ c (h z hz).1 (h z hz).2

theorem boundary_subcomplex (M : PLManifold) (h : Triangulation K M) :
    faceClosed h (bd M) := by
  intro x hx y hxy
  by_contra hy
  obtain ⟨c,O,ho,hyo,hc⟩ := interior_patch M hy
  obtain ⟨z,hz,s,X,Z,px,pz⟩ := approach_face (h.symm x) (h.symm y) hxy
    (h ⁻¹' O) (ho.preimage h.continuous) (by simpa)
  obtain ⟨U,hu,hzu,f,cf,fi,hf⟩ := local_translation _ _ s X Z px pz
  let W := h.symm ⁻¹' U
  let j : W → U := fun t => ⟨h.symm t.val,t.property⟩
  have cj : Continuous j := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have ij : Function.Injective j := fun _ _ he =>
    Subtype.ext (h.symm.injective (congrArg Subtype.val he))
  let t : W := ⟨h z,by simpa [W]⟩
  have E : j t = ⟨z,hzu⟩ := Subtype.ext (h.symm_apply_apply _)
  have H := interior_image M (hu.preimage h.symm.continuous) (h ∘ f ∘ j)
    (h.continuous.comp (cf.comp cj)) (h.injective.comp (fi.comp ij)) t c
    (hc _ hz).1 (hc _ hz).2
  apply H
  simpa only [Function.comp_apply,E,hf,h.apply_symm_apply] using hx

private lemma open_euclidean_image (M : PLManifold) {U : Set (EuclideanSpace ℝ (Fin M.dim))}
    (hU : IsOpen U) (f : U → M) (cf : Continuous f) (fi : Function.Injective f)
    (x : U) (c : ModelChart M.dim M.kind M) (hx : f x ∈ c.source) :
    f x ∈ interior (range f) ∧ (c (f x)).val ∈ interior (modelSet M.dim M.kind) := by
  let V := Subtype.val '' (f ⁻¹' c.source)
  have hv : IsOpen V := hU.isOpenMap_subtype_val _ (c.open_source.preimage cf)
  let j : V → U := fun z => ⟨z.val,by
    obtain ⟨a,_,e⟩ := z.property
    exact e ▸ a.property⟩
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have hj (z : V) : f (j z) ∈ c.source := by
    obtain ⟨a,ha,e⟩ := z.property
    rwa [← show a = j z from Subtype.ext e]
  let e : EuclideanSpace ℝ (Fin M.dim) ≃ₜ Euclidean M.dim :=
    PiLp.homeomorph 2 (fun _ => ℝ)
  let F : V → EuclideanSpace ℝ (Fin M.dim) := fun z => e.symm (c (f (j z))).val
  have cF : Continuous F := e.symm.continuous.comp (continuous_subtype_val.comp
    (c.continuousOn.comp_continuous (cf.comp cj) hj))
  have iF : Function.Injective F := by
    intro a b h
    have H := fi (c.injOn (hj a) (hj b) (Subtype.ext (e.symm.injective h)))
    have E := congrArg Subtype.val H
    exact Subtype.ext E
  have op : IsOpen (range F) := by
    by_cases h : 1 ≤ M.dim
    · exact (P202.InvarianceDomain.invarianceDomain _ h V hv F cF iF).2.1
    · have h0 : M.dim = 0 := by omega
      have d : DiscreteTopology (EuclideanSpace ℝ (Fin M.dim)) := by
        rw [h0]
        infer_instance
      exact isOpen_discrete _
  let W := e '' range F
  have hw : IsOpen W := e.isOpenMap _ op
  have hW : W ⊆ modelSet M.dim M.kind := by
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    unfold F
    rw [e.apply_symm_apply]
    exact (c (f (j t))).property
  let t : V := ⟨x.val,x,hx,rfl⟩
  have hmem : (c (f x)).val ∈ W := ⟨F t,mem_range_self _,e.apply_symm_apply _⟩
  refine ⟨?_,interior_maximal hW hw hmem⟩
  apply interior_maximal _ (c.isOpen_inter_preimage (hw.preimage continuous_subtype_val))
    (show f x ∈ c.source ∩ c ⁻¹' Subtype.val ⁻¹' W from ⟨hx,hmem⟩)
  rintro y ⟨hy,_,⟨a,rfl⟩,ha⟩
  exact ⟨j a,c.injOn (hj a) hy (Subtype.ext ((e.apply_symm_apply _).symm.trans ha))⟩

def siteWeights (u : EuclideanSpace ℝ (Fin n)) : Fin (n+1) → ℝ :=
  Fin.cons (1 - ∑ i, u i) (fun i => u i)

lemma siteWeights_cont (i : Fin (n+1)) :
    Continuous (fun u : EuclideanSpace ℝ (Fin n) => siteWeights u i) := by
  cases i using Fin.cases with
  | zero => simp only [siteWeights,Fin.cons_zero]; fun_prop
  | succ i => simp only [siteWeights,Fin.cons_succ]; fun_prop

lemma top_face_open (M : PLManifold) (h : Triangulation K M) {s : Finset V}
    (hs : s ∈ K.faces) (hn : s.card = M.dim+1)
    (x : M) (hx : (h.symm x).val ∈ faceSet s) (hp : ∀ i ∈ s, 0 < (h.symm x).val i) :
    x ∈ interior {y | (h.symm y).val ∈ faceSet s} ∧ x ∉ bd M := by
  let e : ↥s ≃ Fin (M.dim+1) := Fintype.equivFinOfCardEq (by simpa using hn)
  let U := {u : EuclideanSpace ℝ (Fin M.dim) | ∀ i, 0 < siteWeights u i}
  have hU : IsOpen U := by
    simp only [U,ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (siteWeights_cont i)
  let F (u : U) (v : V) := if hv : v ∈ s then siteWeights u.val (e ⟨v,hv⟩) else 0
  have H (u : U) (v : ↥s) : F u v.val = siteWeights u.val (e v) := by simp [F]
  have hf (u : U) : F u ∈ faceSet s := by
    refine ⟨fun i => ?_,fun i hi => by simp [F,hi],?_⟩
    · unfold F; split
      · exact (u.property _).le
      · exact le_rfl
    · rw [← Finset.sum_attach]
      change ∑ i : ↥s, F u i.val = 1
      simp_rw [H]
      rw [Equiv.sum_comp e (siteWeights u.val), Fin.sum_univ_succ]
      simp [siteWeights]
  have cf : Continuous F := by
    apply continuous_pi
    intro v
    by_cases hv : v ∈ s
    · simp only [F,dite_eq_left hv]
      exact (siteWeights_cont _).comp continuous_subtype_val
    · simp only [F,dite_eq_right hv]; exact continuous_const
  let j : U → ↥(realization K) := fun u => ⟨F u,mem_iUnion₂.mpr ⟨s,hs,hf u⟩⟩
  have ij : Function.Injective j := by
    intro u v huv
    apply Subtype.ext
    ext i
    have E : F u (e.symm i.succ).val = F v (e.symm i.succ).val :=
      congrArg (fun t : ↥(realization K) => t.val (e.symm i.succ).val) huv
    simpa only [H, e.apply_symm_apply, siteWeights, Fin.cons_succ] using E
  let a (i : Fin (M.dim+1)) := (h.symm x).val (e.symm i).val
  have ha : ∑ i, a i = 1 := by
    unfold a
    rw [Equiv.sum_comp e.symm (fun i : ↥s => (h.symm x).val i.val)]
    exact (Finset.sum_attach s (h.symm x).val).trans hx.2.2
  let u : EuclideanSpace ℝ (Fin M.dim) := WithLp.toLp 2 (fun i => a i.succ)
  have hu : siteWeights u = a := by
    funext i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ] at ha
      change 1 - ∑ i : Fin M.dim, a i.succ = a 0
      linarith
    | succ i => simp [siteWeights,u]
  let z : U := ⟨u,fun i => by rw [hu]; exact hp _ (e.symm i).property⟩
  have hz : h (j z) = x := by
    apply h.symm.injective
    rw [h.symm_apply_apply]
    apply Subtype.ext
    funext i
    change F z i = _
    by_cases hi : i ∈ s
    · simp [F,hi,z,hu,a]
    · simp [F,hi,hx.2.1 i hi]
  have G (c : ModelChart M.dim M.kind M) (hc : x ∈ c.source) :
      x ∈ interior (range (h ∘ j)) ∧ (c x).val ∈ interior (modelSet M.dim M.kind) := by
    rw [← hz] at hc ⊢
    exact open_euclidean_image M hU (h ∘ j) (h.continuous.comp (cf.subtype_mk _))
      (h.injective.comp ij) z c hc
  obtain ⟨c,_,hc⟩ := M.data.covers x
  refine ⟨interior_mono ?_ (G c hc).1,?_⟩
  · rintro _ ⟨w,rfl⟩
    change (h.symm (h (j w))).val ∈ faceSet s
    rw [h.symm_apply_apply]
    exact hf w
  · rintro ⟨d,_,hd,hb⟩
    exact hb (G d hd).2

def bary (s : Finset V) (v : V) : ℝ := if v ∈ s then (s.card : ℝ)⁻¹ else 0

lemma bary_pos {s : Finset V} {v : V} (h : v ∈ s) : 0 < bary s v := by
  have hp := Finset.card_pos.mpr (show s.Nonempty from ⟨_,h⟩)
  rw [bary,ite_eq_left h]
  positivity

lemma bary_mem {s : Finset V} (hs : s.Nonempty) : bary s ∈ faceSet s := by
  have hp := Finset.card_pos.mpr hs
  refine ⟨fun v => ?_,fun v hv => by simp [bary,hv],?_⟩
  · unfold bary; split <;> positivity
  · rw [Finset.sum_congr (s₁ := s) (f := bary s) rfl (g := fun _ => (s.card : ℝ)⁻¹)
        (fun v hv => ite_eq_left hv), Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

theorem dimension_bound (M : PLManifold) (h : Triangulation K M) {s : Finset V}
    (hs : s ∈ K.faces) : s.card ≤ M.dim+1 := by
  by_contra! hgt
  obtain ⟨t,ht,hcard⟩ := Finset.exists_subset_card_eq hgt.le
  have hne : t.Nonempty := Finset.card_pos.mp (by omega)
  have hns : s.Nonempty := hne.mono ht
  let x : ↥(realization K) := ⟨bary s, mem_iUnion₂.mpr ⟨s,hs,bary_mem hns⟩⟩
  let y : ↥(realization K) := ⟨bary t, mem_iUnion₂.mpr ⟨t,K.down hs ht,bary_mem hne⟩⟩
  let U := {u : M | (h.symm u).val ∈ faceSet t}
  have hy : h y ∈ interior U := (top_face_open M h (K.down hs ht) hcard _ (by
    rw [h.symm_apply_apply]; exact bary_mem hne) (by
    rw [h.symm_apply_apply]; exact fun _ hi => bary_pos hi)).1
  have sub (v : V) (e : x.val v = 0) : y.val v = 0 :=
    (bary_mem hne).2.1 v (fun hv => (bary_pos (ht hv)).ne' e)
  obtain ⟨z,hz,u,X,Z,_,pz⟩ := approach_face x y sub (h ⁻¹' interior U)
    (isOpen_interior.preimage h.continuous) hy
  have H : (h.symm (h z)).val ∈ faceSet t := interior_subset (s := U) (show h z ∈ interior U from hz)
  rw [h.symm_apply_apply] at H
  apply (not_lt.mpr (show s.card ≤ M.dim+1 from ?_)) hgt
  rw [← hcard]
  apply Finset.card_le_card
  intro v hv
  have hu : v ∈ u := Classical.byContradiction fun hn => (bary_pos hv).ne' (X.2.1 v hn)
  exact Classical.byContradiction fun hn => (pz v hu).ne' (H.2.1 v hn)


lemma simplex_dim (M : PLManifold) {h : Triangulation K M} {s : S M n}
    (hs : simplex h s) : n ≤ M.dim := by
  obtain ⟨f,hf,hK,_⟩ := hs
  have mono : Monotone (fun j => (f j).card - j.val) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    have H := Finset.card_lt_card (hf (Fin.castSucc_lt_succ (i := j)))
    simp only [Fin.val_castSucc,Fin.val_succ]
    omega
  have lo := mono (Fin.zero_le (Fin.last n))
  simp only [Fin.val_zero,Fin.val_last] at lo
  have h0 := Finset.card_pos.mpr (hK 0).2
  have hl := dimension_bound M h (hK (Fin.last _)).1
  omega

lemma high_chains_eq_zero (M : PLManifold) {h : Triangulation K M} {L : System.{0,v} M}
    (hn : M.dim < n) {z : Cn L n} (hz : chains h z) : z = 0 := by
  ext s
  exact hz s fun hs => hn.not_ge (simplex_dim M hs)

lemma high_flagExact (M : PLManifold) (h : Triangulation K M) (L : System.{0,v} M)
    (A : Set M) (hn : M.dim < n) (a : Co L n) : flagExact h L A a := by
  cases n with
  | zero => omega
  | succ n =>
    exact ⟨0,fun _ _ _ => rfl,fun _ hs => (hn.not_ge (simplex_dim M hs)).elim⟩

variable {L : System.{0,v} X} {A : Set X}

lemma restrict_cocycle (h : Triangulation K X) {a : Co L n} (ha : cocycle L A a) :
    flagCocycle h L A a :=
  ⟨fun s _ => ha.1 s,fun s _ => congrFun ha.2 s⟩

lemma restrict_exact (h : Triangulation K X) {a : Co L n} (ha : exactCo L A a) :
    flagExact h L A a := by
  cases n with
  | zero => exact fun s _ => congrFun ha s
  | succ n =>
    obtain ⟨b,hb,he⟩ := ha
    exact ⟨b,fun s _ => hb s,fun s _ => congrFun he s⟩

lemma chains_boundary {z : Cn L (n+1)} (hz : chains h z) : chains h (d L n z) := by
  classical
  have E := DirectSum.sum_support_of z
  intro s hs
  rw [← E, map_sum, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : simplex h t
  · change d L n (incl L t (z t)) s = 0
    rw [d, incl, DirectSum.toModule_lof, LinearMap.sum_apply, DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have ne : face i t ≠ s := fun e => hs (e ▸ simplex_face ht i)
    rw [LinearMap.smul_apply, LinearMap.comp_apply, DFinsupp.smul_apply]
    unfold incl insertCoeff
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ ne.symm, smul_zero]
  · simp [hz t ht]
section
open CategoryTheory
variable {p : ℕ} (L : System.{0,v} X)
open Convexity in
private theorem simply (n : ℕ) : SimplyConnectedSpace (D n) := by
  let e : D n ≃ₜ (stdSimplex ℝ (Fin (n+1))) :=
    ((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).toHomeomorph).trans
      (Homeomorph.setCongr (by
        rw [StdSimplex.range_toFun_comp_weights]
        ext a
        simp [stdSimplex]))
  letI : ContractibleSpace (D n) := e.contractibleSpace_iff.mpr
    ((convex_stdSimplex ℝ _).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩)
  infer_instance

abbrev restrict (s : S X n) (f : C(D p, D n)) : S X p :=
  (simplexEquiv (TopCat.of X) p).symm ((eval s).comp f)

theorem move_comp (s : S X n) (f : C(D p, D n)) (x : D n) (y z : D p) :
    (move L s x (f y)).trans (move L (restrict s f) y z) = move L s x (f z) := by
  letI := simply n
  let a := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x (f y))
  let b := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y z)
  have h : Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x (f z)) =
      a.trans (b.map f) := Subsingleton.elim _ _
  ext u
  change L.transport ((b.map f).map (eval s)) (L.transport (a.map (eval s)) u) = _
  rw [← L.comp]
  have H : (a.trans (b.map f)).map (eval s) =
      (a.map (eval s)).trans ((b.map f).map (eval s)) :=
    (FundamentalGroupoid.map (eval s)).map_comp a (b.map f)
  rw [← H, ← h]
  rfl

private theorem two_faces (i : Fin (n+2)) (j : Fin (n+3)) (h : j.val ≤ i.val) :
    (faceInclusion j).comp (faceInclusion i) =
    (faceInclusion i.succ).comp (faceInclusion (j.castLT (by omega) : Fin (n+2))) := by
  have H := congrArg (fun m => SimplexCategory.toTop₀.map m)
    (SimplexCategory.δ_comp_δ'' (i := j) (j := i) h)
  rw [Functor.map_comp, Functor.map_comp] at H
  exact congrArg TopCat.Hom.hom H.symm

private theorem cancel_faces {A : Type*} [AddCommGroup A]
    (F : Fin (n+3) → Fin (n+2) → A)
    (hf : ∀ i j (h : j.val ≤ i.val), F j i = F i.succ (j.castLT (by omega))) :
    (∑ j, (-1 : ℤ)^j.val • ∑ i, (-1 : ℤ)^i.val • F j i) = 0 := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  let T : Finset (Fin (n+2) × Fin (n+3)) := {ij : Fin (n+2) × Fin (n+3) | ij.2.val ≤ ij.1.val}
  rw [← Finset.sum_add_sum_compl T, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let φ : ∀ ij, ij ∈ T → Fin (n+2) × Fin (n+3) := fun ij hij =>
    (ij.2.castLT (lt_of_le_of_lt (Finset.mem_filter.mp hij).2 ij.1.isLt), ij.1.succ)
  apply Finset.sum_bij φ
  · rintro ⟨i,j⟩ h
    simp [T,φ] at h ⊢
    omega
  · rintro ⟨i,j⟩ h ⟨k,l⟩ g e
    simp [φ, Fin.ext_iff] at e ⊢
    tauto
  · rintro ⟨i,j⟩ h
    simp [T] at h
    refine ⟨(⟨j.val-1, by omega⟩, i.castSucc), by simp [T]; omega, ?_⟩
    simp [φ, Fin.ext_iff]
    omega
  · rintro ⟨i,j⟩ h
    have H : j.val ≤ i.val := (Finset.mem_filter.mp h).2
    simp [φ, hf i j H, pow_succ, mul_comm]

theorem d_incl (s : S X (n+1)) (x : L.F (pt s)) :
    d L n (incl L s x) =
    ∑ i : Fin (n+2), (-1 : ℤ)^i.val • incl L (face i s) (edge L s i x) := by
  unfold d incl insertCoeff
  rw [DirectSum.toModule_lof]
  simp [LinearMap.sum_apply]

theorem d_squared (n : ℕ) (y : Cn L (n+2)) : d L n (d L (n+1) y) = 0 := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb,add_zero]
  | of s x =>
    change d L n (d L (n+1) (incl L s x)) = 0
    simp only [d_incl, map_sum, map_zsmul]
    apply cancel_faces (n := n)
    intro i j h
    let F (f : C(D n, D (n+2))) :=
      incl L (restrict s f) (move L s (base _) (f (base n)) x)
    have H (k : Fin (n+3)) (l : Fin (n+2)) :
        incl L (face l (face k s)) (edge L (face k s) l (edge L s k x)) =
        F ((faceInclusion k).comp (faceInclusion l)) := by
      unfold F
      exact congrArg (fun e : L.F (pt s) ≃+ L.F (pt (face l (face k s))) =>
        incl L (face l (face k s)) (e x))
        (move_comp L s (faceInclusion k) (base _) (base _) (faceInclusion l (base n)))
    exact (H j i).trans ((congrArg F (two_faces i j h)).trans (H _ _).symm)

theorem δ_squared (a : Co L n) : δ L (δ L a) = 0 := by
  funext s
  simp only [δ, map_sum, map_zsmul, Pi.zero_apply]
  apply cancel_faces (n := n)
  intro i j h
  let F (f : C(D n, D (n+2))) :=
    (move L s (base _) (f (base n))).symm (a (restrict s f))
  have H (k : Fin (n+3)) (l : Fin (n+2)) :
      (edge L s k).symm ((edge L (face k s) l).symm (a (face l (face k s)))) =
      F ((faceInclusion k).comp (faceInclusion l)) := by
    unfold F
    exact congrArg (fun e : L.F (pt s) ≃+ L.F (pt (face l (face k s))) =>
      e.symm (a (face l (face k s))))
      (move_comp L s (faceInclusion k) (base _) (base _) (faceInclusion l (base n)))
  exact (H j i).trans ((congrArg F (two_faces i j h)).trans (H _ _).symm)
end

def mixed (h : Triangulation K X) (L : System.{0,v} X) (A : Set X) (y : Cn L n) :=
  ∃ z : Cn L n, chains h z ∧ onSet L A (y-z)

def mixedCycle (h : Triangulation K X) (L : System.{0,v} X) (A : Set X) :
    ∀ {k}, Cn L k → Prop
  | 0, _ => True
  | k+1, y => mixed h L A (d L k y)

def chainFilling (h : Triangulation K X) (L : System.{0,v} X) (A : Set X) :=
  ∀ k (y : Cn L k), mixedCycle h L A y → ∃ w, mixed h L A (y - d L k w)

def kernelExact (h : Triangulation K X) (L : System.{0,v} X) (A : Set X) :
    ∀ {k}, Co L k → Prop
  | 0, a => a = 0
  | k+1, a => ∃ b : Co L k, vanishes L A b ∧ (∀ s, simplex h s → b s = 0) ∧ δ L b = a

def coFilling (h : Triangulation K X) (L : System.{0,v} X) (A : Set X) :=
  ∀ k (a : Co L k), cocycle L A a → (∀ s, simplex h s → a s = 0) → kernelExact h L A a

lemma onSet_sub {y z : Cn L n} (hy : onSet L A y) (hz : onSet L A z) :
    onSet L A (y-z) := by
  intro s hs
  rw [DFinsupp.sub_apply,hy s hs,hz s hs,sub_zero]

lemma onSet_boundary {y : Cn L (n+1)} (hy : onSet L A y) : onSet L A (d L n y) := by
  intro s hs
  rw [← DirectSum.sum_support_of y,map_sum,DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun t ht => ?_
  have H : inside A t := by
    by_contra hn
    exact (DFinsupp.mem_support_iff.mp ht) (hy t hn)
  change d L n (incl L t (y t)) s = 0
  rw [d_incl,DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have ne : s ≠ face i t := by
    rintro rfl
    exact hs fun u => H (faceInclusion i u)
  unfold incl insertCoeff
  rw [DFinsupp.smul_apply,DirectSum.lof_eq_of,DirectSum.of_eq_of_ne _ _ _ ne,smul_zero]

lemma represent_cycle (F : chainFilling h L A) (y : Cn L n) (hy : cycle L A y) :
    ∃ z : Cn L n, chains h z ∧ cycle L A z ∧ bounds L A (y-z) := by
  have hm : mixedCycle h L A y := by
    cases n with
    | zero => trivial
    | succ n =>
      exact ⟨0,fun _ _ => rfl,by rw [sub_zero]; exact hy⟩
  obtain ⟨w,z,hz,he⟩ := F n y hm
  refine ⟨z,hz,?_,w,by rwa [sub_right_comm]⟩
  cases n with
  | zero => trivial
  | succ n =>
    have H := onSet_boundary he
    rw [map_sub,map_sub,d_squared,sub_zero] at H
    change onSet L A (d L n y) at hy
    change onSet L A (d L n z)
    simpa only [sub_sub_cancel] using onSet_sub hy H

lemma reflect_bounds (F : chainFilling h L A) (y : Cn L n) (hy : chains h y)
    (hb : bounds L A y) : flagBounds h L A y := by
  obtain ⟨w,hw⟩ := hb
  have hm : mixedCycle h L A w := by
    refine ⟨y,hy,?_⟩
    intro s hs
    rw [DFinsupp.sub_apply]
    have H := hw s hs
    rw [DFinsupp.sub_apply] at H
    exact sub_eq_zero.mpr (sub_eq_zero.mp H).symm
  obtain ⟨u,z,hz,he⟩ := F _ w hm
  have H := onSet_boundary he
  rw [map_sub,map_sub,d_squared,sub_zero] at H
  refine ⟨z,hz,?_⟩
  intro s hs
  have h1 := hw s hs
  have h2 := H s hs
  rw [DFinsupp.sub_apply] at h1 h2 ⊢
  exact sub_eq_zero.mpr ((sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2))

lemma delta_sub (a b : Co L n) : δ L (a-b) = δ L a - δ L b := by
  funext s
  simp only [δ,Pi.sub_apply,map_sub,smul_sub,Finset.sum_sub_distrib]

lemma delta_vanishes {a : Co L n} (ha : vanishes L A a) : vanishes L A (δ L a) := by
  intro s hs
  unfold δ
  exact Finset.sum_eq_zero fun i _ => by
    rw [ha _ (fun t => hs (faceInclusion i t)),map_zero,smul_zero]

lemma extend_relative (h : Triangulation K X) (a : Co L n)
    (ha : ∀ s, simplex h s → inside A s → a s = 0) :
    ∃ b : Co L n, vanishes L A b ∧ (∀ s, simplex h s → b s = a s) ∧
      ∀ s, simplex h s → δ L b s = δ L a s := by
  let b : Co L n := fun s => if simplex h s then a s else 0
  have hb : ∀ s, simplex h s → b s = a s := fun s hs => ite_eq_left hs
  refine ⟨b,?_,hb,?_⟩
  · intro s hs
    by_cases ht : simplex h s
    · exact (hb s ht).trans (ha s ht hs)
    · exact ite_eq_right ht
  · intro s hs
    exact Finset.sum_congr rfl fun i _ => by rw [hb _ (simplex_face hs i)]

lemma lift_cocycle (F : coFilling h L A) (a : Co L n) (ha : flagCocycle h L A a) :
    ∃ b : Co L n, cocycle L A b ∧ ∀ s, simplex h s → b s = a s := by
  obtain ⟨b,hb,e,de⟩ := extend_relative h a ha.1
  obtain ⟨c,hc,hz,dc⟩ := F _ (δ L b) ⟨delta_vanishes hb,δ_squared L b⟩
    (fun s hs => (de s hs).trans (ha.2 s hs))
  refine ⟨b-c,⟨?_,by rw [delta_sub,dc,sub_self]⟩,?_⟩
  · intro s hs
    rw [Pi.sub_apply,hb s hs,hc s hs,sub_zero]
  · intro s hs
    rw [Pi.sub_apply,e s hs,hz s hs,sub_zero]

lemma reflect_exact (F : coFilling h L A) (a : Co L n) (ha : cocycle L A a)
    (he : flagExact h L A a) : exactCo L A a := by
  cases n with
  | zero => exact F _ a ha he
  | succ n =>
    obtain ⟨b,hb,db⟩ := he
    obtain ⟨c,hc,_,dc⟩ := extend_relative h b hb
    have H : cocycle L A (δ L c - a) := by
      refine ⟨?_,by rw [delta_sub,δ_squared,ha.2,sub_zero]⟩
      intro s hs
      rw [Pi.sub_apply,delta_vanishes hc s hs,ha.1 s hs,sub_zero]
    obtain ⟨u,hu,_,du⟩ := F _ _ H fun s hs =>
      sub_eq_zero.mpr ((dc s hs).trans (db s hs))
    refine ⟨c-u,?_,by rw [delta_sub,du,sub_sub_cancel]⟩
    intro s hs
    rw [Pi.sub_apply,hc s hs,hu s hs,sub_zero]

theorem comparison_of_fillings
    (fill : ∀ (M : PLManifold) [CompactSpace M] {V : Type} (K : Structures.Complex V),
      K.faces.Finite → ∀ h : Triangulation K M, PLTriangulation (patches M.data.atlas) K h →
      ∀ (L : System.{0,v} M) (A : Set M), faceClosed h A →
      chainFilling h L A ∧ coFilling h L A) : comparisonStatement.{v} := by
  intro M _ V K hf h hp L A hA n
  have hc : faceClosed h A := by
    rcases hA with rfl | rfl
    · exact fun _ hx => hx.elim
    · exact boundary_subcomplex M h
  obtain ⟨F,G⟩ := fill M K hf h hp L A hc
  refine ⟨represent_cycle F,fun y hy _ => reflect_bounds F y hy,
    reflect_exact G,lift_cocycle G,?_,?_⟩
  · intro hn y hy
    obtain ⟨z,hz,_,e⟩ := represent_cycle F y hy
    rwa [high_chains_eq_zero M hn hz,sub_zero] at e
  · intro hn a ha
    exact reflect_exact G a ha (high_flagExact M h L A hn a)

lemma zero_unique (t : D 0) : t = base 0 := by
  apply Convexity.StdSimplex.weights_inj.mp
  ext i
  rw [show i = 0 by omega]
  simp [base]

lemma edge_to_simplex (h : Triangulation K X) (s : S X 0) :
    ∃ e : S X 1, face 0 e = s ∧ simplex h (face 1 e) := by
  let x := h.symm (pt s)
  obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp x.property
  have hn : a.Nonempty := by
    by_contra H
    have := hx.2.2
    rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.sum_empty] at this
    exact zero_ne_one this
  have hy := bary_mem hn
  let F (t : D 1) (v : V) := t.weights 0 * bary a v + t.weights 1 * x.val v
  have H (t : D 1) : F t ∈ realization K := by
    refine mem_iUnion₂.mpr ⟨a,ha,fun i => add_nonneg
      (mul_nonneg (t.nonneg _) (hy.1 i)) (mul_nonneg (t.nonneg _) (hx.1 i)),?_,?_⟩
    · intro i hi
      simp [F,hx.2.1 i hi,hy.2.1 i hi]
    · simp only [F,Finset.sum_add_distrib,← Finset.mul_sum,hx.2.2,hy.2.2,mul_one]
      exact (Fin.sum_univ_two (fun i => t.weights i)).symm.trans t.total_of_fintype
  have cf : Continuous F := continuous_pi fun i =>
    ((Convexity.StdSimplex.continuous_weights_apply ℝ 0).mul continuous_const).add
      ((Convexity.StdSimplex.continuous_weights_apply ℝ 1).mul continuous_const)
  let e : S X 1 := (simplexEquiv (TopCat.of X) 1).symm
    ⟨fun t => h ⟨F t,H t⟩,h.continuous.comp (cf.subtype_mk _)⟩
  have he (t : D 1) : (h.symm (eval e t)).val = F t := by simp [eval,e]
  have hw (i : Fin 2) (t : D 0) : (faceInclusion i t).weights i = 0 := by
    erw [P202.SingularChains.faceInclusion_weights i t]
    exact Finsupp.mapDomain_of_notMem_range _ i (by
      rintro ⟨j,hj⟩
      exact i.succAbove_ne j hj)
  have ht (i : Fin 2) (t : D 0) :
      (faceInclusion i t).weights 0 + (faceInclusion i t).weights 1 = 1 := by
    exact (Fin.sum_univ_two (fun j => (faceInclusion i t).weights j)).symm.trans (faceInclusion i t).total_of_fintype
  refine ⟨e,?_,?_⟩
  · apply (simplexEquiv (TopCat.of X) 0).injective
    ext t
    apply h.symm.injective
    apply Subtype.ext
    change (h.symm (eval e (faceInclusion 0 t))).val = (h.symm (eval s t)).val
    rw [he,zero_unique t]
    have W := ht 0 (base 0)
    rw [hw,zero_add] at W
    funext v
    simp [F,hw,W,x,pt]
  · refine ⟨fun _ => a,fun i j hij => by omega,
      fun _ => ⟨ha,hn⟩,?_⟩
    intro t v
    change (h.symm (eval e (faceInclusion 1 t))).val v = _
    rw [he]
    have W := ht 1 t
    rw [hw 1,add_zero] at W
    simp [F,hw,W,bary]

theorem zero_coFilling (h : Triangulation K X) (a : Co L 0)
    (ha : cocycle L A a) (hz : ∀ s, simplex h s → a s = 0) : kernelExact h L A a := by
  change a = 0
  funext s
  obtain ⟨e,rfl,he⟩ := edge_to_simplex h s
  have H := congrFun ha.2 e
  unfold δ at H
  rw [Fin.sum_univ_two] at H
  simpa [hz _ he] using H

lemma incl_chains {s : S X n} (hs : simplex h s) (x : L.F (pt s)) :
    chains h (incl L s x) := by
  intro t ht
  exact DirectSum.of_eq_of_ne _ _ _ (fun e => ht (e.symm ▸ hs))

theorem zero_chainFilling (h : Triangulation K X) (y : Cn L 0) :
    ∃ w, chains h (y - d L 0 w) := by
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0,by rw [map_zero,sub_zero]; exact fun _ _ => rfl⟩
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    refine ⟨u+v,?_⟩
    rw [map_add,add_sub_add_comm]
    intro s hs
    rw [DFinsupp.add_apply,hu s hs,hv s hs,add_zero]
  | of s x =>
    obtain ⟨e,rfl,he⟩ := edge_to_simplex h s
    refine ⟨incl L e ((edge L e 0).symm x),?_⟩
    change chains h (incl L (face 0 e) x - _)
    rw [d_incl,Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
      neg_one_smul, AddEquiv.apply_symm_apply, ← sub_eq_add_neg, sub_sub_cancel]
    exact incl_chains he _

/-- A contraction modulo the ordered simplices. The support requirements allow
the same operators to work for every subcomplex of the triangulation. -/
structure ChainHomotopy (h : Triangulation K X) (L : System.{0,v} X) where
  H : ∀ k, Cn L k →ₗ[ℤ] Cn L (k+1)
  support : ∀ {A}, faceClosed h A → ∀ k y, onSet L A y → onSet L A (H k y)
  flags : ∀ k y, chains h y → chains h (H k y)
  identity : ∀ k y, chains h (y - d L (k+1) (H (k+1) y) - H k (d L k y))

lemma chains_add {y z : Cn L n} (hy : chains h y) (hz : chains h z) :
    chains h (y+z) := by
  intro s hs
  rw [DFinsupp.add_apply,hy s hs,hz s hs,add_zero]

theorem ChainHomotopy.filling (C : ChainHomotopy h L) (hA : faceClosed h A) :
    chainFilling h L A := by
  intro k y hy
  cases k with
  | zero =>
    obtain ⟨w,hw⟩ := zero_chainFilling h y
    exact ⟨w,_,hw,by rw [sub_self]; exact fun _ _ => rfl⟩
  | succ k =>
    obtain ⟨z,hz,he⟩ := hy
    refine ⟨C.H (k+1) y,_,chains_add (C.identity k y) (C.flags k z hz),?_⟩
    have H := C.support hA k _ he
    rw [map_sub] at H
    rwa [← sub_sub,sub_sub_cancel]

/-- On cochains it suffices to contract the kernel of restriction. -/
structure CochainHomotopy (h : Triangulation K X) (L : System.{0,v} X) where
  H : ∀ k, Co L (k+1) →ₗ[ℤ] Co L k
  relative : ∀ {A}, faceClosed h A → ∀ k a, vanishes L A a → vanishes L A (H k a)
  flags : ∀ k a, (∀ s, simplex h s → a s = 0) →
    ∀ s, simplex h s → H k a s = 0
  identity : ∀ k a, (∀ s, simplex h s → a s = 0) →
    δ L (H k a) + H (k+1) (δ L a) = a

theorem CochainHomotopy.filling (C : CochainHomotopy h L) (hA : faceClosed h A) :
    coFilling h L A := by
  intro k a ha hz
  cases k with
  | zero => exact zero_coFilling h a ha hz
  | succ k =>
    refine ⟨C.H k a,C.relative hA k a ha.1,C.flags k a hz,?_⟩
    have H := C.identity k a hz
    rwa [ha.2,map_zero,add_zero] at H

theorem comparison_of_homotopies
    (construct : ∀ (M : PLManifold) [CompactSpace M] {V : Type} (K : Structures.Complex V),
      K.faces.Finite → ∀ h : Triangulation K M, PLTriangulation (patches M.data.atlas) K h →
      ∀ L : System.{0,v} M, Nonempty (ChainHomotopy h L) ∧ Nonempty (CochainHomotopy h L)) :
    comparisonStatement.{v} := by
  apply comparison_of_fillings
  intro M _ V K hf h hp L A hA
  obtain ⟨⟨C⟩,⟨D⟩⟩ := construct M K hf h hp L
  exact ⟨C.filling hA,D.filling hA⟩

-- Integral carriers from the split draft, specialized below to all ordered simplices.
section Carriers
open CategoryTheory
variable {p : ℕ}
abbrev integralD (X : Type) [TopologicalSpace X] (n : ℕ) :
    ZChain X (n+1) →ₗ[ℤ] ZChain X n := boundary ℤ ℤ (TopCat.of X) n

def blend (f : Fin (n+1) → Finset V) (u : D n) (v : V) :=
  ∑ i, u.weights i * bary (f i) v

lemma bary_nonneg (s : Finset V) (v : V) : 0 ≤ bary s v := by
  unfold bary; split <;> positivity

lemma sup_iff (z : ZChain X n) : supported A z ↔ ∀ s, ¬inside A s → z s = 0 := by
  constructor
  · intro h s hn
    exact not_ne_iff.mp (fun e => hn (h _ (Finsupp.mem_support_iff.mpr e)))
  · intro h s hs
    exact Classical.byContradiction fun hn => Finsupp.mem_support_iff.mp hs (h s hn)

lemma sup_zero : supported A (0 : ZChain X n) := by simp [supported]

lemma sup_sub {z y : ZChain X n} (a : supported A z) (b : supported A y) :
    supported A (z-y) := by
  rw [sup_iff] at *
  intro s h; simp [a s h,b s h]

lemma sup_single {s : S X n} (h : inside A s) (m : ℤ) :
    supported A (Finsupp.single s m) := by
  intro t ht
  have e := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
  exact e.symm ▸ h

open P202Specs.SmallChainHomology
def stars (h : Triangulation K X) : OpenCover (TopCat.of X) V where
  sets i := {x | (h.symm x).val i ≠ 0}
  isOpen i := isOpen_ne_fun ((continuous_apply i).comp
    (continuous_subtype_val.comp h.symm.continuous)) continuous_const
  covers x := by
    obtain ⟨s,_,hs⟩ := mem_iUnion₂.mp (h.symm x).property
    by_contra! he
    have : (∑ i ∈ s, (h.symm x).val i) = 0 :=
      Finset.sum_eq_zero fun i _ => not_ne_iff.mp (he i)
    exact zero_ne_one (this.symm.trans hs.2.2)

def common (h : Triangulation K X) (s : S X n) : Finset V :=
  Set.Finite.toFinset (s := {v | ∀ t, (h.symm (eval s t)).val v ≠ 0}) (by
    obtain ⟨a,_,ha⟩ := mem_iUnion₂.mp (h.symm (pt s)).property
    exact a.finite_toSet.subset fun v hv => by
      by_contra hn
      exact hv (base n) (ha.2.1 v hn))

@[simp] theorem mem_common (h : Triangulation K X) (s : S X n) (v : V) :
    v ∈ common h s ↔ ∀ t, (h.symm (eval s t)).val v ≠ 0 :=
  Set.Finite.mem_toFinset _

section Flags
open P202Specs.SingularSubdivision P202.SingularSubdivision

lemma basis_expansion {I : Type} (x : I →₀ ℤ) :
    x = ∑ i ∈ x.support, x i • Finsupp.single i (1 : ℤ) := by
  simp only [Finsupp.smul_single, smul_eq_mul,mul_one]
  exact (Finsupp.sum_single x).symm

lemma agree_support {I N : Type} [AddCommGroup N] [Module ℤ N]
    (f g : (I →₀ ℤ) →ₗ[ℤ] N) (x : I →₀ ℤ)
    (H : ∀ i ∈ x.support, f (Finsupp.single i 1) = g (Finsupp.single i 1)) :
    f x = g x := by
  conv_lhs => rw [basis_expansion x]
  conv_rhs => rw [basis_expansion x]
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [f.map_smul,g.map_smul,H i hi]

lemma map_support {I J : Type} (f : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) (x : I →₀ ℤ)
    {j : J} (hj : j ∈ (f x).support) :
    ∃ i ∈ x.support, j ∈ (f (Finsupp.single i 1)).support := by
  rw [basis_expansion x,map_sum] at hj
  obtain ⟨i,hi,hji⟩ := Finsupp.mem_support_finsetSum j hj
  rw [map_smul] at hji
  exact ⟨i,hi,Finsupp.support_smul hji⟩

abbrev Flags (V : Type) := AffineChains ℤ (Finset V)
abbrev fd (V : Type) := affineBoundary ℤ (Finset V)

def prepend (a : Finset V) (n : ℕ) : Flags V n →ₗ[ℤ] Flags V (n+1) :=
  Finsupp.linearCombination ℤ fun f =>
    if a ∈ range f then 0 else Finsupp.single (Fin.cons a f) 1

theorem prepend_one (a : Finset V) (f : Fin n → Finset V) :
    prepend a n (Finsupp.single f 1) =
      if a ∈ range f then 0 else Finsupp.single (Fin.cons a f) 1 := by
  rw [prepend,Finsupp.linearCombination_single,one_smul]

theorem fd_prepend_one (a : Finset V) (f : Fin (n+1) → Finset V)
    (hf : StrictMono f) (ha : a ⊆ f 0) :
    fd V (n+1) (prepend a (n+1) (Finsupp.single f 1)) =
      Finsupp.single f 1 - prepend a n (fd V n (Finsupp.single f 1)) := by
  unfold fd
  rw [prepend_one]
  by_cases he : a = f 0
  · subst a
    rw [if_pos (mem_range_self _),map_zero,affineBoundary_single,Fin.sum_univ_succ,
        map_add,map_sum,Fin.val_zero,pow_zero,one_smul,Fin.succAbove_zero,prepend_one,
        if_neg (show f 0 ∉ range (f ∘ Fin.succ) from by
          rintro ⟨i,h⟩
          exact Fin.succ_ne_zero i (hf.injective h))]
    have H : Fin.cons (f 0) (f ∘ Fin.succ) = f := Fin.cons_self_tail f
    rw [H,Finset.sum_eq_zero,add_zero,sub_self]
    intro i _
    rw [map_smul,prepend_one,if_pos,smul_zero]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => exact ⟨0,by simp [Fin.succ_succAbove_zero]⟩
  · have hn : a ∉ range f := by
      rintro ⟨i,hi⟩
      exact he (le_antisymm ha (hi ▸ hf.monotone (Fin.zero_le i)))
    rw [if_neg hn,← cone_single,boundary_cone,affineBoundary_single,map_sum,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,cone_single,prepend_one,if_neg]
    exact fun ⟨j,hj⟩ => hn ⟨_,hj⟩

theorem fd_prepend (a : Finset V) (x : Flags V (n+1))
    (hx : ∀ f ∈ x.support, StrictMono f ∧ a ⊆ f 0) :
    fd V (n+1) (prepend a (n+1) x) = x - prepend a n (fd V n x) :=
  agree_support ((fd V (n+1)).comp (prepend a (n+1)))
    (LinearMap.id - (prepend a n).comp (fd V n)) x
    fun f hf => fd_prepend_one a f (hx f hf).1 (hx f hf).2

def good (h : Triangulation K X) (s : S X n) (f : Fin p → Finset V) :=
  StrictMono f ∧ (∀ i, common h s ⊆ f i) ∧
    ∃ t, ∀ i, ∀ v ∈ f i, (h.symm (eval s t)).val v ≠ 0

lemma common_face (h : Triangulation K X) (s : S X (n+1)) (i : Fin (n+2)) :
    common h s ⊆ common h (face i s) := fun v hv =>
  (mem_common _ _ _).mpr fun t => (mem_common _ _ _).mp hv (faceInclusion i t)

lemma good_face (h : Triangulation K X) (s : S X (n+1)) (i : Fin (n+2))
    {f : Fin p → Finset V} (hf : good h (face i s) f) : good h s f := by
  obtain ⟨hf,hl,t,ht⟩ := hf
  exact ⟨hf,fun j => (common_face h s i).trans (hl j),faceInclusion i t,ht⟩

lemma good_prepend (h : Triangulation K X) (s : S X n) {f : Fin p → Finset V}
    (hf : good h s f) (hne : common h s ∉ range f) : good h s (Fin.cons (common h s) f) := by
  obtain ⟨hf,hl,t,ht⟩ := hf
  refine ⟨Fin.strictMono_cons.mpr ⟨fun i => lt_of_le_of_ne (hl i)
    (fun e => hne ⟨i,e.symm⟩),hf⟩,?_,t,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using hl i
  · intro i
    cases i using Fin.cases with
    | zero => simpa using (fun v (hv : v ∈ common h s) => (mem_common h s v).mp hv t)
    | succ i => simpa using ht i

def straighten (h : Triangulation K X) : (n : ℕ) → ZChain X n →ₗ[ℤ] Flags V (n+1)
  | 0 => Finsupp.linearCombination ℤ fun s => Finsupp.single (fun _ => common h s) 1
  | n+1 => Finsupp.linearCombination ℤ fun s =>
      prepend (common h s) (n+1) (straighten h n (integralD X n (Finsupp.single s 1)))

lemma integralD_support (s : S X (n+1)) {t : S X n}
    (ht : t ∈ (integralD X n (Finsupp.single s 1)).support) :
    ∃ i : Fin (n+2), face i s = t := by
  have E : integralD X n (Finsupp.single s 1) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • Finsupp.single (face i s) (1 : ℤ) :=
    P202.SingularChains.boundary_single ℤ ℤ _ _ _ _
  rw [E] at ht
  obtain ⟨i,_,hi⟩ := Finsupp.mem_support_finsetSum t ht
  exact ⟨i,(Finset.mem_singleton.mp (Finsupp.support_single_subset
    (Finsupp.support_smul hi))).symm⟩

lemma straighten_good (h : Triangulation K X) (s : S X n) :
    ∀ f ∈ (straighten h n (Finsupp.single s 1)).support, good h s f := by
  induction n with
  | zero =>
    intro f hf
    rw [straighten,Finsupp.linearCombination_single,one_smul] at hf
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hf)
    exact ⟨fun i j hij => by omega,fun _ => le_rfl,base 0,
      fun _ v hv => (mem_common h s v).mp hv _⟩
  | succ n ih =>
    intro f hf
    rw [straighten,Finsupp.linearCombination_single,one_smul] at hf
    obtain ⟨g,hg,hf⟩ := map_support _ _ hf
    obtain ⟨t,ht,hg⟩ := map_support _ _ hg
    obtain ⟨i,rfl⟩ := integralD_support s ht
    rw [prepend_one] at hf
    split at hf
    · simp at hf
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hf)
      exact good_prepend h s (good_face h s i (ih _ _ hg)) ‹_›

theorem integralD_squared (z : ZChain X (n+2)) : integralD X n (integralD X (n+1) z) = 0 :=
  DFunLike.congr_fun (P202.SingularChains.boundary_squared ℤ ℤ (TopCat.of X) n) z

lemma integralD_one (s : S X (n+1)) : integralD X n (Finsupp.single s 1) =
    ∑ i : Fin (n+2), (-1 : ℤ)^i.val • Finsupp.single (face i s) (1 : ℤ) :=
  P202.SingularChains.boundary_single ℤ ℤ _ _ _ _

lemma straighten_aug (h : Triangulation K X) (s : S X 0) :
    fd V 0 (straighten h 0 (Finsupp.single s 1)) =
      Finsupp.single (fun _ => ∅) 1 := by
  rw [straighten,Finsupp.linearCombination_single,one_smul,fd,affineBoundary_single,
    Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul]
  exact congrArg (fun f => Finsupp.single f (1 : ℤ)) (Subsingleton.elim _ _)

theorem straighten_boundary (h : Triangulation K X) (z : ZChain X (n+1)) :
    fd V (n+1) (straighten h (n+1) z) = straighten h n (integralD X n z) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply agree_support ((fd V (n+1)).comp (straighten h (n+1)))
      ((straighten h n).comp (integralD X n)) z
    intro s _
    simp only [LinearMap.comp_apply]
    have E : fd V n (straighten h n (integralD X n (Finsupp.single s 1))) = 0 := by
      cases n with
      | zero =>
        rw [integralD_one,Fin.sum_univ_two]
        simp only [map_add,map_neg,straighten_aug,Fin.val_zero,Fin.val_one,pow_zero,
          pow_one,one_smul,neg_one_smul,add_neg_cancel]
      | succ n => rw [ih n (Nat.lt_succ_self n),integralD_squared,map_zero]
    rw [straighten,Finsupp.linearCombination_single,one_smul,fd_prepend, E,map_zero,sub_zero]
    intro f hf
    obtain ⟨t,ht,hf⟩ := map_support _ _ hf
    obtain ⟨i,rfl⟩ := integralD_support s ht
    have H := good_face h s i (straighten_good h _ f hf)
    exact ⟨H.1,H.2.1 0⟩

lemma good_faces {h : Triangulation K X} {s : S X n} {f : Fin p → Finset V}
    (hf : good h s f) (hs : (common h s).Nonempty) (i : Fin p) :
    f i ∈ K.faces ∧ (f i).Nonempty := by
  obtain ⟨_,hl,t,ht⟩ := hf
  obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (h.symm (eval s t)).property
  exact ⟨K.down ha (fun v hv => by
    by_contra hn
    exact ht i v hv (hx.2.1 v hn)),hs.mono (hl i)⟩

def realizable (K : Structures.Complex V) (f : Fin (n+1) → Finset V) :=
  ∀ t, blend f t ∈ realization K

lemma good_realizable {h : Triangulation K X} {s : S X n} {f : Fin (p+1) → Finset V}
    (hf : good h s f) (hs : (common h s).Nonempty) : realizable K f := by
  intro t
  let a := f (Fin.last p)
  have sub (i) : f i ⊆ a := hf.1.monotone (Fin.le_last i)
  refine mem_iUnion₂.mpr ⟨a,(good_faces hf hs _).1,fun v => ?_,fun v hv => ?_,?_⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (t.nonneg i) (bary_nonneg _ _)
  · apply Finset.sum_eq_zero
    intro i _
    simp [bary,show v ∉ f i from fun e => hv (sub i e)]
  · unfold blend
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl ?_) t.total_of_fintype
    intro i _
    rw [← Finset.mul_sum,← Finset.sum_subset (sub i) (fun v _ hv => by simp [bary,hv]),
      (bary_mem (good_faces hf hs i).2).2.2,mul_one]

def flagSimplex (h : Triangulation K X) (f : Fin (n+1) → Finset V)
    (hf : realizable K f) : S X n :=
  (simplexEquiv (TopCat.of X) n).symm ⟨fun t => h ⟨blend f t,hf t⟩,
    h.continuous.comp (Continuous.subtype_mk (continuous_pi fun v =>
      continuous_finsetSum _ fun i _ =>
        (Convexity.StdSimplex.continuous_weights_apply ℝ i).mul continuous_const) _)⟩

lemma flagSimplex_eval (h : Triangulation K X) (f : Fin (n+1) → Finset V)
    (hf : realizable K f) (t : D n) :
    (h.symm (eval (flagSimplex h f hf) t)).val = blend f t := by
  simp [eval,flagSimplex]

lemma blend_face (f : Fin (n+2) → Finset V) (i : Fin (n+2)) (t : D n) :
    blend f (faceInclusion i t) = blend (f ∘ i.succAbove) t := by
  funext v
  unfold blend
  erw [P202.SingularChains.faceInclusion_weights i t]
  have H : (t.weights.mapDomain i.succAbove).sum (fun j r => r * bary (f j) v) =
      t.weights.sum (fun j r => r * bary (f (i.succAbove j)) v) :=
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)] at H
  exact H

lemma realizable_face {f : Fin (n+2) → Finset V} (hf : realizable K f) (i : Fin (n+2)) :
    realizable K (f ∘ i.succAbove) := fun t => by rw [← blend_face]; exact hf _

lemma flagSimplex_face (h : Triangulation K X) {f : Fin (n+2) → Finset V}
    (hf : realizable K f) (i : Fin (n+2)) :
    face i (flagSimplex h f hf) =
      flagSimplex h (f ∘ i.succAbove) (realizable_face hf i) := by
  apply (simplexEquiv (TopCat.of X) n).injective
  apply ContinuousMap.ext
  intro t
  apply h.symm.injective
  apply Subtype.ext
  change (h.symm (eval (flagSimplex h f hf) (faceInclusion i t))).val =
    (h.symm (eval (flagSimplex h _ _) t)).val
  rw [flagSimplex_eval,flagSimplex_eval,blend_face]

def realizeFlags (h : Triangulation K X) (n : ℕ) : Flags V (n+1) →ₗ[ℤ] ZChain X n :=
  Finsupp.linearCombination ℤ fun f =>
    if hf : realizable K f then Finsupp.single (flagSimplex h f hf) 1 else 0

lemma realizeFlags_one (h : Triangulation K X) {f : Fin (n+1) → Finset V}
    (hf : realizable K f) : realizeFlags h n (Finsupp.single f 1) =
      Finsupp.single (flagSimplex h f hf) 1 := by
  rw [realizeFlags,Finsupp.linearCombination_single,one_smul,dif_pos hf]

lemma realizeFlags_boundary (h : Triangulation K X) (x : Flags V (n+2))
    (hx : ∀ f ∈ x.support, realizable K f) :
    integralD X n (realizeFlags h (n+1) x) = realizeFlags h n (fd V (n+1) x) := by
  apply agree_support ((integralD X n).comp (realizeFlags h (n+1)))
    ((realizeFlags h n).comp (fd V (n+1))) x
  intro f hf
  rw [LinearMap.comp_apply,LinearMap.comp_apply,realizeFlags_one h (hx f hf),
    integralD_one,fd,affineBoundary_single,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,realizeFlags_one h (realizable_face (hx f hf) i),flagSimplex_face]

def small (h : Triangulation K X) (z : ZChain X n) :=
  ∀ s ∈ z.support, (common h s).Nonempty

def projectFlags (h : Triangulation K X) (n : ℕ) : ZChain X n →ₗ[ℤ] ZChain X n :=
  (realizeFlags h n).comp (straighten h n)

theorem project_boundary (h : Triangulation K X) {z : ZChain X (n+1)} (hz : small h z) :
    integralD X n (projectFlags h (n+1) z) = projectFlags h n (integralD X n z) := by
  rw [projectFlags,projectFlags,LinearMap.comp_apply,LinearMap.comp_apply,realizeFlags_boundary,
    straighten_boundary]
  intro f hf
  obtain ⟨s,hs,hf⟩ := map_support _ _ hf
  exact good_realizable (straighten_good h s f hf) (hz s hs)

theorem project_support (h : Triangulation K X) {s : S X n} (hs : (common h s).Nonempty)
    {r : S X n} (hr : r ∈ (projectFlags h n (Finsupp.single s 1)).support) :
    ∃ f : Fin (n+1) → Finset V, good h s f ∧ ∀ t, (h.symm (eval r t)).val = blend f t := by
  obtain ⟨f,hf,hr⟩ := map_support (realizeFlags h n) _ hr
  have H := straighten_good h s f hf
  rw [realizeFlags_one h (good_realizable H hs)] at hr
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hr)
  exact ⟨f,H,flagSimplex_eval _ _ _⟩

def hull (h : Triangulation K X) (s : S X n) : Set X :=
  {y | ∃ t, ∀ v, (h.symm (eval s t)).val v = 0 → (h.symm y).val v = 0}

lemma hull_face (h : Triangulation K X) (s : S X (n+1)) (i : Fin (n+2)) :
    hull h (face i s) ⊆ hull h s := fun _ ⟨t,ht⟩ => ⟨faceInclusion i t,ht⟩

lemma hull_subset (h : Triangulation K X) {A : Set X} (ha : faceClosed h A)
    {s : S X n} (hs : inside A s) : hull h s ⊆ A :=
  fun y ⟨t,ht⟩ => ha _ (hs t) y ht

lemma project_hull (h : Triangulation K X) {s : S X n} (hs : (common h s).Nonempty) :
    supported (hull h s) (projectFlags h n (Finsupp.single s 1)) := by
  intro r hr u
  obtain ⟨f,⟨_,_,t,ht⟩,H⟩ := project_support h hs hr
  refine ⟨t,fun v hv => ?_⟩
  rw [H]
  apply Finset.sum_eq_zero
  intro i _
  simp [bary,show v ∉ f i from fun a => ht i v a hv]

lemma small_boundary (h : Triangulation K X) {z : ZChain X (n+1)} (hz : small h z) :
    small h (integralD X n z) := by
  intro t ht
  obtain ⟨s,hs,ht⟩ := map_support _ _ ht
  obtain ⟨i,rfl⟩ := integralD_support s ht
  exact (hz s hs).mono (common_face h s i)

end Flags

section Filling
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open P202Specs.RelativeSingularChains HomologicalComplex

def redCycle : ∀ {n}, ZChain X n → Prop
  | 0, z => augmentation ℤ ℤ (TopCat.of X) z = 0
  | n+1, z => integralD X n z = 0

theorem fill_contractible [Nonempty X] [ContractibleSpace X] {z : ZChain X n}
    (hz : redCycle z) : ∃ y : ZChain X (n+1), integralD X n y = z := by
  let T := TopCat.of X
  let U := augmentedShifted ℤ ℤ T
  have H : U.ExactAt (n+1) := by
    rw [exactAt_iff_isZero_homology]
    apply (U.extendHomologyIso (degreeEmbedding (-1)) (j := n+1) (by rfl)).isZero_iff.mp
    exact P202.PrismHomotopy.contractible ℤ ℤ T _
  rw [exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp),ShortComplex.moduleCat_exact_iff] at H
  apply H z
  cases n <;> exact hz

abbrev subPair (A : Set X) : Pair := ⟨TopCat.of X,A⟩

def includeChain (A : Set X) (n : ℕ) : ZChain A n →ₗ[ℤ] ZChain X n :=
  ((chainMap ℤ ℤ (subPair A).inclusion).f n).hom

lemma include_supported (A : Set X) (z : ZChain A n) : supported A (includeChain A n z) := by
  intro t ht
  change t ∈ (Finsupp.mapDomain _ z).support at ht
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  exact fun u => (eval (X := A) s u).property

lemma include_lift {A : Set X} {z : ZChain X n} (hz : supported A z) :
    ∃ w : ZChain A n, includeChain A n w = z := by
  have H : z ∈ LinearMap.range (includeChain A n) := by
    rw [basis_expansion z]
    apply Submodule.sum_mem
    intro s hs
    apply Submodule.smul_mem
    obtain ⟨t,rfl⟩ := (P202.RelativeSingularChains.simplex_image (subPair A) n s).mpr (hz s hs)
    refine ⟨Finsupp.single t 1,?_⟩
    exact Finsupp.mapDomain_single
  exact H

lemma include_boundary (A : Set X) (z : ZChain A (n+1)) :
    includeChain A n (integralD A n z) = integralD X n (includeChain A (n+1) z) :=
  congrArg (fun f => f.hom z) ((chainMap ℤ ℤ (subPair A).inclusion).comm (n+1) n).symm

theorem fill_supported {A : Set X} [Nonempty A] [ContractibleSpace A] {z : ZChain X n}
    (hs : supported A z) (hz : redCycle z) :
    ∃ y : ZChain X (n+1), supported A y ∧ integralD X n y = z := by
  obtain ⟨w,rfl⟩ := include_lift hs
  have hw : redCycle w := by
    cases n with
    | zero =>
      have E := congrArg (fun f => f.hom w)
        (augmentation_naturality ℤ ℤ (subPair A).inclusion)
      exact E.symm.trans hz
    | succ n =>
      change integralD A n w = 0
      have inj : Function.Injective (includeChain A n) :=
        P202.RelativeSingularChains.inclusion_injective ℤ ℤ (subPair A) n
      apply inj
      rw [include_boundary,map_zero]
      exact hz
  obtain ⟨y,hy⟩ := fill_contractible hw
  exact ⟨_,include_supported A y,by rw [← include_boundary,hy]⟩
end Filling

lemma hull_contractible (h : Triangulation K X) {s : S X n}
    (hs : (common h s).Nonempty) : ContractibleSpace ↥(hull h s) := by
  let b := bary (common h s)
  have bz (t : D n) (v : V) (hv : (h.symm (eval s t)).val v = 0) : b v = 0 := by
    have hn : v ∉ common h s := fun e => (mem_common h s v).mp e t hv
    simp [b,bary,hn]
  have Hb (t : D n) (a : Finset V) (ha : (h.symm (eval s t)).val ∈ faceSet a) :
      b ∈ faceSet a := by
    have sub : common h s ⊆ a := fun v hv => by
      by_contra hn
      exact (mem_common h s v).mp hv t (ha.2.1 v hn)
    exact ⟨(bary_mem hs).1,fun v hv => bz t v (ha.2.1 v hv),
      (Finset.sum_subset sub (fun v _ hn => by simp [b,bary,hn])).symm.trans (bary_mem hs).2.2⟩
  have hb : b ∈ realization K := by
    obtain ⟨a,ha,ht⟩ := mem_iUnion₂.mp (h.symm (pt s)).property
    exact mem_iUnion₂.mpr ⟨a,ha,Hb (base n) a ht⟩
  let c : ↥(hull h s) := ⟨h ⟨b,hb⟩,base n,by rw [h.symm_apply_apply]; exact bz _⟩
  let F (u : unitInterval × ↥(hull h s)) :=
    u.1.val • b + (1-u.1.val) • (h.symm u.2.val).val
  have HF (u : unitInterval × ↥(hull h s)) : F u ∈ realization K := by
    obtain ⟨t,ht⟩ := u.2.property
    obtain ⟨a,ha,ha'⟩ := mem_iUnion₂.mp (h.symm (eval s t)).property
    have B := Hb t a ha'
    have Y := carrier_face (h.symm u.2.val) a (fun v hv => ht v (ha'.2.1 v hv))
    refine mem_iUnion₂.mpr ⟨a,ha,fun i => add_nonneg (mul_nonneg u.1.property.1 (B.1 i))
      (mul_nonneg (sub_nonneg.mpr u.1.property.2) (Y.1 i)),?_,?_⟩
    · intro i hi
      simp [F,B.2.1 i hi,Y.2.1 i hi]
    · simp [F,Finset.sum_add_distrib,← Finset.mul_sum,B.2.2,Y.2.2]
  have hc (u : unitInterval × ↥(hull h s)) : h ⟨F u,HF u⟩ ∈ hull h s := by
    obtain ⟨t,ht⟩ := u.2.property
    exact ⟨t,fun v hv => by simp [F,bz t v hv,ht v hv]⟩
  have cf : Continuous F := by unfold F; fun_prop
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨c,⟨⟨⟨fun u => ⟨_,hc u⟩,(h.continuous.comp (cf.subtype_mk HF)).subtype_mk hc⟩,?_,?_⟩⟩⟩
  · intro y
    apply Subtype.ext
    apply h.symm.injective
    apply Subtype.ext
    simp [F]
  · intro y
    apply Subtype.ext
    apply h.symm.injective
    apply Subtype.ext
    simp [F,c]
end Carriers

lemma common_eq_first {s : S X n} {f : Fin (n+1) → Finset V} (hf : StrictMono f)
    (he : ∀ u, (h.symm (eval s u)).val = blend f u) : common h s = f 0 := by
  ext v
  rw [mem_common]
  constructor
  · intro H
    by_contra hn
    apply H (base n)
    rw [he]
    unfold blend
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : 0 = i
    · subst i; simp [bary,hn]
    · simp [base,Finsupp.single_apply,hi]
  · intro hv u
    rw [he]
    obtain ⟨i,hi⟩ := u.support_weights_nonempty
    have hp := lt_of_le_of_ne (u.nonneg i) (Ne.symm (Finsupp.mem_support_iff.mp hi))
    exact (Finset.sum_pos' (fun j _ => mul_nonneg (u.nonneg j) (bary_nonneg _ _))
      ⟨i,Finset.mem_univ _,mul_pos hp (bary_pos (hf.monotone (Fin.zero_le i) hv))⟩).ne'

lemma simplex_small {s : S X n} (hs : simplex h s) : (common h s).Nonempty := by
  obtain ⟨f,hf,hK,he⟩ := hs
  rw [common_eq_first hf (fun u => funext (he u))]
  exact (hK 0).2

lemma straighten_fixed (h : Triangulation K X) {s : S X n} {f : Fin (n+1) → Finset V}
    (hf : StrictMono f) (he : ∀ u, (h.symm (eval s u)).val = blend f u) :
    straighten h n (Finsupp.single s 1) = Finsupp.single f 1 := by
  induction n with
  | zero =>
    rw [straighten,Finsupp.linearCombination_single,one_smul,common_eq_first hf he]
    exact congrArg (fun g => Finsupp.single g (1 : ℤ)) (funext fun i =>
      congrArg f (show (0 : Fin (0+1)) = i by omega))
  | succ n ih =>
    have E : straighten h n (integralD X n (Finsupp.single s 1)) =
        fd V (n+1) (Finsupp.single f 1) := by
      rw [integralD_one,map_sum,fd,P202.SingularSubdivision.affineBoundary_single]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul,ih (hf.comp (Fin.strictMono_succAbove i)) (fun t => ?_)]
      change (h.symm (eval s (faceInclusion i t))).val = _
      rw [he,blend_face]
    rw [straighten,Finsupp.linearCombination_single,one_smul,common_eq_first hf he,E]
    have H := fd_prepend_one (f 0) f hf (Finset.Subset.refl _)
    rw [prepend_one,ite_eq_left (mem_range_self _),map_zero] at H
    exact (sub_eq_zero.mp H.symm).symm

lemma project_fixed {s : S X n} (hs : simplex h s) :
    projectFlags h n (Finsupp.single s 1) = Finsupp.single s 1 := by
  obtain ⟨f,hf,hK,he⟩ := hs
  have E : ∀ u, (h.symm (eval s u)).val = blend f u := fun u => funext (he u)
  have hr : realizable K f := fun u => by rw [← E]; exact (h.symm _).property
  rw [projectFlags,LinearMap.comp_apply,straighten_fixed h hf E,realizeFlags_one h hr]
  congr 1
  apply (simplexEquiv (TopCat.of X) n).injective
  apply ContinuousMap.ext
  intro t
  exact h.symm.injective (Subtype.ext ((flagSimplex_eval h f hr t).trans (E t).symm))

lemma project_simplex {s : S X n} (hs : (common h s).Nonempty)
    {r : S X n} (hr : r ∈ (projectFlags h n (Finsupp.single s 1)).support) :
    simplex h r := by
  obtain ⟨f,hf,E⟩ := project_support h hs hr
  exact ⟨f,hf.1,good_faces hf hs,fun u => congrFun (E u)⟩

def carrierLift (h : Triangulation K X) (s : S X n) (z : ZChain X n) : ZChain X (n+1) :=
  if simplex h s then 0 else
  if H : ∃ w, supported (hull h s) w ∧ integralD X n w = z then H.choose else 0

lemma carrierLift_support (h : Triangulation K X) (s : S X n) (z : ZChain X n) :
    supported (hull h s) (carrierLift h s z) := by
  unfold carrierLift
  split
  · exact sup_zero
  split
  · rename_i H; exact H.choose_spec.1
  · exact sup_zero

lemma carrierLift_boundary {s : S X n} (hs : (common h s).Nonempty) {z : ZChain X n}
    (hz : supported (hull h s) z) (hc : redCycle z) (hf : simplex h s → z = 0) :
    integralD X n (carrierLift h s z) = z := by
  unfold carrierLift
  by_cases e : simplex h s
  · rw [ite_eq_left e,map_zero,hf e]
  haveI := hull_contractible h hs
  haveI : Nonempty ↥(hull h s) := ⟨pt s,base n,fun _ hv => hv⟩
  have H := fill_supported hz hc
  rw [ite_eq_right e,dite_eq_left H]
  exact H.choose_spec.2

abbrev unitChain (s : S X n) : ZChain X n := Finsupp.single s 1

def carrierH (h : Triangulation K X) : ∀ k, ZChain X k →ₗ[ℤ] ZChain X (k+1)
  | 0 => Finsupp.linearCombination ℤ fun s =>
      carrierLift h s (unitChain s - projectFlags h 0 (unitChain s))
  | k+1 => Finsupp.linearCombination ℤ fun s =>
      carrierLift h s (unitChain s - projectFlags h (k+1) (unitChain s) -
        carrierH h k (integralD X k (unitChain s)))

lemma carrierH_support (h : Triangulation K X) (s : S X n) :
    supported (hull h s) (carrierH h n (unitChain s)) := by
  cases n <;> rw [carrierH,unitChain,Finsupp.linearCombination_single,one_smul] <;>
    exact carrierLift_support _ _ _

lemma carrierH_fixed {s : S X n} (hs : simplex h s) : carrierH h n (unitChain s) = 0 := by
  cases n <;> rw [carrierH,unitChain,Finsupp.linearCombination_single,one_smul,carrierLift,
    ite_eq_left hs]

lemma carrierH_faces (h : Triangulation K X) (s : S X (n+1)) :
    supported (hull h s) (carrierH h n (integralD X n (unitChain s))) := by
  intro t ht u
  obtain ⟨r,hr,ht⟩ := map_support _ _ ht
  obtain ⟨i,rfl⟩ := integralD_support s hr
  exact hull_face h s i (carrierH_support h _ t ht u)

lemma carrierH_faces_fixed {s : S X (n+1)} (hs : simplex h s) :
    carrierH h n (integralD X n (unitChain s)) = 0 := by
  rw [unitChain,integralD_one,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_zsmul,carrierH_fixed (simplex_face hs i),smul_zero]

lemma unit_hull (h : Triangulation K X) (s : S X n) : supported (hull h s) (unitChain s) :=
  sup_single (s := s) (A := hull h s) (fun t => ⟨t,fun _ hv => hv⟩) _

set_option backward.isDefEq.respectTransparency false in
lemma carrierH_zero (h : Triangulation K X) {s : S X 0} (hs : (common h s).Nonempty) :
    integralD X 0 (carrierH h 0 (unitChain s)) = unitChain s - projectFlags h 0 (unitChain s) := by
  rw [carrierH,unitChain,Finsupp.linearCombination_single,one_smul]
  apply carrierLift_boundary hs (sup_sub (unit_hull h s) (project_hull h hs))
  · change (augmentation ℤ ℤ (TopCat.of X)).hom (unitChain s - projectFlags h 0 (unitChain s)) = 0
    let f : Fin (0+1) → Finset V := fun _ => common h s
    have H : straighten h 0 (unitChain s) = Finsupp.single f 1 := by
      rw [straighten,unitChain,Finsupp.linearCombination_single,one_smul]
    have G : good h s f := straighten_good h s f (by
      change f ∈ (straighten h 0 (unitChain s)).support
      rw [H]; simp)
    rw [map_sub,projectFlags,LinearMap.comp_apply,H,realizeFlags_one h (good_realizable G hs),
      unitChain,P202.SingularChains.augmentation_single,P202.SingularChains.augmentation_single,sub_self]
  · intro hf
    rw [project_fixed hf,sub_self]

lemma small_unit {s : S X n} (hs : (common h s).Nonempty) : small h (unitChain s) := by
  intro t ht
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
  exact hs

lemma carrierH_step (h : Triangulation K X) {z : ZChain X (n+1)} (hz : small h z)
    (prev : ∀ y : ZChain X (n+1), small h y →
      integralD X n (carrierH h n (integralD X n y)) =
      integralD X n y - projectFlags h n (integralD X n y)) :
    integralD X (n+1) (carrierH h (n+1) z) =
      z - projectFlags h (n+1) z - carrierH h n (integralD X n z) := by
  refine agree_support ((integralD X (n+1)).comp (carrierH h (n+1)))
    ((LinearMap.id - projectFlags h (n+1)) - (carrierH h n).comp (integralD X n)) z ?_
  intro s hs
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply]
  rw [carrierH,Finsupp.linearCombination_single,one_smul]
  apply carrierLift_boundary (hz s hs)
    (sup_sub (sup_sub (unit_hull h s) (project_hull h (hz s hs))) (carrierH_faces h s))
  · have hsmall := small_unit (hz s hs)
    change integralD X n (unitChain s - projectFlags h (n+1) (unitChain s) -
      carrierH h n (integralD X n (unitChain s))) = 0
    rw [map_sub,map_sub,project_boundary h hsmall,prev _ hsmall,sub_self]
  · intro hf
    change unitChain s - projectFlags h (n+1) (unitChain s) -
      carrierH h n (integralD X n (unitChain s)) = 0
    rw [carrierH_faces_fixed hf,unitChain,project_fixed hf,sub_self,sub_zero]

theorem carrierH_identity (h : Triangulation K X) {z : ZChain X (n+1)} (hz : small h z) :
    integralD X (n+1) (carrierH h (n+1) z) =
      z - projectFlags h (n+1) z - carrierH h n (integralD X n z) := by
  induction n with
  | zero =>
    apply carrierH_step h hz
    intro y hy
    exact agree_support ((integralD X 0).comp (carrierH h 0))
      (LinearMap.id - projectFlags h 0) (integralD X 0 y)
      (fun t ht => carrierH_zero h (small_boundary h hy t ht))
  | succ n ih =>
    apply carrierH_step h hz
    intro y hy
    simpa only [integralD_squared,map_zero,sub_zero] using ih (small_boundary h hy)

/- Recover chain filling by pairing with homomorphisms into the quotient by boundaries,
flag chains and chains in the subcomplex. This works with arbitrary abelian fibres. -/
section Algebra

section Dual
variable (L : System.{0,v} X) (B : Type v) [AddCommGroup B]

def dualSystem : System.{0,v} X where
  F x := L.F x →ₗ[ℤ] B
  ab _ := inferInstance
  transport p := {
    toFun := fun f => f.comp (L.transport p).symm.toAddMonoidHom.toIntLinearMap
    invFun := fun f => f.comp (L.transport p).toAddMonoidHom.toIntLinearMap
    left_inv := by intro f; ext x; simp
    right_inv := by intro f; ext x; simp
    map_add' := by intros; rfl }
  refl x f := by
    ext a
    change f ((L.transport _).symm a) = f a
    exact congrArg f ((AddEquiv.symm_apply_eq _).mpr (L.refl _ _).symm)
  comp p q f := by
    ext a
    change f ((L.transport (p.trans q)).symm a) =
      f ((L.transport p).symm ((L.transport q).symm a))
    apply congrArg f
    apply (L.transport (p.trans q)).injective
    rw [AddEquiv.apply_symm_apply, L.comp p q, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]

variable {B}
def pairing (a : Co (dualSystem L B) n) : Cn L n →ₗ[ℤ] B :=
  DirectSum.toModule ℤ _ _ a

lemma pairing_incl (a : Co (dualSystem L B) n) (s : S X n) (x : L.F (pt s)) :
    pairing L a (incl L s x) = (show L.F (pt s) →ₗ[ℤ] B from a s) x := by
  unfold pairing incl insertCoeff
  erw [DirectSum.toModule_lof]

lemma pairing_d (a : Co (dualSystem L B) n) (z : Cn L (n+1)) :
    pairing L a (d L n z) = pairing L (δ (dualSystem L B) a) z := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add,hy,hz]
  | of s x =>
    change pairing L a (d L n (incl L s x)) = pairing L _ (incl L s x)
    rw [d_incl,map_sum,pairing_incl,δ]
    change _ = (∑ i : Fin (n+2), (-1 : ℤ)^i.val •
      (show L.F (pt s) →ₗ[ℤ] B from (edge (dualSystem L B) s i).symm (a (face i s)))) x
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul,pairing_incl,LinearMap.smul_apply]
    rfl

lemma pairing_zero (a : Co (dualSystem L B) n) (z : Cn L n)
    (ha : ∀ s, z s ≠ 0 → a s = 0) : pairing L a z = 0 := by
  rw [← DirectSum.sum_support_of z,map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  change pairing L a (incl L s (z s)) = _
  rw [pairing_incl,ha s (DFinsupp.mem_support_iff.mp hs)]
  rfl

lemma pairing_mixed (a : Co (dualSystem L B) n) (ha : vanishes (dualSystem L B) A a)
    (hf : ∀ s, simplex h s → a s = 0) {z : Cn L n} (hz : mixed h L A z) :
    pairing L a z = 0 := by
  obtain ⟨w,hw,he⟩ := hz
  have e := pairing_zero L a (z-w) (fun s hs => ha s (Classical.byContradiction fun hn => hs (he s hn)))
  rw [map_sub,pairing_zero L a w (fun s hs => hf s (Classical.byContradiction fun hn => hs (hw s hn))),
    sub_zero] at e
  exact e
end Dual

def relations (h : Triangulation K X) (L : System.{0,v} X) (A : Set X) (n : ℕ) :
    Submodule ℤ (Cn L n) where
  carrier := {y | ∃ w, mixed h L A (y - d L n w)}
  zero_mem' := ⟨0,0,fun _ _ => rfl,by simp; exact fun _ _ => rfl⟩
  add_mem' := by
    rintro y z ⟨u,a,ha,hu⟩ ⟨w,b,hb,hw⟩
    refine ⟨u+w,a+b,chains_add ha hb,?_⟩
    rw [map_add,add_sub_add_comm,add_sub_add_comm]
    intro s hs
    rw [DFinsupp.add_apply,hu s hs,hw s hs,add_zero]
  smul_mem' := by
    rintro m y ⟨u,a,ha,hu⟩
    refine ⟨m • u,m • a,?_,?_⟩
    · intro s hs
      rw [DFinsupp.smul_apply,ha s hs,smul_zero]
    · rw [map_smul,← smul_sub,← smul_sub]
      intro s hs
      rw [DFinsupp.smul_apply,hu s hs,smul_zero]

theorem chain_of_co (F : ∀ E : System.{0,v} X, coFilling h E A) :
    chainFilling h L A := by
  intro n y hy
  cases n with
  | zero =>
    obtain ⟨w,hw⟩ := zero_chainFilling h y
    exact ⟨w,_,hw,by rw [sub_self]; exact fun _ _ => rfl⟩
  | succ n =>
    let R := relations h L A (n+1)
    let E := dualSystem L (Cn L (n+1) ⧸ R)
    let a : Co E (n+1) := fun s => R.mkQ.comp (incl L s)
    have hp (z : Cn L (n+1)) : pairing L a z = R.mkQ z := by
      induction z using DirectSum.induction_on with
      | zero => simp
      | add y z hy hz => simp only [map_add,hy,hz]
      | of s x => exact pairing_incl L a s x
    have hv : vanishes E A a := by
      intro s hs
      change R.mkQ.comp (incl L s) = 0
      ext x
      change R.mkQ (incl L s x) = 0
      apply (Submodule.Quotient.mk_eq_zero R).mpr
      refine ⟨0,0,fun _ _ => rfl,?_⟩
      rw [map_zero,sub_zero,sub_zero]
      intro t ht
      exact DirectSum.of_eq_of_ne _ _ _ (fun e => ht (e.symm ▸ hs))
    have hf (s : S X (n+1)) (hs : simplex h s) : a s = 0 := by
      change R.mkQ.comp (incl L s) = 0
      ext x
      change R.mkQ (incl L s x) = 0
      apply (Submodule.Quotient.mk_eq_zero R).mpr
      refine ⟨0,_,incl_chains hs x,?_⟩
      rw [map_zero,sub_zero,sub_self]
      exact fun _ _ => rfl
    have hc : δ E a = 0 := by
      funext s
      change (show L.F (pt s) →ₗ[ℤ] _ from δ E a s) = 0
      ext x
      change (show L.F (pt s) →ₗ[ℤ] _ from δ E a s) x = 0
      rw [← pairing_incl L (δ E a),← pairing_d,hp]
      apply (Submodule.Quotient.mk_eq_zero R).mpr
      refine ⟨incl L s x,0,fun _ _ => rfl,?_⟩
      rw [sub_self,sub_zero]
      exact fun _ _ => rfl
    obtain ⟨b,hb,hf',db⟩ := F E _ a ⟨hv,hc⟩ hf
    have e := pairing_mixed L b hb hf' (show mixed h L A (d L n y) from hy)
    rw [pairing_d,db,hp] at e
    exact (Submodule.Quotient.mk_eq_zero R).mp e

end Algebra

/- Use path independence in each contractible carrier to evaluate the integral
homotopy with local coefficients. -/
section Hull

open P202Specs.Topology
section Local
variable (L : System.{0,v} X)
def route (U : Set X) [ContractibleSpace U] {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    PathClass x y :=
  (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (⟨x,hx⟩ : U) ⟨y,hy⟩)).map
    ⟨Subtype.val,continuous_subtype_val⟩

lemma route_unique {U : Set X} [ContractibleSpace U] {Y : Type} [TopologicalSpace Y]
    (g : C(Y,X)) (hg : ∀ y, g y ∈ U) {x y : Y} (p : PathClass x y) :
    p.map g = route U (hg x) (hg y) := by
  let f : C(Y,U) := ⟨fun z => ⟨g z,hg z⟩,g.continuous.subtype_mk _⟩
  let i : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  change p.map (i.comp f) = _
  rw [Path.Homotopic.Quotient.map_comp]
  exact congrArg (fun q : PathClass (f x) (f y) => q.map i) (Subsingleton.elim _ _)

lemma route_sub {U W : Set X} [ContractibleSpace U] [ContractibleSpace W]
    (e : W ⊆ U) {x y : X} (hx : x ∈ W) (hy : y ∈ W) :
    route W hx hy = route U (e hx) (e hy) :=
  route_unique (U := U) (⟨Subtype.val,continuous_subtype_val⟩ : C(W,X))
    (fun z => e z.property) (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) _

lemma route_trans {U : Set X} [ContractibleSpace U] {x y z : X}
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    (route U hx hy).trans (route U hy hz) = route U hx hz := by
  let i : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (⟨x,hx⟩ : U) ⟨y,hy⟩)
  let q := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (⟨y,hy⟩ : U) ⟨z,hz⟩)
  have H : (p.trans q).map i = (p.map i).trans (q.map i) :=
    (FundamentalGroupoid.map i).map_comp p q
  exact H.symm.trans (route_unique i (fun t => t.property) (p.trans q))

lemma route_refl {U : Set X} [ContractibleSpace U] {x : X} (hx : x ∈ U) :
    route U hx hx = Path.Homotopic.Quotient.refl x :=
  (route_unique (U := U) (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X))
    (fun t => t.property) (Path.Homotopic.Quotient.refl (⟨x,hx⟩ : U))).symm

lemma inverse_comp {x y z : X} (p : PathClass x y) (q : PathClass y z)
    (r : PathClass x z) (he : p.trans q = r) (a : L.F z) :
    (L.transport p).symm ((L.transport q).symm a) = (L.transport r).symm a := by
  subst r
  apply (L.transport (p.trans q)).injective
  rw [AddEquiv.apply_symm_apply,L.comp,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

lemma edge_route {U : Set X} [ContractibleSpace U] {s : S X (n+1)} (hs : inside U s)
    (i : Fin (n+2)) :
    edge L s i = L.transport (route U (hs (base _)) (hs (faceInclusion i (base _)))) := by
  unfold edge move
  rw [route_unique (eval s) hs]

def localEval (U : Set X) [ContractibleSpace U] {x : X} (hx : x ∈ U) (a : Co L n) :
    ZChain X n →ₗ[ℤ] L.F x :=
  Finsupp.linearCombination ℤ fun t =>
    if ht : pt t ∈ U then (L.transport (route U hx ht)).symm (a t) else 0

lemma localEval_unit {U : Set X} [ContractibleSpace U] {x : X} (hx : x ∈ U)
    (a : Co L n) {t : S X n} (ht : pt t ∈ U) :
    localEval L U hx a (unitChain t) = (L.transport (route U hx ht)).symm (a t) := by
  rw [localEval,unitChain,Finsupp.linearCombination_single,one_smul,dite_eq_left ht]

lemma evaluate_zero {B : Type v} [AddCommGroup B]
    (f : ZChain X n →ₗ[ℤ] B) (z : ZChain X n)
    (H : ∀ s ∈ z.support, f (unitChain s) = 0) : f z = 0 := by
  rw [basis_expansion z,map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [map_zsmul,H s hs,smul_zero]

lemma localEval_boundary {U : Set X} [ContractibleSpace U] {x : X} (hx : x ∈ U)
    (a : Co L n) (ha : δ L a = 0) {z : ZChain X (n+1)} (hz : supported U z) :
    localEval L U hx a (integralD X n z) = 0 := by
  refine evaluate_zero ((localEval L U hx a).comp (integralD X n)) z ?_
  intro t ht
  have H := hz t ht
  have e := congrFun ha t
  change (∑ i : Fin (n+2), (-1 : ℤ)^i.val • (edge L t i).symm (a (face i t))) = 0 at e
  rw [LinearMap.comp_apply,unitChain,integralD_one,map_sum]
  have G := congrArg (L.transport (route U hx (H (base _)))).symm e
  rw [map_zero,map_sum] at G
  refine Eq.trans (Finset.sum_congr rfl ?_) G
  intro i _
  rw [map_zsmul,map_zsmul,edge_route L H i]
  have hi : pt (face i t) ∈ U := H (faceInclusion i (base _))
  rw [localEval_unit L hx a hi]
  exact congrArg (_ • ·) (inverse_comp L _ _ _ (route_trans hx (H (base _)) hi) _).symm

lemma localEval_change {U W : Set X} [ContractibleSpace U] [ContractibleSpace W]
    (e : W ⊆ U) {x y : X} (hx : x ∈ U) (hy : y ∈ W) (a : Co L n)
    {z : ZChain X n} (hz : supported W z) :
    (L.transport (route U hx (e hy))).symm (localEval L W hy a z) =
    localEval L U hx a z := by
  rw [basis_expansion z,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have H : pt t ∈ W := hz t ht (base _)
  rw [map_zsmul,map_zsmul,map_zsmul,localEval_unit L hy a H,localEval_unit L hx a (e H)]
  rw [route_sub e hy H,inverse_comp L _ _ _ (route_trans hx (e hy) (e H))]

lemma pt_hull (h : Triangulation K X) (s : S X n) : pt s ∈ hull h s :=
  ⟨base n,fun _ hv => hv⟩

def smallPrimitive (h : Triangulation K X) (a : Co L (n+1)) : Co L n := fun s =>
  if hs : (common h s).Nonempty then
    letI := hull_contractible h hs
    localEval L (hull h s) (pt_hull h s) a (carrierH h n (unitChain s))
  else 0

lemma smallPrimitive_value {s : S X n} (hs : (common h s).Nonempty)
    [ContractibleSpace ↥(hull h s)] (a : Co L (n+1)) :
    smallPrimitive L h a s =
      localEval L (hull h s) (pt_hull h s) a (carrierH h n (unitChain s)) := by
  rw [smallPrimitive,dite_eq_left hs]

lemma smallPrimitive_relative (hA : faceClosed h A) {a : Co L (n+1)}
    (ha : vanishes L A a) : vanishes L A (smallPrimitive L h a) := by
  intro s hs
  by_cases e : (common h s).Nonempty
  · letI := hull_contractible h e
    rw [smallPrimitive_value L e]
    apply evaluate_zero
    intro t ht
    have H := carrierH_support h s t ht
    rw [localEval_unit L _ _ (show pt t ∈ hull h s from H (base _)),
      ha t (fun x => hull_subset h hA hs (H x)),map_zero]
  · exact dif_neg e

lemma smallPrimitive_flags (h : Triangulation K X) (a : Co L (n+1)) (s : S X n)
    (hs : simplex h s) : smallPrimitive L h a s = 0 := by
  letI := hull_contractible h (simplex_small hs)
  rw [smallPrimitive_value L (simplex_small hs),carrierH_fixed hs,map_zero]

lemma smallPrimitive_delta {s : S X (n+1)} (hs : (common h s).Nonempty)
    [ContractibleSpace ↥(hull h s)] (a : Co L (n+1)) :
    δ L (smallPrimitive L h a) s =
      localEval L (hull h s) (pt_hull h s) a (carrierH h n (integralD X n (unitChain s))) := by
  rw [δ,unitChain,integralD_one,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := hs.mono (common_face h s i)
  letI := hull_contractible h e
  have H : inside (hull h s) s := fun t => ⟨t,fun _ hv => hv⟩
  rw [map_zsmul,map_zsmul,smallPrimitive_value L e,edge_route L H i]
  exact congrArg (_ • ·) (localEval_change L (hull_face h s i) (pt_hull h s)
    (pt_hull h (face i s)) a (carrierH_support h (face i s)))

theorem smallPrimitive_eq {a : Co L (n+1)} (ha : δ L a = 0)
    (hf : ∀ r, simplex h r → a r = 0) {s : S X (n+1)} (hs : (common h s).Nonempty) :
    δ L (smallPrimitive L h a) s = a s := by
  letI := hull_contractible h hs
  have hp : localEval L (hull h s) (pt_hull h s) a
      (projectFlags h (n+1) (unitChain s)) = 0 := by
    apply evaluate_zero
    intro r hr
    have H : pt r ∈ hull h s := project_hull h hs r hr (base _)
    rw [localEval_unit L _ _ H,hf r (project_simplex hs hr),map_zero]
  have hu : localEval L (hull h s) (pt_hull h s) a (unitChain s) = a s := by
    rw [localEval_unit L _ _ (pt_hull h s),route_refl]
    exact (AddEquiv.symm_apply_eq _).mpr (L.refl _ _).symm
  have E := localEval_boundary L (pt_hull h s) a ha (carrierH_support h s)
  rw [carrierH_identity h (small_unit hs),map_sub,map_sub,hp,hu,sub_zero] at E
  rw [smallPrimitive_delta L hs]
  exact (sub_eq_zero.mp E).symm

end Local
end Hull

/- Evaluate subdivision in the parameter simplex before pushing to the space.
This retains the transports even when the singular simplex identifies points. -/
section Subd

open P202.SmallChainHomology P202.SingularSubdivision P202Specs.SingularSubdivision
open P202Specs.SmallChainHomology
open CategoryTheory

def standard (n : ℕ) : S (D n) n :=
  (simplexEquiv (TopCat.of (D n)) n).symm (ContinuousMap.id _)

def through (L : System.{0,v} X) (s : S X n) (a : Co L k) :
    ZChain (D n) k →ₗ[ℤ] L.F (pt s) :=
  Finsupp.linearCombination ℤ fun t =>
    (move L s (base n) (pt t)).symm (a (restrict s (eval t)))

lemma through_unit (s : S X n) (a : Co L k) (t : S (D n) k) :
    through L s a (unitChain t) =
      (move L s (base n) (pt t)).symm (a (restrict s (eval t))) := by
  rw [through,unitChain,Finsupp.linearCombination_single,one_smul]

lemma move_self (L : System.{0,v} X) (s : S X n) (x : D n) (a : L.F (eval s x)) :
    (move L s x x).symm a = a := by
  have H := move_comp L s (ContinuousMap.id (D n)) x x x
  have E : (move L s x x).trans (move L s x x) = move L s x x := H
  exact (AddEquiv.symm_apply_eq _).mpr
    ((move L s x x).injective (DFunLike.congr_fun E a).symm)

lemma through_standard (s : S X n) (a : Co L n) :
    through L s a (unitChain (standard n)) = a s := by
  rw [through_unit]
  exact move_self L s (base n) (a s)

lemma through_boundary (s : S X n) {a : Co L k} (ha : δ L a = 0)
    (z : ZChain (D n) (k+1)) :
    through L s a (integralD (D n) k z) = 0 := by
  refine evaluate_zero ((through L s a).comp (integralD (D n) k)) z ?_
  intro t _
  rw [LinearMap.comp_apply,unitChain,integralD_one,map_sum]
  have E := congrFun ha (restrict s (eval t))
  change (∑ i : Fin (k+2), (-1 : ℤ)^i.val •
    (edge L (restrict s (eval t)) i).symm (a (face i (restrict s (eval t))))) = 0 at E
  have G := congrArg (move L s (base n) (pt t)).symm E
  erw [map_zero,map_sum] at G
  refine Eq.trans (Finset.sum_congr rfl ?_) G
  intro i _
  erw [map_zsmul,map_zsmul,through_unit]
  have H := move_comp L s (eval t) (base n) (base _) (faceInclusion i (base k))
  exact congrArg (_ • ·) (congrArg (fun e : L.F (pt s) ≃+ L.F (pt (face i (restrict s (eval t)))) =>
      e.symm (a (face i (restrict s (eval t))))) H.symm)

variable {Y : Type} [TopologicalSpace Y]
def pushZ (f : C(Y,X)) (n : ℕ) : ZChain Y n →ₗ[ℤ] ZChain X n :=
  ((chainMap ℤ ℤ (TopCat.ofHom f)).f n).hom

lemma pushZ_unit (f : C(Y,X)) (t : S Y n) :
    pushZ f n (unitChain t) =
      unitChain ((simplexEquiv (TopCat.of X) n).symm (f.comp (eval t))) :=
  P202.SingularChains.chainMap_single ℤ ℤ (TopCat.ofHom f) _ _ _

lemma through_face (s : S X (n+1)) (i : Fin (n+2)) (a : Co L k) (z : ZChain (D n) k) :
    (edge L s i).symm (through L (face i s) a z) =
      through L s a (pushZ (faceInclusion i) k z) := by
  rw [basis_expansion z,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,pushZ_unit,through_unit,through_unit]
  have H := move_comp L s (faceInclusion i) (base _) (base _) (pt t)
  exact congrArg (_ • ·) (congrArg (fun e : L.F (pt s) ≃+ L.F (pt (restrict (face i s) (eval t))) =>
      e.symm (a (restrict (face i s) (eval t)))) H)

abbrev subdiv (X : Type) [TopologicalSpace X] (n m : ℕ) :=
  iterateSubdivision ℤ (TopCat.of X) n m
abbrev prism (X : Type) [TopologicalSpace X] (n m : ℕ) :=
  iterateHomotopy ℤ (TopCat.of X) n m

set_option backward.isDefEq.respectTransparency false in
lemma pushZ_subdiv (f : C(Y,X)) (m : ℕ) (z : ZChain Y n) :
    subdiv X n m (pushZ f n z) = pushZ f n (subdiv Y n m z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold subdiv at *
    rw [iterateSubdivision_succ,iterateSubdivision_succ,ih]
    exact subdivision_natural ℤ (TopCat.ofHom f) n _

set_option backward.isDefEq.respectTransparency false in
lemma pushZ_prism (f : C(Y,X)) (m : ℕ) (z : ZChain Y n) :
    prism X n m (pushZ f n z) = pushZ f (n+1) (prism Y n m z) := by
  induction m with
  | zero => simp [prism]
  | succ m ih =>
    unfold prism at *
    rw [iterateHomotopy_succ,iterateHomotopy_succ,map_add,ih,pushZ_subdiv]
    exact congrArg (_ + ·) (homotopy_natural ℤ (TopCat.ofHom f) n _)

def approxPrimitive (m : ℕ) (a : Co L (n+1)) : Co L n := fun s =>
  through L s a (prism (D n) n m (unitChain (standard n)))

lemma approxPrimitive_delta (m : ℕ) (a : Co L (n+1)) (s : S X (n+1)) :
    δ L (approxPrimitive m a) s =
      through L s a (prism (D (n+1)) n m
        (integralD (D (n+1)) n (unitChain (standard (n+1))))) := by
  rw [δ,unitChain,integralD_one,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,map_zsmul,approxPrimitive,through_face,← pushZ_prism,pushZ_unit]
  rfl

end Subd

/- Once a cocycle vanishes on small simplices, evaluation of the iterated
homotopy stabilizes simplex by simplex. A common depth is needed only on finitely
many faces at a time. -/
section Finish

open P202.SmallChainHomology P202.SingularSubdivision P202Specs.SingularSubdivision
open P202Specs.SmallChainHomology

def pullStars (h : Triangulation K X) (s : S X n) : OpenCover (TopCat.of (D n)) V where
  sets i := eval s ⁻¹' (stars h).sets i
  isOpen i := ((stars h).isOpen i).preimage (eval s).continuous
  covers x := (stars h).covers (eval s x)

def fine (h : Triangulation K X) (s : S X n) (m : ℕ) :=
  IsSmall (pullStars h s).sets (subdiv (D n) n m (unitChain (standard n)))

theorem fine_exists (h : Triangulation K X) (s : S X n) : ∃ m, fine h s m :=
  let U := pullStars h s
  P202.Topology.smallChainEventualSubdivision ℤ (TopCat.of (D n)) V U.sets U.isOpen U.covers
    n (standard n)

def depth (h : Triangulation K X) (s : S X n) := (fine_exists h s).choose

lemma fine_mono {s : S X n} {i j : ℕ} (hi : fine h s i) (hij : i ≤ j) : fine h s j :=
  iterateSubdivision_small_of_le ℤ _ (pullStars h s) n i j hij _ hi

lemma fine_depth (h : Triangulation K X) (s : S X n) {m : ℕ} (hm : depth h s ≤ m) :
    fine h s m := fine_mono (fine_exists h s).choose_spec hm

lemma fine_zero {s : S X n} (hs : (common h s).Nonempty) : fine h s 0 := by
  change IsSmall (pullStars h s).sets (unitChain (standard n))
  intro t ht
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
  obtain ⟨i,hi⟩ := hs
  refine ⟨i,?_⟩
  rintro _ ⟨u,rfl⟩
  exact (mem_common h s i).mp hi u

def zeroSmall (h : Triangulation K X) (a : Co L k) :=
  ∀ t, (common h t).Nonempty → a t = 0

lemma through_small {s : S X n} {a : Co L k} (ha : zeroSmall h a)
    {z : ZChain (D n) k} (hz : IsSmall (pullStars h s).sets z) :
    through L s a z = 0 := by
  apply evaluate_zero
  intro t ht
  obtain ⟨i,hi⟩ := hz t ht
  have H : (common h (restrict s (eval t))).Nonempty :=
    ⟨i,(mem_common _ _ _).mpr fun u => hi (mem_range_self u)⟩
  erw [through_unit,ha _ H,map_zero]

lemma approx_stable {s : S X n} {a : Co L (n+1)} (ha : zeroSmall h a)
    {i j : ℕ} (hi : fine h s i) (hij : i ≤ j) :
    approxPrimitive j a s = approxPrimitive i a s := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have H := (preserves_small ℤ _ (pullStars h s).sets n _ (fine_mono hi hj)).2
    rw [← ih]
    unfold approxPrimitive prism
    rw [iterateHomotopy_succ,map_add,through_small ha H,add_zero]

def stablePrimitive (h : Triangulation K X) (a : Co L (n+1)) : Co L n :=
  fun s => approxPrimitive (depth h s) a s

lemma stable_relative (h : Triangulation K X) {a : Co L (n+1)} (ha : vanishes L A a) :
    vanishes L A (stablePrimitive h a) := by
  intro s hs
  apply evaluate_zero
  intro t _
  erw [through_unit,ha _ (fun u => hs (eval t u)),map_zero]

lemma stable_small {a : Co L (n+1)} (ha : zeroSmall h a) :
    zeroSmall h (stablePrimitive h a) := by
  intro s hs
  rw [stablePrimitive,approx_stable ha (fine_zero hs) (Nat.zero_le _)]
  simp [approxPrimitive,prism]

lemma approx_fine {a : Co L (n+1)} (ha : zeroSmall h a) (hc : δ L a = 0)
    {s : S X (n+1)} {m : ℕ} (hm : fine h s m) :
    δ L (approxPrimitive m a) s = -a s := by
  let z := unitChain (standard (n+1))
  have H : integralD (D (n+1)) (n+1) (prism (D (n+1)) (n+1) m z) +
      prism (D (n+1)) n m (integralD (D (n+1)) n z) =
      subdiv (D (n+1)) (n+1) m z - z :=
    iterateHomotopy_identity ℤ (TopCat.of (D (n+1))) n m z
  have G := congrArg (through L s a) H
  rw [map_add,map_sub,through_boundary s hc,zero_add,through_small ha hm] at G
  rw [approxPrimitive_delta]
  exact G.trans (by rw [zero_sub,through_standard])

lemma stable_delta {a : Co L (n+1)} (ha : zeroSmall h a) (hc : δ L a = 0) (s : S X (n+1)) :
    δ L (stablePrimitive h a) s = -a s := by
  let m := max (depth h s) (Finset.univ.sup fun i => depth h (face i s))
  rw [← approx_fine ha hc (fine_depth h s (show depth h s ≤ m from le_max_left _ _))]
  unfold δ
  refine Finset.sum_congr rfl fun i _ => ?_
  have H : depth h (face i s) ≤ m := le_trans
    (Finset.le_sup (f := fun j => depth h (face j s)) (Finset.mem_univ i)) (le_max_right _ _)
  rw [approx_stable ha (fine_depth h (face i s) le_rfl) H]
  rfl

theorem coFilling_of_faceClosed (hA : faceClosed h A) (L : System.{0,v} X) :
    coFilling h L A := by
  intro k a ha hf
  cases k with
  | zero => exact zero_coFilling h a ha hf
  | succ n =>
    let b := smallPrimitive L h a
    have hb : vanishes L A b := smallPrimitive_relative L hA ha.1
    let r := a - δ L b
    have hr : zeroSmall h r := fun s hs =>
      sub_eq_zero.mpr (smallPrimitive_eq L ha.2 hf hs).symm
    have rc : δ L r = 0 := by rw [show r = a - δ L b from rfl,delta_sub,ha.2,δ_squared,sub_zero]
    have rv : vanishes L A r := by
      intro s hs
      exact sub_eq_zero.mpr ((ha.1 s hs).trans (delta_vanishes hb s hs).symm)
    refine ⟨b - stablePrimitive h r,?_,?_,?_⟩
    · intro s hs
      exact sub_eq_zero.mpr ((hb s hs).trans (stable_relative h rv s hs).symm)
    · intro s hs
      exact sub_eq_zero.mpr ((smallPrimitive_flags L h a s hs).trans
        (stable_small hr s (simplex_small hs)).symm)
    · rw [delta_sub]
      funext s
      rw [Pi.sub_apply,stable_delta hr rc]
      change δ L b s - -(a s - δ L b s) = a s
      abel

theorem comparison : comparisonStatement.{v} := by
  apply comparison_of_fillings
  intro M _ V K _ h _ L A hA
  exact ⟨chain_of_co (coFilling_of_faceClosed hA),coFilling_of_faceClosed hA L⟩

end Finish

end IndexGeometry.TOP08.FlagComparison
