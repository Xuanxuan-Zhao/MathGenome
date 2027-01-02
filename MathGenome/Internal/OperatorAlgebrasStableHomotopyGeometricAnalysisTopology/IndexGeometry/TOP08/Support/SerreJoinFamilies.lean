import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SerreJoinFamilies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SerreJoin

noncomputable section
open scoped unitInterval
open Classical Convexity
open P202Specs.SingularChains (face simplexEquiv faceInclusion chainMap)
namespace IndexGeometry.TOP08.SerreJoin.Families
open DualCells ThickCap Simplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
variable {i j : ℕ} {R : C(P,Y)}
abbrev Model.Family := @Families.Family
abbrev Model.start := @Families.start
abbrev Model.reindex := @Families.reindex
abbrev Model.insert := @Families.insert

private lemma blocks (i j : ℕ) (k : Fin (i+j+1+1)) :
    (∃ a, left i j a = k) ∨ (∃ a, right i j a = k) := by
  by_cases h : k.val < i+1
  · exact .inl ⟨⟨k,h⟩,rfl⟩
  · exact .inr ⟨⟨k.val-(i+1),by omega⟩,Fin.ext (by simp [right]; omega)⟩

private lemma sep (a : Fin (i+1)) (b : Fin (j+1)) : left i j a ≠ right i j b := by
  simp [left,right,Fin.ext_iff]; omega

private lemma total (z : D (i+j+1)) :
    (∑ a, z.weights (left i j a)) + (∑ a, z.weights (right i j a)) = 1 := by
  let f : Fin (i+1) ⊕ Fin (j+1) → Fin (i+j+1+1) := Sum.elim (left i j) (right i j)
  have hf : Function.Bijective f := by
    constructor
    · rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (Fin.ext (congrArg (@Fin.val (i+j+1+1)) h))
      · exact (sep a b h).elim
      · exact (sep b a h.symm).elim
      · simp [f,right,Fin.ext_iff] at h
        exact congrArg Sum.inr (Fin.ext h)
    · intro k
      rcases blocks i j k with ⟨a,rfl⟩|⟨a,rfl⟩
      · exact ⟨.inl a,rfl⟩
      · exact ⟨.inr a,rfl⟩
  have e := hf.sum_comp z.weights
  rw [Fintype.sum_sum_type, StdSimplex.total_of_fintype] at e
  exact e

lemma join_left (u : D i) (w : D j) (t : I) (a : Fin (i+1)) :
    (join u w t).weights (left i j a) = t.val * u.weights a := by
  have hl : Function.Injective (left i j) := fun _ _ h => Fin.ext (congrArg (@Fin.val (i+j+1+1)) h)
  have hn : left i j a ∉ Set.range (right i j) := by
    rintro ⟨b,e⟩; exact sep a b e.symm
  simp [join,StdSimplex.weights_convexCombPair,StdSimplex.weights_map,
    Finsupp.mapDomain_apply_of_injective hl,Finsupp.mapDomain_of_notMem_range _ _ hn]

lemma join_right (u : D i) (w : D j) (t : I) (b : Fin (j+1)) :
    (join u w t).weights (right i j b) = (1-t.val) * w.weights b := by
  have hr : Function.Injective (right i j) := by
    intro a b h; simpa [right,Fin.ext_iff] using h
  have hn : right i j b ∉ Set.range (left i j) := by
    rintro ⟨a,e⟩; exact sep a b e
  simp [join,StdSimplex.weights_convexCombPair,StdSimplex.weights_map,
    Finsupp.mapDomain_apply_of_injective hr,Finsupp.mapDomain_of_notMem_range _ _ hn]

private lemma normalize (f : Fin (i+1) → ℝ) (h : ∀ a, 0 ≤ f a) :
    ∃ u : D i, ∀ a, (∑ k, f k) * u.weights a = f a := by
  by_cases e : ∑ k, f k = 0
  · exact ⟨base i,fun a => by rw [e,zero_mul, (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => h k)).mp e a (Finset.mem_univ _)]⟩
  have hp : 0 ≤ ∑ k, f k := Finset.sum_nonneg fun k _ => h k
  refine ⟨⟨Finsupp.equivFunOnFinite.symm (fun a => f a / ∑ k, f k),
    fun a => div_nonneg (h a) hp,?_⟩,fun a => mul_div_cancel₀ _ e⟩
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp [← Finset.sum_div,div_self e]

def quotient (i j : ℕ) : C(D i × D j × I,D (i+j+1)) := by
  refine ⟨fun p => join p.1 p.2.1 p.2.2,?_⟩
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  refine continuous_pi (fun k => ?_)
  rcases blocks i j k with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
    simp only [Function.comp_apply,join_left,join_right] <;> fun_prop

theorem quotientMap (i j : ℕ) : Topology.IsQuotientMap (quotient i j) := by
  let : T2Space (D (i+j+1)) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  refine .of_surjective_continuous ?_ (quotient i j).continuous
  intro z
  obtain ⟨u,hu⟩ := normalize (fun a => z.weights (left i j a)) (fun a => StdSimplex.weights_nonneg _)
  obtain ⟨w,hw⟩ := normalize (fun a => z.weights (right i j a)) (fun a => StdSimplex.weights_nonneg _)
  have e := total (i := i) (j := j) z
  have hp : 0 ≤ ∑ a, z.weights (right i j a) := Finset.sum_nonneg fun _ _ => StdSimplex.weights_nonneg _
  let t : I := ⟨∑ a, z.weights (left i j a),
    Finset.sum_nonneg fun _ _ => StdSimplex.weights_nonneg _,by linarith⟩
  refine ⟨(u,w,t),?_⟩
  change join u w t = z
  ext k
  rcases blocks i j k with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [join_left]; exact hu a
  · rw [join_right,show 1-t.val = ∑ a, z.weights (right i j a) by dsimp [t]; linarith]
    exact hw a

lemma atZero (u : D i) (w : D j) : join u w 0 = StdSimplex.map (right i j) w := by
  apply StdSimplex.ext
  simp [join]

lemma atOne (u : D i) (w : D j) : join u w 1 = StdSimplex.map (left i j) u := by
  apply StdSimplex.ext
  simp [join]

variable {b : S Y i}
local instance simplexT2 (n : ℕ) : T2Space (D n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
def traceMap (s : S (Family R b) j) : C(D i × D j × I,Y) := by
  refine ⟨fun p => (eval s p.2.1).val.val.2 p.2.2 p.1,?_⟩
  exact ((((eval s).continuous.comp continuous_snd.fst).subtype_val.subtype_val.snd.eval
    continuous_snd.snd).eval continuous_fst)

lemma traceZero (s : S (Family R b) j) (w : D j) (u : D i) :
    (eval s w).val.val.2 0 u = R (start R b (eval s w)) :=
  DFunLike.congr_fun (eval s w).val.property u
lemma traceOne (s : S (Family R b) j) (w : D j) (u : D i) :
    (eval s w).val.val.2 1 u = eval b u :=
  DFunLike.congr_fun (show (eval s w).val.val.2 1 = eval b from (eval s w).property) u

lemma factors (s : S (Family R b) j) : Function.FactorsThrough (traceMap s) (quotient i j) := by
  rintro ⟨u,w,t⟩ ⟨u',w',t'⟩ (h : join u w t = join u' w' t')
  have hl (a) := congrArg (fun z : D (i+j+1) => z.weights (left i j a)) h
  simp only [join_left] at hl
  have he : t = t' := by
    apply Subtype.ext
    simpa [← Finset.mul_sum] using Finset.sum_congr (@Eq.refl (Finset (Fin (i+1))) Finset.univ) (fun a _ => hl a) 
      
  subst t'
  have hr (a) := congrArg (fun z : D (i+j+1) => z.weights (right i j a)) h
  simp only [join_right] at hr
  change (eval s w).val.val.2 t u = (eval s w').val.val.2 t u'
  by_cases ht : t.val = 1
  · have hu : u = u' := StdSimplex.ext (Finsupp.ext fun a =>
      mul_left_cancel₀ (by rw [ht]; exact one_ne_zero) (hl a))
    rw [hu,show t = 1 from Subtype.ext ht,traceOne,traceOne]
  have hw : w = w' := StdSimplex.ext (Finsupp.ext fun a =>
    mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ht)) (hr a))
  subst w'
  by_cases hz : t.val = 0
  · rw [show t = 0 from Subtype.ext hz,traceZero,traceZero]
  rw [show u = u' from StdSimplex.ext (Finsupp.ext fun a => mul_left_cancel₀ hz (hl a))]

def descend (s : S (Family R b) j) : S Y (i+j+1) :=
  (simplexEquiv (TopCat.of Y) _).symm ((quotientMap i j).lift (traceMap s) (factors s))

lemma descend_eval (s : S (Family R b) j) (u : D i) (w : D j) (t : I) :
    eval (descend s) (join u w t) = (eval s w).val.val.2 t u := by
  unfold descend eval
  rw [Equiv.apply_symm_apply]
  exact DFunLike.congr_fun ((quotientMap i j).lift_comp (traceMap s) (factors s)) (u,w,t)

lemma mapped_eval {X : Type} [TopologicalSpace X] (f : C(X,P)) (s : S X j) (w : D j) :
    eval (mapped f s) w = f (eval s w) := by
  unfold mapped eval
  rw [Equiv.apply_symm_apply]; rfl

def encode (s : S (Family R b) j) : over R b j := by
  refine ⟨⟨mapped (start R b) s,descend s,fun w => ?_⟩,?_⟩
  · rw [← atZero (base i),descend_eval,traceZero,mapped_eval]
  · apply (simplexEquiv (TopCat.of Y) _).injective
    ext u
    change eval (pull (left i j) (descend s)) u = eval b u
    rw [eval_pull,← atOne u (base j),descend_eval,traceOne]

def decodeMap (x : over R b j) : C(D j,Family R b) := by
  let p : C((D j × I) × D i,Y) := (eval x.val.θ).comp
    ((quotient i j).comp ⟨fun z => (z.2,z.1),by fun_prop⟩)
  refine ⟨fun w => ⟨⟨(eval x.val.τ w,p.curry.curry w),?_⟩,?_⟩,
    ?_⟩
  · ext u
    change eval x.val.θ (join u w 0) = R (eval x.val.τ w)
    rw [atZero,x.val.back]
  · change p.curry.curry w 1 = eval b
    ext u
    change eval x.val.θ (join u w 1) = eval b u
    rw [atOne,← eval_pull]
    exact congrArg (fun s : S Y i => eval s u) x.property
  · exact (((eval x.val.τ).continuous.prodMk p.curry.curry.continuous).subtype_mk _).subtype_mk _

def decode (x : over R b j) : S (Family R b) j :=
  (simplexEquiv (TopCat.of (Family R b)) j).symm (decodeMap x)

lemma decode_eval (x : over R b j) : eval (decode x) = decodeMap x :=
  Equiv.apply_symm_apply _ _

lemma join_ext {s t : S Y (i+j+1)}
    (h : ∀ u : D i, ∀ w : D j, ∀ r : I, eval s (join u w r) = eval t (join u w r)) :
    s = t := by
  apply (simplexEquiv (TopCat.of Y) _).injective
  ext z
  obtain ⟨⟨u,w,r⟩,rfl⟩ := (quotientMap i j).surjective z
  exact h u w r

def packing (R : C(P,Y)) (b : S Y i) : S (Family R b) j ≃ over R b j where
  toFun := encode
  invFun := decode
  left_inv s := by
    apply (simplexEquiv (TopCat.of (Family R b)) _).injective
    apply ContinuousMap.ext
    intro w
    change eval (decode _) w = eval s w
    rw [decode_eval]
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun t =>
      ContinuousMap.ext fun u => descend_eval s u w t)))
    exact mapped_eval (start R b) s w
  right_inv x := by
    apply Subtype.ext
    apply Simplex.ext
    · apply (simplexEquiv (TopCat.of P) _).injective
      ext w
      change eval (mapped (start R b) (decode x)) w = eval x.val.τ w
      rw [mapped_eval,decode_eval]; rfl
    · apply join_ext (i := i) (j := j)
      intro u w t
      change eval (descend (decode x)) _ = _
      rw [descend_eval,decode_eval]; rfl

lemma delV_join (a : Fin (j+2)) (u : D i) (w : D j) (t : I) :
    StdSimplex.map (delV i a) (join u w t) = join u (StdSimplex.map a.succAbove w) t := by
  have l : delV i a ∘ left i j = left i (j+1) := by
    funext x; apply Fin.ext; simp only [Function.comp_apply,delV,skipVertex,left]; split <;> omega
  have r : delV i a ∘ right i j = right i (j+1) ∘ a.succAbove := by
    funext x; apply Fin.ext
    simp only [Function.comp_apply,delV,skipVertex,right,Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
    split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega
  unfold join
  rw [(StdSimplex.isAffineMap_map ℝ _).map_convexCombPair,← StdSimplex.map_comp,
    ← StdSimplex.map_comp,l,r,StdSimplex.map_comp]

lemma delH_join (a : Fin (i+2)) (u : D i) (w : D j) (t : I) :
    StdSimplex.map (delH j a) (join u w t) = join (StdSimplex.map a.succAbove u) w t := by
  have l : delH j a ∘ left i j = left (i+1) j ∘ a.succAbove := by
    funext x; apply Fin.ext
    simp only [Function.comp_apply,delH,skipVertex,left,Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
    split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ]
  have r : delH j a ∘ right i j = right (i+1) j := by
    funext x; apply Fin.ext; simp only [Function.comp_apply,delH,skipVertex,right]; split <;> omega
  unfold join
  rw [(StdSimplex.isAffineMap_map ℝ _).map_convexCombPair,← StdSimplex.map_comp,
    ← StdSimplex.map_comp,l,r,StdSimplex.map_comp]

def encoding (R : C(P,Y)) : Encoding R where
  pack := packing R
  tau _ _ := rfl
  path _ s := descend_eval s
  vert {i j} b s a := by
    apply Simplex.ext
    · rfl
    apply join_ext (i := i) (j := j)
    intro u w t
    change eval (pull (delV i a) (descend s)) _ = eval (descend (face a s)) _
    rw [eval_pull,delV_join,descend_eval,descend_eval]; rfl
  horiz {i j} b s a := by
    apply Simplex.ext
    · rfl
    apply join_ext (i := i) (j := j)
    intro u w t
    change eval (pull (delH j a) (descend s)) _ = eval (descend (mapped (reindex R b a) s)) _
    rw [eval_pull,delH_join,descend_eval,descend_eval,mapped_eval]; rfl

variable (E : Encoding R) (B : Set P)
lemma insert_single (b : S Y i) (s : S (Family R b) j) :
    insert E B b j (Finsupp.single s 1) = gen B (E.pack b s).val := by
  rw [insert,extend_single,one_smul]

lemma expand {X : Type} [TopologicalSpace X] (z : ZChain X j) :
    z = ∑ s ∈ z.support, z s • Finsupp.single s (1 : ℤ) := by
  simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
  exact (Finsupp.sum_single z).symm

lemma span (x : J R B i j) :
    ∃ (T : Finset (S Y i)) (z : ∀ b : S Y i, ZChain (Family R b) j),
      x = ∑ b ∈ T, insert E B b j (z b) := by
  let g (s : Kept R B i j) := s.val.σ
  let T := x.support.image g
  have hs (b : S Y i) :
      (∑ s ∈ x.support with g s = b, x s • gen B s.val) ∈ (insert E B b j).range := by
    apply AddSubgroup.sum_mem
    intro s h
    let y : over R b j := ⟨s.val,(Finset.mem_filter.mp h).2⟩
    refine ⟨x s • Finsupp.single ((E.pack b).symm y) 1,?_⟩
    rw [map_zsmul,insert_single,Equiv.apply_symm_apply]
  choose z hz using (show ∀ b : S Y i, ∃ z, insert E B b j z =
      ∑ s ∈ x.support with g s = b, x s • gen B s.val from hs)
  refine ⟨T,z,?_⟩
  simp only [hz]
  rw [Finset.sum_fiberwise_of_maps_to (g := g) (t := T) (s := x.support)
    (fun s h => Finset.mem_image_of_mem g h)]
  exact expansion R B x

lemma inside_pack (s : S (Family R b) j) :
    inside B (E.pack b s).val.τ ↔ inside (start R b ⁻¹' B) s := by
  rw [E.tau]
  unfold inside
  apply forall_congr'; intro w
  rw [mapped_eval]; rfl

lemma insert_zero (z : ZChain (Family R b) j) (h : supported (start R b ⁻¹' B) z) :
    insert E B b j z = 0 := by
  rw [expand z,map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_zsmul,insert_single,gen_zero R B _ ((inside_pack E B s).mpr (h s hs)),smul_zero]

lemma coeff_other (k : Kept R B i j) (h : k.val.σ ≠ b) (z : ZChain (Family R b) j) :
    insert E B b j z k = 0 := by
  rw [expand z,map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s _
  rw [map_zsmul,insert_single,Finsupp.smul_apply]
  suffices gen B (E.pack b s).val k = 0 by rw [this,smul_zero]
  unfold gen
  split
  · rfl
  · rename_i hn
    have ne : (⟨(E.pack b s).val,hn⟩ : Kept R B i j) ≠ k := by
      rintro rfl
      exact h (E.pack b s).property
    simp [ne]

lemma coeff_same (s : S (Family R b) j) (hs : ¬inside B (E.pack b s).val.τ)
    (z : ZChain (Family R b) j) :
    insert E B b j z ⟨(E.pack b s).val,hs⟩ = z s := by
  let k : Kept R B i j := ⟨(E.pack b s).val,hs⟩
  conv_lhs => rw [expand z,map_sum,Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single s]
  · rw [map_zsmul,insert_single,Finsupp.smul_apply]
    change z s • gen B k.val k = z s
    rw [gen_kept R B k,Finsupp.single_eq_same,smul_eq_mul,mul_one]
  · intro a _ ha
    rw [map_zsmul,insert_single,Finsupp.smul_apply]
    suffices gen B (E.pack b a).val k = 0 by rw [this,smul_zero]
    unfold gen
    split
    · rfl
    · rename_i hn
      have ne : (⟨(E.pack b a).val,hn⟩ : Kept R B i j) ≠ k := by
        intro e
        exact ha ((E.pack b).injective (Subtype.ext (congrArg (fun x : Kept R B i j => x.val) e)))
      simp [ne]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

lemma independent (T : Finset (S Y i)) (z : ∀ b : S Y i, ZChain (Family R b) j) :
    (∑ b ∈ T, insert E B b j (z b)) = 0 ↔ ∀ b ∈ T, supported (start R b ⁻¹' B) (z b) := by
  refine ⟨?_,fun h => Finset.sum_eq_zero fun b hb => insert_zero E B _ (h b hb)⟩
  intro he b hb s hs
  by_contra hn
  have h := mt (inside_pack E B s).mp hn
  let k : Kept R B i j := ⟨(E.pack b s).val,h⟩
  have e := congrArg (fun x : J R B i j => x k) he
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem b hb] at e
  · exact Finsupp.mem_support_iff.mp hs ((coeff_same E B s h (z b)).symm.trans e)
  · intro a _ ha
    exact coeff_other E B k (fun eq => ha (eq.symm.trans (E.pack b s).property)) _

lemma push_single {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
    (f : C(X,W)) (s : S X j) :
    push f j (Finsupp.single s 1) = Finsupp.single (mapped f s) 1 :=
  P202.SingularChains.chainMap_single ℤ ℤ (TopCat.ofHom f) _ _ _

lemma vertical (b : S Y i) (z : ZChain (Family R b) (j+1)) :
    v R B i j (insert E B b _ z) = (-1 : ℤ)^i • insert E B b j (bd _ j z) := by
  rw [expand z,map_sum,map_sum,map_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have H : bd _ j (Finsupp.single s 1) =
      ∑ a : Fin (j+2), (-1 : ℤ)^a.val • Finsupp.single (face a s) 1 :=
    P202.SingularChains.boundary_single ℤ ℤ _ _ _ _
  simp only [map_zsmul,insert_single,v_gen,E.vert,H,map_sum]
  exact smul_comm _ _ _

lemma horizontal (b : S Y (i+1)) (z : ZChain (Family R b) j) :
    h R B i j (insert E B b j z) =
      ∑ a : Fin (i+2), (-1 : ℤ)^a.val • insert E B (face a b) j (push (reindex R b a) j z) := by
  rw [expand z]
  simp only [map_sum,map_zsmul,insert_single,h_gen,E.horiz,push_single,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma augmentation (b : S Y 0) (z : ZChain (Family R b) j) :
    supported B (ε R B j (insert E B b j z) - push (start R b) j z) := by
  apply supported_of_coeff
  intro t ht
  rw [expand z]
  simp only [map_sum,map_zsmul,insert_single,coeff_gen R B t ht,E.tau,push_single]

theorem laws : Laws E B where
  single := insert_single E B
  span := span E B
  independent := independent E B
  vertical := vertical E B
  horizontal := horizontal E B
  augmentation := augmentation E B

theorem present {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (R : C(P,Y)) :
    (∀ i j, Topology.IsQuotientMap (fun p : D i × D j × I => join p.1 p.2.1 p.2.2)) ∧
      ∃ E : Encoding R, ∀ B, Laws E B :=
  ⟨quotientMap,encoding R,laws (encoding R)⟩

end IndexGeometry.TOP08.SerreJoin.Families
