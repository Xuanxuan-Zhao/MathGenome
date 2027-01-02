import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DirectImageTubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DirectImageProducts

noncomputable section
open scoped Manifold ContDiff RealInnerProductSpace
open IndexGeometry.GEO12 Topology Set
namespace IndexGeometry.TOP05.DirectImageProducts
open IndexNormalSpec DirectImageSpec DirectImageTubes ThomIsoSpec
set_option maxHeartbeats 900000
variable {M : Manifold} {n r : ℕ} {i : M → V n}

def cut (n r : ℕ) : V (n+r) ≃L[ℝ] V n × V r := EuclideanSpace.finAddEquivProd

@[simp] lemma cut_append (x : V n) (y : V r) : cut n r (append x y) = (x,y) := by
  apply Prod.ext
  · ext j
    change Fin.append _ _ (Fin.castAdd r j) = _
    simp
  · ext j
    change Fin.append _ _ (Fin.natAdd n j) = _
    simp

lemma glue (w : V (n+r)) : append (cut n r w).1 (cut n r w).2 = w :=
  (cut n r).injective (cut_append _ _)

def incl (n r : ℕ) : V n →L[ℝ] V (n+r) :=
  (cut n r).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

def first (n r : ℕ) : V (n+r) →L[ℝ] V n :=
  (ContinuousLinearMap.fst ℝ _ _).comp (cut n r).toContinuousLinearMap

lemma incl_eq (x : V n) : incl n r x = append x (0 : V r) :=
  (cut n r).symm_apply_eq.mpr (cut_append _ _).symm

@[simp] lemma first_incl (x : V n) : first n r (incl n r x) = x :=
  congrArg Prod.fst ((cut n r).apply_symm_apply (x,0))

lemma incl_inj : Function.Injective (incl n r) := Function.LeftInverse.injective
  (show Function.LeftInverse (first n r) (incl n r) from first_incl)

lemma stab_eq : stabilize r i = incl n r ∘ i := funext fun _ => (incl_eq _).symm

lemma D_stab (hi : Embedded i) (x : M) (v : Tangent M x) :
    D (stabilize r i) x v = incl n r (D i x v) := by
  rw [stab_eq]
  exact IndexNormal.derivPost (hi.1 x) _ _

theorem stabilized : DirectImageProductsSpec.stabilized := by
  intro M n i hi r
  refine ⟨?_,fun x a b h => hi.2.1 x (incl_inj (r := r) ?_),?_⟩
  · rw [stab_eq]
    exact (incl n r).contDiff.contMDiff.comp hi.1
  · simpa only [D_stab hi] using h
  · rw [stab_eq]
    exact (IsEmbedding.of_comp (incl n r).continuous (first n r).continuous
      (by rw [show first n r ∘ incl n r = id from funext first_incl]; exact IsEmbedding.id)).comp hi.2.2

def doubleIncl (n r : ℕ) := (incl n r).prodMap (incl n r)

lemma di_stab (hi : Embedded i) : di (stabilize r i) = doubleIncl n r ∘ di i := by
  funext z
  exact Prod.ext (incl_eq _).symm (D_stab hi _ _)

lemma DD_stab (hi : Embedded i) (z : TM M) (v : TangentSpace M.model.tangent z) :
    DD (stabilize r i) z v = doubleIncl n r (DD i z v) := by
  unfold DD
  rw [di_stab hi]
  exact IndexNormal.derivPost (IndexNormal.smooth_di hi z) _ _

lemma tan_stab (hi : Embedded i) (x : M) (w : V (n+r)) :
    w ∈ tan (stabilize r i) x ↔ ∃ u ∈ tan i x, incl n r u = w := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,⟨v,rfl⟩,(D_stab hi x v).symm⟩
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨v,D_stab hi x v⟩

variable {C : TM M → EndV n}
def extend (r : ℕ) (C : TM M → EndV n) (z : TM M) :=
  (incl n r).comp ((C z).comp (first n r))

lemma split_stab (hi : Embedded i) (hC : Splitting i C) :
    Splitting (stabilize r i) (extend r C) := by
  refine ⟨fun z => contMDiffAt_const.clm_comp ((hC.1 z).clm_comp contMDiffAt_const),?_⟩
  intro z a b
  rw [tan_stab hi,tan_stab hi]
  constructor
  · rintro ⟨v,e⟩
    rw [DD_stab hi] at e
    change (incl n r (DD i z v).1,incl n r (DD i z v).2) = (a,b) at e
    obtain ⟨ha,hb⟩ := Prod.mk.inj e
    subst a b
    have h := (hC.2 z (DD i z v).1 (DD i z v).2).mp ⟨v,rfl⟩
    exact ⟨⟨_,h.1,rfl⟩,⟨_,h.2,by simp [extend]⟩⟩
  · rintro ⟨⟨u,hu,rfl⟩,⟨w,hw,he⟩⟩
    simp only [extend,ContinuousLinearMap.comp_apply,first_incl] at he
    have hb : incl n r (w + C z u) = b := by rw [map_add,he,sub_add_cancel]
    obtain ⟨v,hv⟩ := (hC.2 z u (w + C z u)).mpr ⟨hu,by simpa⟩
    exact ⟨v,by rw [DD_stab hi,hv]; exact Prod.ext rfl hb⟩

lemma append_map (x : V n) (y : V r) : append x y = (cut n r).symm (x,y) :=
  (cut n r).eq_symm_apply.mpr (cut_append _ _)

lemma perp_append (hi : Embedded i) (x : M) (a : V n) (b : V r) :
    append a b ∈ perp (stabilize r i) x ↔ a ∈ perp i x := by
  rw [perp,perp,Submodule.mem_orthogonal,Submodule.mem_orthogonal]
  have e (v : V n) : ⟪incl n r v,append a b⟫ = ⟪v,a⟫ := by
    rw [incl_eq,PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_add]
    simp [append]
  constructor
  · intro h v hv
    rw [← e]
    exact h _ ((tan_stab hi _ _).mpr ⟨_,hv,rfl⟩)
  · intro h w hw
    obtain ⟨v,hv,rfl⟩ := (tan_stab hi _ _).mp hw
    exact (e v).trans (h v hv)

lemma perp_proj (hi : Embedded i) (x : M) (a : V n) (b : V r) :
    (perp (stabilize r i) x).starProjection (append a b) =
      append ((perp i x).starProjection a) b := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact (perp_append hi _ _ _).mpr (Submodule.starProjection_apply_mem _ _)
  · rw [perp,Submodule.orthogonal_orthogonal,tan_stab hi]
    refine ⟨a - (perp i x).starProjection a,?_,?_⟩
    · simpa only [perp,Submodule.orthogonal_orthogonal] using
        (Submodule.sub_starProjection_mem_orthogonal (K := perp i x) a)
    · rw [incl_eq,append_map,append_map,append_map,← map_sub]
      simp

def unpackBlocks (n r : ℕ) : Ambient (n+r) ≃L[ℝ] Ambient n × Ambient r :=
  ((cut n r).prodCongr (cut n r)).trans (.prodProdProdComm ℝ _ _ _ _)

@[simp] lemma unpack_blocks (a : Ambient n) (b : Ambient r) :
    unpackBlocks n r (blocks a b) = (a,b) := by
  change (((cut n r (append a.1 b.1)).1,(cut n r (append a.2 b.2)).1),
    ((cut n r (append a.1 b.1)).2,(cut n r (append a.2 b.2)).2)) = _
  simp

lemma blocks_eq (a : Ambient n) (b : Ambient r) :
    blocks a b = (unpackBlocks n r).symm (a,b) :=
  (unpackBlocks n r).eq_symm_apply.mpr (unpack_blocks _ _)

def cutC (n r : ℕ) : CV (n+r) ≃ₗ[ℂ] CV n × CV r where
  toFun v := (fun j => v (Fin.castAdd r j),fun j => v (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv v := by funext j; cases j using Fin.addCases <;> simp
  right_inv p := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma split_join (u : CV n) (v : CV r) :
    splitC (n+r) ((cutC n r).symm (u,v)) = blocks (splitC n u) (splitC r v) := by
  ext j <;> cases j using Fin.addCases <;> simp [splitC,cutC,blocks,append]

section
variable {X : Type} [TopologicalSpace X] {a : C(X,M)} (R : Realization i a)
abbrev added (X : Type) [TopologicalSpace X] (r : ℕ) := PlaneBundle.trivial ℂ X r
open PencilSpec Transport

def sumEmbedding (r : ℕ) : Pencil.Embedding (R.bundle.sum (added X r)) (n+r) where
  i x := (cutC n r).symm.toLinearMap.comp
    (((R.embedding.i x).prodMap LinearMap.id).comp
      (coords R.bundle (added X r) x).symm.toLinearMap)
  r x := (coords R.bundle (added X r) x).toLinearMap.comp
    (((R.embedding.r x).prodMap LinearMap.id).comp (cutC n r).toLinearMap)
  left x v := by
    let e := PencilSpec.coords R.bundle (added X r) x
    let u := e.symm v
    change e (R.embedding.r x (cutC n r ((cutC n r).symm (R.embedding.i x u.1,u.2))).1,
      (cutC n r ((cutC n r).symm (R.embedding.i x u.1,u.2))).2) = v
    rw [LinearEquiv.apply_symm_apply,R.embedding.left,Prod.mk.eta]
    exact e.apply_symm_apply _
  ci := by
    let F := R.bundle.sum (added X r)
    have h := Pencil.unpairCont R.bundle (added X r) F.proj (proj_cont F) F.vector (taut F)
    exact (cutC n r).symm.toContinuousLinearEquiv.continuous.comp
      ((R.embedding.ci.comp h.1).prodMk ((BundleGroup.trivialGood r _ (proj_cont F) _).mp h.2))
  cr := by
    have h := (cutC n r).toContinuousLinearEquiv.continuous.comp
      (continuous_snd (X := X))
    apply (Pencil.pairCont R.bundle (added X r) Prod.fst continuous_fst _ _).mpr
    exact ⟨put_cont R.embedding continuous_fst h.fst,
      (BundleGroup.trivialGood r _ continuous_fst _).mpr h.snd⟩

def sumRealization (hi : Embedded i) (r : ℕ) : Realization (stabilize r i) a where
  bundle := R.bundle.sum (added X r)
  embedding := sumEmbedding R r
  realizes := by
    intro x v
    obtain ⟨⟨u,w⟩,rfl⟩ := (cutC n r).symm.surjective v
    apply (splitC (n+r)).injective
    let e := PencilSpec.coords R.bundle (added X r) x
    let q := cutC n r ((cutC n r).symm (u,w))
    let y := (R.embedding.r x q.1,q.2)
    change splitC _ ((cutC n r).symm (R.embedding.i x (e.symm (e y)).1,(e.symm (e y)).2)) = _
    rw [e.symm_apply_apply y]
    simp only [y,q,LinearEquiv.apply_symm_apply,R.realizes,split_join,complexify_split,blocks,perp_proj hi]
end

def position (i : M → V n) (C : TM M → EndV n) (z : TM M) (p : Ambient n) :=
  di i z + (p.1,p.2 + correction i C z p.1)

lemma position_blocks (hi : Embedded i) (C : TM M → EndV n) (z : TM M)
    (p : Ambient n) (q : Ambient r) :
    position (stabilize r i) (extend r C) z (blocks p q) = blocks (position i C z p) q := by
  have e : first n r (append p.1 q.1) = p.1 := congrArg Prod.fst (cut_append _ _)
  have h : correction (stabilize r i) (extend r C) z (append p.1 q.1) =
      append (correction i C z p.1) (0 : V r) := by
    unfold correction extend
    simp only [ContinuousLinearMap.comp_apply,e,incl_eq,perp_proj hi]
  have d : di (stabilize r i) z = blocks (di i z) (0 : Ambient r) := by
    rw [di_stab hi]
    exact Prod.ext (incl_eq _) (incl_eq _)
  unfold position
  rw [d]
  simp only [blocks,h,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero]
  apply Prod.ext <;> simp [append_map,← map_add]

def allowed (i : M → V n) (z : TM M) (p : Ambient n) :=
  p.1 ∈ perp i z.1 ∧ p.2 ∈ perp i z.1

lemma allowed_blocks (hi : Embedded i) (z : TM M) (p : Ambient n) (q : Ambient r) :
    allowed (stabilize r i) z (blocks p q) ↔ allowed i z p := by
  simp only [allowed,blocks,perp_append hi]

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (L : Ambient n ≃L[ℝ] Y) {ε : ℝ} (hε : 0 < ε)

def gauge (i : M → V n) (L : Ambient n ≃L[ℝ] Y) {ε : ℝ} (hε : 0 < ε) :
    Gauge (TotalN i) where
  r p := ‖L p.val.2‖ / ε
  cont := (L.continuous.comp continuous_subtype_val.snd).norm.div_const _
  nn _ := div_nonneg (norm_nonneg _) hε.le
  hom t ht p := by
    change ‖L (t • p.val.2)‖ / ε = _
    rw [map_smul,norm_smul,Real.norm_of_nonneg ht,mul_div_assoc]

lemma gauge_lt_iff (p : TotalN i) : (gauge i L hε).r p < 1 ↔ ‖L p.val.2‖ < ε := by
  change ‖L p.val.2‖ / ε < 1 ↔ _
  rw [div_lt_iff₀ hε,one_mul]

variable {hc : Closed M} {hi : Embedded i} {R : Realization i (diskFoot hc hi)}
  {g : R.bundle.Metric} (A : Data (diskPair hc hi) R.bundle g)

def diskParam : Inside (relative A) ≃ₜ (gauge i L hε).Ball :=
  (normalHomeo A).trans (Gauge.homeo (hermGauge R g) (gauge i L hε))

lemma raw_proj (u : Inside (relative A)) :
    R.bundle.proj u.val.val = diskIncl hc hi (rawTube A (gauge i L hε) u).val.1 := by
  obtain ⟨z,v,h⟩ := exists_point A u
  rw [raw_base,read_point A u z v h,h]
  rfl

def sliceLaw (T : Tube i C) (L : Ambient n ≃L[ℝ] Y) (ε : ℝ) :=
  ∀ z w, w ∈ slice T z ↔ ∃ p : Ambient n, allowed i z p ∧ ‖L p‖ < ε ∧ position i C z p = w

lemma param_slices (hC : Splitting i C)
    (ht : IsOpenEmbedding (place C ∘ rawTube A (gauge i L hε))) :
    sliceLaw (makeTube A (gauge i L hε) hC ht) L ε := by
  intro z w
  constructor
  · rintro ⟨u,hu,rfl⟩
    change Inside (relative A) at u
    change R.bundle.proj u.val.val = diskIncl hc hi z at hu
    rw [raw_proj L hε A] at hu
    have hz := (diskIncl_open hc hi).injective hu
    subst z
    let p := diskParam L hε A u
    exact ⟨p.val.val.2,p.val.property,(gauge_lt_iff L hε p.val).mp p.property,rfl⟩
  · rintro ⟨p,hp,he,rfl⟩
    let v : TotalN i := ⟨(z,p),hp⟩
    obtain ⟨u,hu⟩ := (diskParam L hε A).surjective ⟨v,(gauge_lt_iff L hε v).mpr he⟩
    have e : rawTube A (gauge i L hε) u = v := congrArg Subtype.val hu
    refine ⟨u,?_,?_⟩
    · change R.bundle.proj u.val.val = diskIncl hc hi z
      rw [raw_proj L hε A,e]
    · change place C (rawTube A (gauge i L hε) u) = _
      rw [e]
      rfl
end

lemma radius_stab (hi : Embedded i) (r : ℕ) :
    radius (stabilize r i) = radius i := by
  funext z
  change ‖D (stabilize r i) z.1 z.2‖ = ‖D i z.1 z.2‖
  rw [D_stab hi,incl_eq,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_add]
  simp [append]

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {hc : Closed M} {hi : Embedded i}

/-- The disk presentation can use any realization, in particular the bundle sum. -/
theorem tubeWithSlices (R : Realization i (diskFoot hc hi)) (hC : Splitting i C)
    (L : Ambient n ≃L[ℝ] Y) {ε ρ : ℝ} (hε : 0 < ε)
    (ht : IsOpenEmbedding (fun p : BaseDomain i ρ => baseAdd i p.val))
    (bound : ∀ p, ‖L p‖ < ε → ‖p‖ < ρ) :
    ∃ T : Tube i C, sliceLaw T L ε ∧ DiskBase T := by
  let F := R.bundle
  let : T2Space (diskPair hc hi).space := (diskPair hc hi).haus
  let : CompactSpace (diskPair hc hi).space := (diskPair hc hi).compact
  obtain ⟨_,g,_⟩ := Complement.compact F
  obtain ⟨c,t,b,⟨m⟩,_⟩ := Koszul.bundle F g
  let A : Data (diskPair hc hi) F g := ⟨c,t,b,m⟩
  have ho : IsOpenEmbedding (place C ∘ rawTube A (gauge i L hε)) := by
    apply place_open hc hi hC ht (raw_open _ _)
    intro u
    let p := diskParam L hε A u
    exact (norm_fst_le p.val.val.2).trans_lt
      (bound _ ((gauge_lt_iff L hε p.val).mp p.property))
  exact ⟨_,param_slices L hε A hC ho,makeTube_disk _ _ _ ho⟩

lemma thin_of_slices {T : Tube i C} {L : Ambient n ≃L[ℝ] Y} {ε δ : ℝ}
    (h : sliceLaw T L ε) (bound : ∀ p, ‖L p‖ < ε → ‖p‖ < δ)
    {K : Set (TM M)} {U : Set (Ambient n)}
    (hd : ∀ z ∈ K, ∀ p : NN i z.1, ‖p‖ < δ → coords i C z p ∈ U) : Thin T K U := by
  rintro u ⟨z,hz,he⟩
  obtain ⟨p,hp,hb,hw⟩ := (h z (T.k u)).mp ⟨u,he.symm,rfl⟩
  rw [← hw]
  exact hd z hz (⟨_,hp.1⟩,⟨_,hp.2⟩) (bound p hb)
end

abbrev same (n : ℕ) := ContinuousLinearEquiv.refl ℝ (Ambient n)

lemma product_slices (hi : Embedded i) {T : Tube i C}
    {T' : Tube (stabilize r i) (extend r C)} {ε : ℝ}
    (h : sliceLaw T (same n) ε) (h' : sliceLaw T' (unpackBlocks n r) ε) (z : TM M) :
    slice T' z = Set.image2 blocks (slice T z) (Metric.ball (0 : Ambient r) ε) := by
  ext w
  rw [h' z w]
  constructor
  · rintro ⟨p,hp,hb,rfl⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := (unpackBlocks n r).symm.surjective p
    rw [← blocks_eq] at hp hb ⊢
    rw [unpack_blocks,Prod.norm_def,max_lt_iff] at hb
    exact ⟨_,(h z _).mpr ⟨x,(allowed_blocks hi z x y).mp hp,hb.1,rfl⟩,
      y,by simpa only [Metric.mem_ball,dist_zero_right] using hb.2,(position_blocks hi C z x y).symm⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨p,hp,hb,rfl⟩ := (h z x).mp hx
    refine ⟨blocks p y,(allowed_blocks hi z p y).mpr hp,?_,position_blocks hi C z p y⟩
    rw [unpack_blocks,Prod.norm_def,max_lt_iff]
    exact ⟨hb,by simpa only [Metric.mem_ball,dist_zero_right] using hy⟩

theorem products : DirectImageProductsSpec.products := by
  intro M n i hc hi r K hK U hU hKU
  have hs := stabilized i hi r
  obtain ⟨C,hC⟩ := IndexNormal.splittingExists i hc hi
  have hC' := split_stab (r := r) hi hC
  obtain ⟨a,ha,ha'⟩ := baseTube hc hi
  obtain ⟨b,hb,hb'⟩ := baseTube hc hs
  obtain ⟨δ,hδ,hd⟩ := thin_coords hs hC' hK hU hKU
  let L := unpackBlocks n r
  obtain ⟨d,hpos,hd'⟩ := Metric.continuousAt_iff.mp
    (L.symm.continuous.continuousAt (x := 0)) (min b δ) (lt_min hb hδ)
  let ε := min a d
  have he : 0 < ε := lt_min ha hpos
  have bound (p : Ambient (n+r)) (hp : ‖L p‖ < ε) : ‖p‖ < min b δ := by
    have h := hd' (x := L p) (by rw [dist_zero_right]; exact hp.trans_le (min_le_right _ _))
    simpa only [map_zero,ContinuousLinearEquiv.symm_apply_apply,dist_zero_right] using h
  let R := realize hi (diskFoot hc hi)
  let R' := sumRealization (realize hi (diskFoot hc hs)) hi r
  obtain ⟨T,hT,_⟩ := tubeWithSlices R hC (same n) he (ha' a le_rfl)
    (fun _ h => h.trans_le (min_le_left _ _))
  obtain ⟨T',hT',_⟩ := tubeWithSlices R' hC' L he (hb' b le_rfl)
    (fun p h => (bound p h).trans_le (min_le_left _ _))
  exact ⟨C,extend r C,T,T',ε,hC,hC',he,
    thin_of_slices hT' (fun p h => (bound p h).trans_le (min_le_right _ _)) hd,
    product_slices hi hT hT'⟩

lemma over_base (T : Tube i C) (u : Inside (relative T.A)) :
    ∃ z, T.E.proj u.val.val = T.j z := by
  have h : T.E.proj u.val.val ∈ range T.j := by
    rw [T.image]
    exact fun h => u.property (.inr h)
  exact ⟨_,h.choose_spec.symm⟩

/-- Product coordinates on the interiors for any tubes satisfying the slice identity. -/
theorem productDiskParam {C' : TM M → EndV (n+r)} (T : Tube i C)
    (T' : Tube (stabilize r i) C') (ε : ℝ)
    (hs : ∀ z, slice T' z = Set.image2 blocks (slice T z) (Metric.ball (0 : Ambient r) ε)) :
    ∃ e : (Inside (relative T.A) × Metric.ball (0 : Ambient r) ε) ≃ₜ Inside (relative T'.A),
      (∀ u y, T'.k (e (u,y)) = blocks (T.k u) y.val) ∧
      ∀ z u y, T.E.proj u.val.val = T.j z →
        T'.E.proj (e (u,y)).val.val = T'.j z := by
  let f : Inside (relative T.A) × Metric.ball (0 : Ambient r) ε → Ambient (n+r) :=
    fun p => blocks (T.k p.1) p.2.val
  have hf : IsEmbedding f := by
    have he : f = (unpackBlocks n r).symm ∘ Prod.map T.k Subtype.val :=
      funext fun _ => blocks_eq _ _
    rw [he]
    exact (unpackBlocks n r).symm.toHomeomorph.isEmbedding.comp
      (T.tube.isEmbedding.prodMap IsEmbedding.subtypeVal)
  have mem (z : TM M) (u : Inside (relative T.A)) (y : Metric.ball (0 : Ambient r) ε)
      (h : T.E.proj u.val.val = T.j z) : f (u,y) ∈ slice T' z := by
    rw [hs]
    exact ⟨_,⟨u,h,rfl⟩,_,y.property,rfl⟩
  have hr : range f = range T'.k := by
    ext w
    constructor
    · rintro ⟨⟨u,y⟩,rfl⟩
      obtain ⟨z,h⟩ := over_base T u
      obtain ⟨v,_,hv⟩ := mem z u y h
      exact ⟨v,hv⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨z,h⟩ := over_base T' v
      have h' : T'.k v ∈ slice T' z := ⟨v,h,rfl⟩
      rw [hs] at h'
      obtain ⟨_,⟨u,_,rfl⟩,y,hy,he⟩ := h'
      exact ⟨(u,⟨y,hy⟩),he⟩
  let d := T'.tube.isEmbedding.toHomeomorph
  let e := (hf.toHomeomorph.trans (Homeomorph.setCongr hr)).trans d.symm
  have he (u y) : T'.k (e (u,y)) = f (u,y) :=
    congrArg Subtype.val (d.apply_symm_apply (Homeomorph.setCongr hr (hf.toHomeomorph (u,y))))
  refine ⟨e,he,?_⟩
  intro z u y hu
  obtain ⟨v,hv,hw⟩ := mem z u y hu
  rw [T'.tube.injective ((he u y).trans hw.symm)]
  exact hv

end IndexGeometry.TOP05.DirectImageProducts
