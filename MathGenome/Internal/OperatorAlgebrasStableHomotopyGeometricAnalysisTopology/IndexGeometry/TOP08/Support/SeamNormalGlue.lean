import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamNormalGlue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamLeftMatrix
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SeamRightMatrix
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport

noncomputable section
open JointTopology unitInterval SmoothManifolds.CollarData Set
open scoped ContinuousMap Manifold ContDiff
namespace IndexGeometry.TOP08.SeamNormalGlue
open TOP05 GEO12 NormalSpec NormalMapSpec BordismSpec SeamSpec SeamFrames
open TOP05.CollarSpec TOP05.Collars
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {P M Y Z : Manifold} {a : Face M Y} {b : Face M Z}
  {c : CollarSpec.Collar Y} {d : CollarSpec.Collar Z}

lemma fixedOnOuterCollar (s : Stack a b c d) (q : Boundary Z) (hq : q.val ∈ outer b)
    (t : CollarTime) : s.shift (atTime d q t) = atTime d q t := by
  apply s.fixed
  rintro ⟨⟨x,r⟩,_,e⟩
  have eq : (b.incl x,r) = (q,t) := d.toHomeomorph.injective (Subtype.ext e)
  exact hq.2 ⟨x,congrArg Subtype.val (congrArg Prod.fst eq)⟩

lemma productEnds (s : Stack a b c d) (f : C(Y,P × I)) (g : C(Z,P × I))
    (F : C(s.W,P × I))
    (hf : ∀ x, F (s.i x) = ((f x).1,portion (f x).2))
    (hg : ∀ x, F (s.j (s.shift x)) = ((g x).1,last (g x).2))
    (uf : ProductEnd a c f id) (ug : ProductEnd b d g (fun t => 1-t)) :
    ProductEnd a c (F ∘ s.i) (fun t => t/3) ∧ ProductEnd b d (F ∘ s.j) (fun t => 1-t/3) := by
  obtain ⟨ε,he,le⟩ := uf
  obtain ⟨δ,hd,ri⟩ := ug
  refine ⟨⟨ε,he,?_⟩,⟨δ,hd,?_⟩⟩
  · intro q hq t ht
    obtain ⟨h,k⟩ := le q hq t ht
    simp only [Function.comp_apply,hf,portion,h,k,id_eq,and_self]
  · intro q hq t ht
    obtain ⟨h,k⟩ := ri q hq t ht
    have H := hg (atTime d q t)
    rw [fixedOnOuterCollar s q hq] at H
    have K := hg q.val
    rw [s.fixedOuter _ hq] at K
    simp only [Function.comp_apply,H,K,last,h,k,true_and]
    ring

def retractTime (t r : I) : I :=
  ⟨(1-t.val)*r.val + t.val * max 0 (2*r.val-1),by
    have h : max 0 (2*r.val-1) ≤ r.val := max_le r.property.1 (by linarith [r.property.2])
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) r.property.1)
        (mul_nonneg t.property.1 (le_max_left _ _))
    · nlinarith [mul_le_mul_of_nonneg_left h t.property.1,r.property.2]⟩

def band (b : Face M Z) (d : CollarSpec.Collar Z) : C(M × I,Z) :=
  ⟨fun p => marked b d (p.1,half p.2),
    (marked_open b d).continuous.comp (continuous_fst.prodMk (by unfold half; fun_prop))⟩

lemma bandInj : Function.Injective (band b d) := by
  rintro ⟨x,t⟩ ⟨y,r⟩ e
  have eq : (x,half t) = (y,half r) := (marked_open b d).injective e
  refine Prod.ext (show x = y from congrArg Prod.fst eq) (Subtype.ext ?_)
  have h : t.val/2 = r.val/2 := congrArg (fun p => p.2.val) eq
  change t.val = r.val
  linarith

def zone (b : Face M Z) (d : CollarSpec.Collar Z) :=
  marked b d '' {z | z.2.val < 1/2}

lemma zoneBand (y : Z) (hy : y ∈ zone b d) : ∃ (x : M) (r : I), r.val < (1:ℝ) ∧ band b d (x,r) = y := by
  obtain ⟨⟨x,t⟩,ht,rfl⟩ := hy
  change t.val < 1/2 at ht
  let r : I := ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
  have e : half r = t := Subtype.ext (show 2*t.val/2 = t.val by ring)
  exact ⟨x,r,show 2*t.val < 1 by linarith,congrArg (fun z => marked b d (x,z)) e⟩

lemma bandOutside (x : M) (r : I) (h : band b d (x,r) ∉ zone b d) : r = 1 := by
  have hn : ¬r.val/2 < 1/2 := fun h' => h ⟨(x,half r),h',rfl⟩
  exact Subtype.ext (show r.val = 1 by linarith [r.property.2])

lemma pathOnBand [CompactSpace M] :
    ∃ H : C(I × Z,Z), (∀ t x r, H (t,band b d (x,r)) = band b d (x,retractTime t r)) ∧
      ∀ t y, y ∉ zone b d → H (t,y) = y := by
  classical
  let j : I × (M × I) → I × Z := Prod.map id (band b d)
  have inj : Function.Injective j := Function.Injective.prodMap Function.injective_id bandInj
  let g : I × (M × I) → Z := fun p => band b d (p.2.1,retractTime p.1 p.2.2)
  let H := Function.extend j g Prod.snd
  have onBand (t : I) (x : M) (r : I) :
      H (t,band b d (x,r)) = band b d (x,retractTime t r) := inj.extend_apply g Prod.snd (t,x,r)
  have off (t : I) (y : Z) (hy : y ∉ zone b d) : H (t,y) = y := by
    by_cases e : ∃ p, j p = (t,y)
    · obtain ⟨⟨u,x,r⟩,eq⟩ := e
      have ey : band b d (x,r) = y := congrArg Prod.snd eq
      subst y
      rw [onBand,bandOutside x r hy,show retractTime t 1 = 1 by
        apply Subtype.ext
        simp [retractTime]
        ring]
    · exact Function.extend_apply' g Prod.snd _ e
  refine ⟨⟨H,?_⟩,onBand,off⟩
  let K : Set (I × Z) := Prod.snd ⁻¹' (zone b d)ᶜ
  have ck : IsClosed K := (((marked_open b d).isOpenMap _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)).isClosed_compl).preimage
      continuous_snd
  have cj : Continuous j := continuous_fst.prodMk ((band b d).continuous.comp continuous_snd)
  have cg : Continuous g := (band b d).continuous.comp (by unfold retractTime; fun_prop)
  have cr : IsClosed (range j) := (isCompact_range cj).isClosed
  have co : ContinuousOn H (range j) := by
    have em := (cj.isClosedEmbedding inj).isEmbedding
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (cg.comp em.toHomeomorph.symm.continuous).congr
    rintro ⟨_,p,rfl⟩
    simp only [Function.comp_apply,Topology.IsEmbedding.toHomeomorph_symm_apply]
    exact (inj.extend_apply g Prod.snd p).symm
  have cf : ContinuousOn H K := continuous_snd.continuousOn.congr fun p hp => off _ _ hp
  have cov : range j ∪ K = univ := by
    apply eq_univ_of_forall
    rintro ⟨t,y⟩
    by_cases h : y ∈ zone b d
    · obtain ⟨x,r,_,rfl⟩ := zoneBand _ h
      exact Or.inl ⟨(t,x,r),rfl⟩
    exact Or.inr h
  exact continuousOn_univ.mp (cov ▸ co.union_of_isClosed cf cr ck)

lemma collapsePath [CompactSpace M] (s : Stack a b c d)
    (hc : ∀ t x, s.shift (atTime d (b.incl x) (half t)) = atTime d (b.incl x) (upper t)) :
    ∃ H : C(I × Z,Z), (∀ y, H (0,y) = y) ∧ (∀ y, H (1,s.shift y) = y) ∧
      (∀ t x, H (1,s.strip (t,x)) = edge b x) ∧
      (∀ t x, H (t,edge b x) = edge b x) ∧
      ∀ t y, s.shift y = y → H (t,y) = y := by
  obtain ⟨H,onB,off⟩ := pathOnBand (b := b) (d := d)
  let mid := fun r : I => (⟨(1+r.val)/2,by constructor <;> linarith
    [r.property.1,r.property.2]⟩ : I)
  have eq (x : M) (r : I) : s.shift (band b d (x,r)) = band b d (x,mid r) := by
    have he : upper r = half (mid r) := Subtype.ext
      (show (1+r.val)/4 = (1+r.val)/2/2 by ring)
    exact (hc r x).trans (congrArg (atTime d (b.incl x)) he)
  refine ⟨H,?_,?_,?_,?_,?_⟩
  · intro y
    by_cases h : y ∈ zone b d
    · obtain ⟨x,r,_,rfl⟩ := zoneBand _ h
      rw [onB,show retractTime 0 r = r by ext; simp [retractTime]]
    exact off _ _ h
  · intro y
    by_cases h : y ∈ zone b d
    · obtain ⟨x,r,_,rfl⟩ := zoneBand _ h
      have he : retractTime 1 (mid r) = r := by
        apply Subtype.ext
        simp only [retractTime,mid,show (1 : I).val = 1 from rfl,sub_self,zero_mul,one_mul,zero_add]
        rw [show 2*((1+r.val)/2)-1 = r.val by ring,max_eq_right r.property.1]
      rw [eq,onB,he]
    rw [s.fixed _ h,off _ _ h]
  · intro t x
    let r : I := ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
    have he : bandTime t = half r := Subtype.ext (show t.val/4 = t.val/2/2 by ring)
    have hr : half (retractTime 1 r) = timeZero := by
      apply Subtype.ext
      simp only [half,retractTime,r,show (1 : I).val = 1 from rfl,sub_self,zero_mul,one_mul,zero_add,timeZero]
      rw [max_eq_left (by linarith [t.property.2] : 2*(t.val/2)-1 ≤ 0),zero_div]
    rw [s.stripEq,he]
    exact (onB 1 x r).trans ((congrArg (atTime d (b.incl x)) hr).trans (d.zero_section _))
  · intro t x
    have eq0 : band b d (x,0) = edge b x := by
      have h : half 0 = timeZero := Subtype.ext (show (0:ℝ)/2 = 0 by ring)
      exact (congrArg (atTime d (b.incl x)) h).trans (d.zero_section _)
    have hr : retractTime t 0 = 0 := by
      apply Subtype.ext
      norm_num [retractTime]
    rw [← eq0,onB,hr]
  · intro t y hy
    apply off
    intro hz
    obtain ⟨x,r,hr,rfl⟩ := zoneBand _ hz
    have e := bandInj ((eq x r).symm.trans hy)
    have he : (1+r.val)/2 = r.val := congrArg (fun p => p.2.val) e
    linarith

section Transport
open Matrix
variable {X : Type} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

def stepMatrix (p q : Mat m) := q * p + (1-q) * (1-p)

lemma stepSame {p : Mat m} (hp : p*p = p) : stepMatrix p p = 1 := by
  unfold stepMatrix
  rw [hp,sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero,add_sub_cancel]

lemma stepComm {p q : Mat m} (hp : p*p = p) (hq : q*q = q) :
    q * stepMatrix p q = stepMatrix p q * p := by
  unfold stepMatrix
  have e : q * (1-q) = 0 := by rw [mul_sub,mul_one,hq,sub_self]
  have f : (1-p) * p = 0 := by rw [sub_mul,one_mul,hp,sub_self]
  rw [mul_add,← mul_assoc,hq,← mul_assoc,e,zero_mul,add_zero,add_mul,mul_assoc,hp,mul_assoc,f,mul_zero,add_zero]

lemma steps (p : C(I × X,Mat m)) (hp : ∀ z, p z * p z = p z) (t : I) :
    ∃ U : Set I, IsOpen U ∧ t ∈ U ∧ ∀ r ∈ U, ∀ s ∈ U, ∀ x,
      (stepMatrix (p (r,x)) (p (s,x))).det ≠ 0 := by
  let f := fun z : (I × I) × X => (stepMatrix (p (z.1.1,z.2)) (p (z.1.2,z.2))).det
  have cf : Continuous f := by
    unfold f stepMatrix
    apply Continuous.matrix_det
    fun_prop
  have sub : {(t,t)} ×ˢ (univ : Set X) ⊆ {z | f z ≠ 0} := by
    rintro ⟨y,x⟩ ⟨hy,_⟩
    change y = (t,t) at hy
    subst y
    change (stepMatrix (p (t,x)) (p (t,x))).det ≠ 0
    rw [stepSame (hp _),det_one]
    exact one_ne_zero
  obtain ⟨U,V,hu,_,ht,hv,h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (isOpen_ne_fun cf continuous_const) sub
  obtain ⟨A,ha,B,hb,hab⟩ := mem_nhds_prod_iff.mp (hu.mem_nhds (ht (mem_singleton _)))
  obtain ⟨W,hw,ho,ht'⟩ := mem_nhds_iff.mp (Filter.inter_mem ha hb)
  exact ⟨W,ho,ht',fun r hr s hs x => @h ((r,s),x)
    ⟨hab ⟨(hw hr).1,(hw hs).2⟩,hv trivial⟩⟩

/-- A common subdivision transports a continuous family of projections.
Every constant path is transported by the identity. -/
lemma matrixTravel (p : C(I × X,Mat m)) (hp : ∀ z, p z * p z = p z) :
    ∃ L : C(I × X,Mat m), (∀ z, (L z).det ≠ 0) ∧
      (∀ z, p z * L z = L z * p (0,z.2)) ∧
      ∀ t x, (∀ r ≤ t, p (r,x) = p (0,x)) → L (t,x) = 1 := by
  choose U ho hu hs using steps p hp
  obtain ⟨a,ha,hm,⟨N,hN⟩,hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    ho (fun t _ => mem_iUnion.mpr ⟨t,hu t⟩)
  let q (k : ℕ) : C(I × X,Mat m) :=
    ⟨fun z => p (min z.1 (a k),z.2),p.continuous.comp
      ((continuous_fst.min continuous_const).prodMk continuous_snd)⟩
  have aux (k : ℕ) : ∃ L : C(I × X,Mat m), (∀ z, (L z).det ≠ 0) ∧
      (∀ z, q k z * L z = L z * p (0,z.2)) ∧
      ∀ t x, (∀ r ≤ t, p (r,x) = p (0,x)) → L (t,x) = 1 := by
    induction k with
    | zero =>
      refine ⟨ContinuousMap.const _ 1,fun z => ?_,fun z => ?_,fun _ _ _ => rfl⟩
      · change (1 : Mat m).det ≠ 0; rw [det_one]; exact one_ne_zero
      · change p (min z.1 (a 0),z.2) * 1 = 1 * p (0,z.2)
        rw [ha,min_eq_right (show (0:I) ≤ z.1 from z.1.property.1),mul_one,one_mul]
    | succ k ih =>
      obtain ⟨L,hL,eq,fix⟩ := ih
      let D := fun z => stepMatrix (q k z) (q (k+1) z)
      have cd : Continuous D := by unfold D stepMatrix; fun_prop
      refine ⟨⟨fun z => D z * L z,cd.mul L.continuous⟩,?_,?_,?_⟩
      · rintro ⟨t,x⟩
        change (D (t,x) * L (t,x)).det ≠ 0
        rw [det_mul]
        apply mul_ne_zero _ (hL _)
        change (stepMatrix (p (min t (a k),x)) (p (min t (a (k+1)),x))).det ≠ 0
        have hk := hm (Nat.le_succ k)
        rcases le_total t (a k) with h|h
        · rw [min_eq_left h,min_eq_left (h.trans hk),stepSame (hp _),det_one]
          exact one_ne_zero
        obtain ⟨i,hi⟩ := hsub k
        rw [min_eq_right h]
        exact hs i _ (hi ⟨le_rfl,hk⟩) _ (hi ⟨le_min h hk,min_le_right _ _⟩) x
      · intro z
        have e : q (k+1) z * D z = D z * q k z := stepComm (hp _) (hp _)
        change q (k+1) z * (D z * L z) = D z * L z * p (0,z.2)
        rw [← mul_assoc,e,mul_assoc,eq,mul_assoc]
      · intro t x ht
        change stepMatrix (p (min t (a k),x)) (p (min t (a (k+1)),x)) * L (t,x) = 1
        rw [ht _ (min_le_left _ _),ht _ (min_le_left _ _),stepSame (hp _),fix t x ht,mul_one]
  obtain ⟨L,hL,eq,fix⟩ := aux N
  have e : q N = p := by
    ext1 z
    change p (min z.1 (a N),z.2) = p z
    rw [hN N le_rfl,min_eq_left (show z.1 ≤ (1:I) from z.1.property.2)]
  rw [e] at eq
  exact ⟨L,hL,eq,fix⟩
end Transport

open Matrix

lemma kernelEquiv {m : ℕ} (U V' : Submodule ℝ (V m)) (p q L : Mat m)
    (hL : L.det ≠ 0) (comm : q * L = L * p)
    (hu : ∀ v, v ∈ U ↔ p *ᵥ v = 0) (hv : ∀ v, v ∈ V' ↔ q *ᵥ v = 0) :
    ∃ e : U ≃ₗ[ℝ] V', (∀ v, (e v).val = L *ᵥ v.val) ∧
      ∀ w, (e.symm w).val = L⁻¹ *ᵥ w.val := by
  have hl := isUnit_iff_ne_zero.mpr hL
  have rev : p * L⁻¹ = L⁻¹ * q := by
    calc
      _ = L⁻¹ * ((L * p) * L⁻¹) := by rw [mul_assoc L p,nonsing_inv_mul_cancel_left _ _ hl]
      _ = _ := by rw [← comm,mul_nonsing_inv_cancel_right _ _ hl]
  let f := (L.mulVecLin.comp U.subtype).codRestrict V' (by
    intro v
    apply (hv _).mpr
    change q *ᵥ L *ᵥ v.val = 0
    rw [mulVec_mulVec,comm,← mulVec_mulVec,(hu _).mp v.property,mulVec_zero])
  let g := fun w : V' => (⟨L⁻¹ *ᵥ w.val,(hu _).mpr (by
    rw [mulVec_mulVec,rev,← mulVec_mulVec,(hv _).mp w.property,mulVec_zero])⟩ : U)
  have l : Function.LeftInverse g f := by
    intro v
    apply Subtype.ext
    change L⁻¹ *ᵥ L *ᵥ v.val = v.val
    rw [mulVec_mulVec,nonsing_inv_mul _ hl,one_mulVec]
  have r : Function.RightInverse g f := by
    intro v
    apply Subtype.ext
    change L *ᵥ L⁻¹ *ᵥ v.val = v.val
    rw [mulVec_mulVec,mul_nonsing_inv _ hl,one_mulVec]
  exact ⟨{f with invFun := g,left_inv := l,right_inv := r},fun _ => rfl,fun _ => rfl⟩

lemma tangentProjection (W : Manifold) [CompactSpace W] {m : ℕ}
    (u : W → V m) (hu : Embedded W u) :
    ∃ p : C(W,Mat m), (∀ x, p x * p x = p x) ∧
      (∀ x v, v ∈ normal W u x ↔ p x *ᵥ v = 0) ∧
      ∀ x a, p x *ᵥ derivative W u x a = derivative W u x a := by
  let D := fun x => LinearMap.range (derivative W u x)
  have hD := (NormalBundles.ambient W).2 m u hu |>.1.1
  have hex (x : W) : ∃ p, Complement.OrthogonalOnto p (D x) := by
    obtain ⟨U,_,hx,B,hB⟩ := Complement.localProjection D hD x
    exact ⟨_,hB ⟨x,hx⟩⟩
  choose p hp using hex
  have cp : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨U,ho,hx,B,hB⟩ := Complement.localProjection D hD x
    apply ContinuousOn.continuousAt _ (ho.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    exact B.continuous.congr fun y => Complement.unique (hB y) (hp y.val)
  refine ⟨⟨p,cp⟩,fun x => ?_,fun x v => ((hp x).2.2 v).symm,?_⟩
  case refine_2 =>
    intro x a
    have hx : derivative W u x a ∈ LinearMap.range (p x).mulVecLin := by
      rw [(hp x).2.1]
      exact ⟨a,rfl⟩
    obtain ⟨v,hv⟩ := hx
    change (p x).mulVecLin _ = _
    rw [← hv]
    exact (hp x).1 v
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec]
  exact (hp x).1 v

lemma collapseExists {n m : ℕ} {A B : Oriented (cylinder P)}
    {R : Representative n A} {S : Representative n B}
    {a : Face M R.M} {b : Face M S.M}
    {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
    [CompactSpace M] (s : Stack a b c d) (hc : Compression s)
    (u : s.W → V m) (hu : Embedded s.W u) :
    ∃ C : Collapse s u, ∀ t x v, (C.move (t,edge b x) v).val = v.val := by
  let := S.compact
  let := s.compact
  obtain ⟨H,h0,h1,hb,hedge,hf⟩ := collapsePath s hc
  obtain ⟨p,hp,hker,_⟩ := tangentProjection s.W u hu
  let q := p.comp (s.j.comp H)
  obtain ⟨L,hL,comm,fix⟩ := matrixTravel q (fun z => hp _)
  have base (y : S.M) : q (0,y) = p (s.j y) := by
    change p (s.j (H (0,y))) = _
    rw [h0]
  have eq (z : I × S.M) : p (s.j (H z)) * L z = L z * p (s.j z.2) :=
    (comm z).trans (congrArg (L z * ·) (base z.2))
  choose e he hi using fun z => kernelEquiv _ _ _ _ _ (hL z) (eq z)
    (hker (s.j z.2)) (hker (s.j (H z)))
  refine ⟨⟨H,h0,h1,hb,hf,e,?_,?_,?_⟩,?_⟩
  · intro y v
    rw [he,fix 0 y,one_mulVec]
    intro r hr
    rw [le_antisymm hr (show (0:I) ≤ r from r.property.1)]
  · intro t y hy v
    rw [he,fix t y,one_mulVec]
    intro r _
    change p (s.j (H (r,y))) = p (s.j (H (0,y)))
    rw [hf r y hy,h0]
  · intro X _ r v
    constructor
    · intro h
      exact ((L.continuous.comp r.continuous).matrix_mulVec h).congr fun x => (he _ _).symm
    · intro h
      have cinv : Continuous (fun z => (L z)⁻¹) := by
        apply continuous_iff_continuousAt.mpr
        intro z
        refine (continuousAt_matrix_inv (L z) ?_).comp L.continuous.continuousAt
        rw [show (Ring.inverse : ℝ → ℝ) = fun x => x⁻¹ from funext fun x => Ring.inverse_eq_inv x]
        exact continuousAt_inv₀ (hL z)
      apply ((cinv.comp r.continuous).matrix_mulVec h).congr
      intro x
      exact (hi _ _).symm.trans (congrArg Subtype.val ((e (r x)).symm_apply_apply (v x)))
  · intro t x v
    change (e (t,edge b x) v).val = _
    rw [he,fix t (edge b x),one_mulVec]
    intro r _
    change p (s.j (H (r,edge b x))) = p (s.j (H (0,edge b x)))
    rw [hedge,h0]

section Ends
variable {n : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
  {F : C(s.W,P × I)} {o : GEO12.Orientation s.W}

lemma idFamilies {W : Manifold} {o : GEO12.Orientation W} {F : C(W,P × I)}
    (J : Identification W o A F) {k : ℕ} (e : J.extra = k)
    {X : Type} [TopologicalSpace X] (x : C(X,W)) (v : ∀ z, normal W J.emb (x z)) :
    Continuous (fun z => (v z).val) ↔
      Continuous (fun z => (stabilized A k).point (F (x z)) (e ▸ J.iso (x z) (v z))) := by
  subst k
  constructor
  · intro h
    exact J.forward.comp ((x.continuous.prodMk h).subtype_mk (fun z => (v z).property))
  · intro h
    have k := (Transport.pull_cont (stabilized A J.extra) F x x.continuous
      (fun z => J.iso (x z) (v z))).mpr h
    apply (J.inverse.comp k).congr
    intro z
    exact congrArg Subtype.val ((J.iso (x z)).symm_apply_apply (v z))

def stageIso (A : Oriented (cylinder P)) (p : cylinder P) {k l : ℕ} (e : k = l) :
    (stabilized A k).Fiber p ≃ₗ[ℝ] (stabilized A l).Fiber p := by
  subst l
  exact LinearEquiv.refl ℝ _

lemma stage_apply (A : Oriented (cylinder P)) (p : cylinder P) {k l : ℕ} (e : k = l)
    (v : (stabilized A k).Fiber p) : stageIso A p e v = (e ▸ v) := by
  subst l
  rfl

variable {m : ℕ} (D : Target T m) (J : Identification s.W o D.ξ F) (stage : J.extra = D.extra)

def readIso (w : s.W) :
    normal s.W J.emb w ≃ₗ[ℝ] (extended T m).E (F w).1 :=
  ((J.iso w).trans (stageIso D.ξ (F w) stage)).trans (D.eqv (F w))

def readTotal (w : s.W) (v : normal s.W J.emb w) :
    (extended T m).Total := ⟨(F w).1,readIso D J stage w v⟩

lemma readTotal_eq (w : s.W) (v : normal s.W J.emb w) :
    readTotal D J stage w v = (⟨(F w).1,D.eqv (F w) (stage ▸ J.iso w v)⟩ : (extended T m).Total) :=
  congrArg (fun a => (⟨(F w).1,D.eqv (F w) a⟩ : (extended T m).Total))
    (stage_apply D.ξ (F w) stage (J.iso w v))

lemma readFamilies {X : Type} [TopologicalSpace X]
    (x : C(X,s.W)) (v : ∀ z, normal s.W J.emb (x z)) :
    Continuous (fun z => (v z).val) ↔ Continuous (fun z => readTotal D J stage (x z) (v z)) := by
  simp only [readTotal_eq]
  exact (idFamilies J stage x v).trans (D.families (F.comp x) (fun z => stage ▸ J.iso (x z) (v z)))

lemma sameBaseIso (x y : s.W) (e : (F x).1 = (F y).1) :
    ∃ L : normal s.W J.emb x ≃ₗ[ℝ] normal s.W J.emb y,
      (∀ v, readTotal D J stage y (L v) = readTotal D J stage x v) ∧
      (x = y → ∀ v, (L v).val = v.val) := by
  by_cases he : x = y
  · subst y
    exact ⟨LinearEquiv.refl ℝ _,fun _ => rfl,fun _ _ => rfl⟩
  let E := extended T m
  have aux (p q : P) (h : p = q) : ∃ K : E.E p ≃ₗ[ℝ] E.E q,
      ∀ v, (⟨q,K v⟩ : E.Total) = ⟨p,v⟩ := by
    subst q
    exact ⟨LinearEquiv.refl ℝ _,fun _ => rfl⟩
  obtain ⟨K,hK⟩ := aux _ _ e
  refine ⟨((readIso D J stage x).trans K).trans (readIso D J stage y).symm,?_,fun h => (he h).elim⟩
  intro v
  unfold readTotal
  exact (congrArg (fun a => (⟨(F y).1,a⟩ : E.Total))
    ((readIso D J stage y).apply_symm_apply (K (readIso D J stage x v)))).trans (hK _)

/-- Trivialize a normal collar by reading each fiber in the same model
over the constant horizontal coordinate. Equality of the readings gives
both directions of continuity, including at the boundary. -/
lemma adjustedProduct {Y : Manifold} (e : Face M Y)
    (k : CollarSpec.Collar Y) (i : C(Y,s.W)) {height : ℝ → ℝ}
    (hprod : ProductEnd e k (F ∘ i) height) : AdjustedProduct T D J stage e k i := by
  obtain ⟨ε,hε,he⟩ := hprod
  let U := {p : Boundary Y × CollarTime // p.1.val ∈ outer e ∧ p.2.val < ε}
  let x : C(U,s.W) := ⟨fun p => i p.val.1.val,
    i.continuous.comp (continuous_subtype_val.comp continuous_subtype_val.fst)⟩
  let y : C(U,s.W) := ⟨fun p => i (atTime k p.val.1 p.val.2),
    i.continuous.comp (continuous_subtype_val.comp
      (k.toHomeomorph.continuous.comp continuous_subtype_val))⟩
  have eq (p : U) : (F (x p)).1 = (F (y p)).1 :=
    (he _ p.property.1 _ p.property.2).1.symm
  choose L hL h0 using fun p => sameBaseIso D J stage (x p) (y p) (eq p)
  refine ⟨ε,hε,L,?_,?_,?_⟩
  · intro p hp
    apply h0
    change i p.val.1.val = i (atTime k p.val.1 p.val.2)
    rw [hp]
    exact congrArg i (k.zero_section _).symm
  · intro p v
    have h := hL p v
    rw [readTotal_eq,readTotal_eq] at h
    exact h
  · intro X _ p v
    refine (readFamilies D J stage (x.comp p) v).trans (Iff.trans ?_
      (readFamilies D J stage (y.comp p) (fun z => L (p z) (v z))).symm)
    exact (congrArg Continuous (funext fun z => (hL (p z) (v z)).symm)).to_iff

abbrev readNormal (G : Realization T F o) := readIso G.D G.J G.stage

lemma productNormal (G : Realization T F o) {Y : Manifold} (e : Face M Y)
    (k : CollarSpec.Collar Y) (i : C(Y,s.W)) {height : ℝ → ℝ}
    (hprod : ProductEnd e k (F ∘ i) height) : NormalProduct T G e k i :=
  adjustedProduct G.D G.J G.stage e k i hprod
end Ends

lemma evenEmbedding (W : Manifold) [CompactSpace W] :
    ∃ m, Even m ∧ ∃ u : W → V m, Embedded W u := by
  obtain ⟨m,u,hu⟩ := (NormalBundles.ambient W).1
  exact ⟨m+m,⟨m,rfl⟩,_,(NormalBundles.padding W m u hu m).1⟩

section Dimensions
variable {n : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}

lemma targetDimensions [ConnectedSpace P] {m : ℕ} (hm : Even m) (D : Target T m)
    (p : cylinder P) :
    m + padSize R S = n + (D.ξ.bundle.rank p + D.extra) ∧ Even (D.ξ.bundle.rank p + D.extra) := by
  have size := D.size p
  rw [D.ξ.bundle.dimension] at size
  rw [size]
  constructor
  · unfold padSize
    have := modelSize S T.E T.b
    omega
  · rw [Nat.add_assoc T.b.r R.b.ambient n]
    exact ((orderedEven S T.E T.b p).add T.evenR).add hm
end Dimensions

section Rotation
variable {U H A B C D E K L : Type} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup H] [Module ℝ H] [AddCommGroup A] [Module ℝ A]
  [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
  [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup K] [Module ℝ K] [AddCommGroup L] [Module ℝ L]

/-- The minus sign is on the first tangent at the initial end. This is
a rotation even in odd dimension, where a transposition changes sign. -/
lemma tangentTurn_zero (x y : U) : tangentTurn U 0 (x,y) = (y,-x) := by
  simp [tangentTurn]

lemma tangentTurn_one (x y : U) : tangentTurn U 1 (x,y) = (x,y) := by
  simp [tangentTurn]

/-- Variable normal and ambient coordinates on the strip. The second
ambient factor is split and recombined with a rotated tangent. -/
def stripCoordinates (t : I) (R : (U × A) ≃ₗ[ℝ] B) (S : (U × C) ≃ₗ[ℝ] D)
    (W : (U × H) ≃ₗ[ℝ] E) (J : ((A × D) × K) ≃ₗ[ℝ] L) :
    (H × B × D × K) ≃ₗ[ℝ] (L × E) := by
  let split : (H × B × D × K) ≃ₗ[ℝ] (H × (U × A) × (U × C) × K) :=
    (LinearEquiv.refl ℝ H).prodCongr (R.symm.prodCongr (S.symm.prodCongr (LinearEquiv.refl ℝ K)))
  let turns := tangentTurn U t
  let shuffle : (H × (U × A) × (U × C) × K) ≃ₗ[ℝ] (((A × (U × C)) × K) × (U × H)) :=
    { toFun := fun p =>
        let q := turns (p.2.1.1,p.2.2.1.1)
        (((p.2.1.2,(q.1,p.2.2.1.2)),p.2.2.2),(q.2,p.1))
      invFun := fun p =>
        let q := turns.symm (p.1.1.2.1,p.2.1)
        (p.2.2,(q.1,p.1.1.1),(q.2,p.1.1.2.2),p.1.2)
      map_add' := by
        rintro ⟨h,⟨x,v⟩,⟨y,w⟩,z⟩ ⟨k,⟨a,r⟩,⟨b,s⟩,l⟩
        have eq := map_add turns (x,y) (a,b)
        simp only [Prod.mk_add_mk] at eq ⊢
        rw [eq]
        rfl
      map_smul' := by
        rintro a ⟨h,⟨x,v⟩,⟨y,w⟩,z⟩
        have eq := map_smul turns a (x,y)
        simp only [Prod.smul_mk,RingHom.id_apply] at eq ⊢
        rw [eq]
        rfl
      left_inv := by
        rintro ⟨h,⟨x,v⟩,⟨y,w⟩,z⟩
        simp
      right_inv := by
        rintro ⟨⟨⟨v,x,w⟩,z⟩,y,h⟩
        simp }
  let join := (((LinearEquiv.refl ℝ A).prodCongr S).prodCongr
    (LinearEquiv.refl ℝ K)).trans J
  exact (split.trans shuffle).trans (join.prodCongr W)

lemma stripCoordinates_apply (t : I) (R : (U × A) ≃ₗ[ℝ] B) (S : (U × C) ≃ₗ[ℝ] D)
    (W : (U × H) ≃ₗ[ℝ] E) (J : ((A × D) × K) ≃ₗ[ℝ] L)
    (l : H) (a b : U) (v : A) (w : C) (z : K) :
    stripCoordinates t R S W J (l,R (a,v),S (b,w),z) =
      (J ((v,S ((tangentTurn U t (a,b)).1,w)),z),W ((tangentTurn U t (a,b)).2,l)) := by
  simp [stripCoordinates]

end Rotation


section Piece
variable {U H A B D E K L : Type} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup H] [Module ℝ H] [AddCommGroup A] [Module ℝ A]
  [AddCommGroup B] [Module ℝ B] [AddCommGroup D] [Module ℝ D]
  [AddCommGroup E] [Module ℝ E] [AddCommGroup K] [Module ℝ K]
  [AddCommGroup L] [Module ℝ L]

def pieceCoordinates (R : (U × A) ≃ₗ[ℝ] B) (W : (U × H) ≃ₗ[ℝ] E)
    (J : ((A × D) × K) ≃ₗ[ℝ] L) : (H × B × D × K) ≃ₗ[ℝ] (L × E) := by
  let split := (LinearEquiv.refl ℝ H).prodCongr (R.symm.prodCongr (LinearEquiv.refl ℝ (D × K)))
  let shuffle : (H × (U × A) × D × K) ≃ₗ[ℝ] (((A × D) × K) × (U × H)) :=
    { toFun := fun p => (((p.2.1.2,p.2.2.1),p.2.2.2),(p.2.1.1,p.1))
      invFun := fun p => (p.2.2,(p.2.1,p.1.1.1),p.1.1.2,p.1.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (split.trans shuffle).trans (J.prodCongr W)

lemma pieceCoordinates_apply (R : (U × A) ≃ₗ[ℝ] B) (W : (U × H) ≃ₗ[ℝ] E)
    (J : ((A × D) × K) ≃ₗ[ℝ] L) (l : H) (r : U) (v : A) (q : D) (z : K) :
    pieceCoordinates R W J (l,R (r,v),q,z) = (J ((v,q),z),W (r,l)) := by
  simp [pieceCoordinates]

def swapBlocks (H B D K : Type) [AddCommGroup H] [Module ℝ H]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup D] [Module ℝ D]
    [AddCommGroup K] [Module ℝ K] : (H × B × D × K) ≃ₗ[ℝ] (H × D × B × K) where
  toFun p := (p.1,p.2.2.1,p.2.1,p.2.2.2)
  invFun p := (p.1,p.2.2.1,p.2.1,p.2.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
end Piece
section Fiber
variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h)

omit [CompactSpace M] in
lemma commonTangent (s : Stack a b c d) (x : M) :
    ∃ e : Tangent S.M (edge b x) ≃ₗ[ℝ] Tangent R.M (edge a x),
      ∀ r q, tangentMap R.M.model s.W.model s.i ⟨edge a x,r⟩ =
        tangentMap S.M.model s.W.model s.j ⟨edge b x,q⟩ ↔ e q = r := by
  have aux (y z : s.W) (hy : y = z)
      (L : Tangent R.M (edge a x) ≃ₗ[ℝ] Tangent s.W y)
      (K : Tangent S.M (edge b x) ≃ₗ[ℝ] Tangent s.W z) :
      ∃ e : Tangent S.M (edge b x) ≃ₗ[ℝ] Tangent R.M (edge a x),
        ∀ r q, (⟨y,L r⟩ : TangentBundle s.W.model s.W) = ⟨z,K q⟩ ↔ e q = r := by
    subst z
    refine ⟨K.trans L.symm,fun r q => ?_⟩
    constructor
    · intro he
      have eq : L r = K q := Bundle.TotalSpace.mk_injective _ he
      change L.symm (K q) = r
      rw [← eq,LinearEquiv.symm_apply_apply]
    · intro he
      subst r
      rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact aux _ _ ((s.seam _ _).mpr ⟨x,rfl,rfl⟩)
    (tangentEquiv s.left s.dim (edge a x))
    (tangentEquiv s.right (s.dim.trans (R.dim.trans S.dim.symm)) (edge b x))

omit [CompactSpace M] in
lemma moveToEdge {u : s.W → V m} (C : Collapse s u) (t : I) (x : M) :
    ∃ e : normal s.W u (s.j (s.strip (t,x))) ≃ₗ[ℝ] normal s.W u (s.j (edge b x)),
      ∀ v, (e v).val = (C.move (1,s.strip (t,x)) v).val := by
  generalize hy : edge b x = y
  have he := C.band t x
  rw [← he] at hy
  subst y
  exact ⟨C.move (1,s.strip (t,x)),fun _ => rfl⟩

/-- Actual strip comparison with the padded normal written in four
blocks. Only pointwise splitting is used in this lemma. -/
lemma stripFiber {u : s.W → V m} (hu : Embedded s.W u) (C : Collapse s u)
    (t : I) (x : M) :
    ∃ e : (normal s.W u (s.j (s.strip (t,x))) × V R.b.ambient × V S.b.ambient × V n)
        ≃ₗ[ℝ] (extended T m).E (sweep h (t,x)),
      ∀ (l : normal s.W u (s.j (s.strip (t,x))))
        (r : Tangent R.M (edge a x)) (q : Tangent S.M (edge b x))
        (v : normal R.M R.b.emb (edge a x)) (w : normal S.M S.b.emb (edge b x)) (z : V n)
        (r' : Tangent S.M (edge b x)),
      tangentMap R.M.model s.W.model s.i ⟨edge a x,r⟩ =
        tangentMap S.M.model s.W.model s.j ⟨edge b x,r'⟩ →
      let turn := tangentTurn _ t (r',q)
      e (l,splitVec R.M R.b.emb (edge a x) r v,splitVec S.M S.b.emb (edge b x) q w,z) =
        (T.u.equiv (t,x)
          ((T.D.equiv (R.f (edge a x)) (R.b.iso (edge a x) v),
            splitVec S.M S.b.emb (edge b x) turn.1 w),z),
          derivative s.W u (s.j (edge b x)) (push s.j (edge b x) turn.2) +
            (C.move (1,s.strip (t,x)) l).val) := by
  let := s.compact
  let := R.compact
  let := S.compact
  obtain ⟨L,hL⟩ := (NormalBundles.ambient R.M).2 _ _ R.b.regular |>.2 (edge a x)
  obtain ⟨K,hK⟩ := (NormalBundles.ambient S.M).2 _ _ S.b.regular |>.2 (edge b x)
  obtain ⟨G,hG⟩ := (NormalBundles.ambient s.W).2 _ _ hu |>.2 (s.j (edge b x))
  obtain ⟨e,he⟩ := commonTangent s x
  obtain ⟨f,hf⟩ := moveToEdge C t x
  let j := tangentEquiv s.right (s.dim.trans (R.dim.trans S.dim.symm)) (edge b x)
  let L' := (e.prodCongr (LinearEquiv.refl ℝ _)).trans L
  let G' := (j.prodCongr f).trans G
  let a' := (R.b.iso (edge a x)).trans (T.D.equiv (R.f (edge a x)))
  let J := ((a'.prodCongr (LinearEquiv.refl ℝ (V S.b.ambient))).prodCongr
    (LinearEquiv.refl ℝ (V n))).trans (T.u.equiv (t,x))
  refine ⟨stripCoordinates t L' K G' J,?_⟩
  intro l r q v w z r' hr
  have hL' : splitVec R.M R.b.emb (edge a x) r v = L' (r',v) := by
    change _ = L (e r',v)
    rw [(he r r').mp hr,hL]
    rfl
  have hK' : splitVec S.M S.b.emb (edge b x) q w = K (q,w) := (hK q w).symm
  rw [hL',hK']
  refine (stripCoordinates_apply t L' K G' J l r' q v w z).trans ?_
  let turn := tangentTurn _ t (r',q)
  have hg : G' (turn.2,l) = derivative s.W u (s.j (edge b x))
      (push s.j (edge b x) turn.2) + (C.move (1,s.strip (t,x)) l).val := by
    change G (j turn.2,f l) = _
    rw [hG,hf]
    rfl
  refine congrArg₂ Prod.mk ?_ hg
  rw [hK]
  rfl

lemma leftFiber {u : s.W → V m} (hu : Embedded s.W u) (x : R.M) :
    ∃ e : (normal s.W u (s.i x) × V R.b.ambient × V S.b.ambient × V n)
        ≃ₗ[ℝ] (extended T m).E (R.f x).1,
      ∀ (l : normal s.W u (s.i x)) (r : Tangent R.M x)
        (v : normal R.M R.b.emb x) (q : V S.b.ambient) (z : V n),
        e (l,splitVec R.M R.b.emb x r v,q,z) =
          (T.d.equiv (R.f x).1 ((T.D.equiv (R.f x) (R.b.iso x v),q),z),
            splitVec s.W u (s.i x) (-(push s.i x r)) l) := by
  let := s.compact
  let := R.compact
  obtain ⟨L,hL⟩ := (NormalBundles.ambient R.M).2 _ _ R.b.regular |>.2 x
  obtain ⟨G,hG⟩ := (NormalBundles.ambient s.W).2 _ _ hu |>.2 (s.i x)
  let i := (tangentEquiv s.left s.dim x).trans (LinearEquiv.neg ℝ)
  let G' := (i.prodCongr (LinearEquiv.refl ℝ _)).trans G
  let a' := (R.b.iso x).trans (T.D.equiv (R.f x))
  let J := ((a'.prodCongr (LinearEquiv.refl ℝ (V S.b.ambient))).prodCongr
    (LinearEquiv.refl ℝ (V n))).trans (T.d.equiv (R.f x).1)
  refine ⟨pieceCoordinates L G' J,?_⟩
  intro l r v q z
  have he : splitVec R.M R.b.emb x r v = L (r,v) := (hL r v).symm
  rw [he]
  refine (pieceCoordinates_apply L G' J l r v q z).trans ?_
  exact congrArg₂ Prod.mk rfl (hG (i r) l)

omit [CompactSpace M] in
lemma moveToShift {u : s.W → V m} (C : Collapse s u) (y : S.M) :
    ∃ e : normal s.W u (s.j (s.shift y)) ≃ₗ[ℝ] normal s.W u (s.j y),
      ∀ v, (e v).val = (C.move (1,s.shift y) v).val := by
  have aux (z : S.M) (hz : C.path (1,s.shift y) = z) :
      ∃ e : normal s.W u (s.j (s.shift y)) ≃ₗ[ℝ] normal s.W u (s.j z),
        ∀ v, (e v).val = (C.move (1,s.shift y) v).val := by
    subst z
    exact ⟨C.move (1,s.shift y),fun _ => rfl⟩
  exact aux y (C.shifted y)

lemma rightFiber {u : s.W → V m} (hu : Embedded s.W u) (C : Collapse s u) (y : S.M) :
    ∃ e : (normal s.W u (s.j (s.shift y)) × V R.b.ambient × V S.b.ambient × V n)
        ≃ₗ[ℝ] (extended T m).E (S.f y).1,
      ∀ (l : normal s.W u (s.j (s.shift y))) (r : V R.b.ambient)
        (q : Tangent S.M y) (w : normal S.M S.b.emb y) (z : V n),
        e (l,r,splitVec S.M S.b.emb y q w,z) =
          (((T.E.equiv (S.f y) (S.b.iso y w),r),z),
            derivative s.W u (s.j y) (push s.j y q) + (C.move (1,s.shift y) l).val) := by
  let := s.compact
  let := S.compact
  obtain ⟨K,hK⟩ := (NormalBundles.ambient S.M).2 _ _ S.b.regular |>.2 y
  obtain ⟨G,hG⟩ := (NormalBundles.ambient s.W).2 _ _ hu |>.2 (s.j y)
  obtain ⟨f,hf⟩ := moveToShift C y
  let j := tangentEquiv s.right (s.dim.trans (R.dim.trans S.dim.symm)) y
  let G' := (j.prodCongr f).trans G
  let b' := (S.b.iso y).trans (T.E.equiv (S.f y))
  let J := (b'.prodCongr (LinearEquiv.refl ℝ (V R.b.ambient))).prodCongr
    (LinearEquiv.refl ℝ (V n))
  refine ⟨(swapBlocks _ _ _ _).trans (pieceCoordinates K G' J),?_⟩
  intro l r q w z
  have he : splitVec S.M S.b.emb y q w = K (q,w) := (hK q w).symm
  rw [he]
  refine (pieceCoordinates_apply K G' J l q w r z).trans ?_
  refine congrArg₂ Prod.mk rfl ?_
  change G (j q,f l) = _
  rw [hG,hf]
  rfl

end Fiber

/-- Paste dependent sections at the two joints. The second joint is
at the compressed image of the incoming face. -/
lemma pasteSections (s : Stack a b c d) {D : s.W → Type}
    (f : ∀ x, D (s.i x)) (g : ∀ y, D (s.j (s.shift y)))
    (k : ∀ t x, D (s.j (s.strip (t,x))))
    (start : ∀ x, HEq (f (edge a x)) (k 0 x))
    (finish : ∀ x, HEq (g (edge b x)) (k 1 x)) :
    ∃ e : ∀ w, D w, (∀ x, e (s.i x) = f x) ∧ (∀ y, e (s.j (s.shift y)) = g y) ∧
      ∀ t x, e (s.j (s.strip (t,x))) = k t x := by
  have aux {X Y W : Type} (E : W → Type) (i : X → W) (j : Y → W)
      (hi : Function.Injective i) (hj : Function.Injective j)
      (cov : range i ∪ range j = univ)
      (u : ∀ x, E (i x)) (v : ∀ y, E (j y))
      (eq : ∀ x y, i x = j y → HEq (u x) (v y)) :
      ∃ e : ∀ w, E w, (∀ x, e (i x) = u x) ∧ ∀ y, e (j y) = v y := by
    have ex (w : W) : ∃ z : E w, (∀ x, i x = w → HEq z (u x)) ∧
        (∀ y, j y = w → HEq z (v y)) := by
      have h : w ∈ range i ∪ range j := cov.symm ▸ mem_univ w
      rcases h with ⟨x,rfl⟩|⟨y,rfl⟩
      · refine ⟨u x,?_,fun y hy => eq x y hy.symm⟩
        intro x' hx
        rw [hi hx]
      · refine ⟨v y,fun x hx => (eq x y hx).symm,?_⟩
        intro y' hy
        rw [hj hy]
    choose e he using ex
    exact ⟨e,fun x => eq_of_heq ((he _).1 x rfl),fun y => eq_of_heq ((he _).2 y rfl)⟩
  obtain ⟨r,hr,hs⟩ := aux (fun y => D (s.j y)) s.strip s.shift s.inserted.injective
    s.shifted.injective s.partition (fun p => k p.1 p.2) g (by
      rintro ⟨t,x⟩ y h
      obtain ⟨ht,hy⟩ := (s.joint _ _).mp h
      change t = 1 at ht
      change edge b x = y at hy
      subst t y
      exact (finish x).symm)
  obtain ⟨e,he,hj⟩ := aux D s.i s.j s.left.2.injective s.right.2.injective s.cover f r (by
    intro x y h
    obtain ⟨z,rfl,rfl⟩ := (s.seam _ _).mp h
    have h0 : HEq (r (s.strip (0,z))) (r (edge b z)) := by rw [s.initial]
    exact (start z).trans ((heq_of_eq (hr (0,z)).symm).trans h0))
  exact ⟨e,he,fun y => (hj _).trans (hs y),fun t x => (hj _).trans (hr (t,x))⟩

lemma splitSurj (W : Manifold) [CompactSpace W] {m : ℕ} {u : W → V m}
    (hu : Embedded W u) (x : W) (r : V m) :
    ∃ a v, splitVec W u x a v = r := by
  obtain ⟨L,hL⟩ := ((NormalBundles.ambient W).2 _ _ hu).2 x
  obtain ⟨⟨a,v⟩,rfl⟩ := L.surjective r
  exact ⟨a,v,(hL _ _).symm⟩

section Joined
variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h)
  (F : C(s.W,P × I)) {u : s.W → V m} (C : Collapse s u)

lemma changeBase (p : s.W) (y : P) (hy : (F p).1 = y)
    (e : Input R S (W := s.W) u p ≃ₗ[ℝ] (extended T m).E y) :
    ∃ f : Comparison T F u p, ∀ l r q z, see T F f l r q z = ⟨y,e (l,r,q,z)⟩ := by
  subst y
  exact ⟨e,fun _ _ _ _ => rfl⟩

lemma compareAt {p p' : s.W} (hp : p = p') (e : Comparison T F u p)
    (f : Comparison T F u p')
    (h : ∀ l l', l.val = l'.val → ∀ r q z, see T F e l r q z = see T F f l' r q z) :
    HEq e f := by
  subst p'
  apply heq_of_eq
  apply LinearEquiv.ext
  rintro ⟨l,r,q,z⟩
  exact Bundle.TotalSpace.mk_injective _ (h l l rfl r q z)

def attach (m : ℕ) (v : (model T).Total) (w : V m) : (extended T m).Total :=
  ⟨v.1,(v.2,w)⟩

def tangentValue (W : Manifold) (u : W → V m) (p : TangentBundle W.model W) :=
  derivative W u p.1 p.2

lemma meetStart (hfix : ∀ t x v, (C.move (t,edge b x) v).val = v.val)
    (x : M) (e : Comparison T F u (s.i (edge a x)))
    (k : Comparison T F u (s.j (s.strip (0,x))))
    (he : IsLeft T F (edge a x) e) (hk : IsStrip T F C 0 x k) : HEq e k := by
  have hp : s.i (edge a x) = s.j (s.strip (0,x)) := by
    rw [s.initial]
    exact (s.seam _ _).mpr ⟨x,rfl,rfl⟩
  apply compareAt T F hp
  intro l l' hl r q z
  let := R.compact
  let := S.compact
  obtain ⟨a₁,v,rfl⟩ := splitSurj R.M R.b.regular (edge a x) r
  obtain ⟨b₁,w,rfl⟩ := splitSurj S.M S.b.regular (edge b x) q
  obtain ⟨E,hE⟩ := commonTangent s x
  let a₂ := E.symm a₁
  have htan := (hE a₁ a₂).mpr (E.apply_symm_apply _)
  have eq := hk l' a₁ b₁ v w z a₂ htan
  simp only [tangentTurn_zero] at eq
  rw [he,eq]
  have fix (y : S.M) (hy : y = edge b x) (l : normal s.W u (s.j y)) :
      (C.move (1,y) l).val = l.val := by
    subst y
    exact hfix 1 x l
  have hd : derivative s.W u (s.i (edge a x)) (push s.i (edge a x) a₁) =
      derivative s.W u (s.j (edge b x)) (push s.j (edge b x) a₂) :=
    congrArg (tangentValue s.W u) htan
  have eqv : splitVec s.W u (s.i (edge a x)) (-(push s.i (edge a x) a₁)) l =
      derivative s.W u (s.j (edge b x)) (push s.j (edge b x) (-a₂)) +
        (C.move (1,s.strip (0,x)) l').val := by
    rw [fix _ (s.initial x),← hl]
    unfold splitVec
    rw [map_neg,hd]
    unfold push
    rw [map_neg,map_neg]
  exact congrArg₂ (attach T m) (T.initial x
    ((T.D.equiv (R.f (edge a x)) (R.b.iso (edge a x) v),
      splitVec S.M S.b.emb (edge b x) b₁ w),z)).symm eqv

lemma meetFinish (x : M) (e : Comparison T F u (s.j (s.shift (edge b x))))
    (k : Comparison T F u (s.j (s.strip (1,x))))
    (he : IsRight T F C (edge b x) e) (hk : IsStrip T F C 1 x k) : HEq e k := by
  apply compareAt T F (congrArg s.j (s.final x).symm)
  intro l l' hl r q z
  let := R.compact
  let := S.compact
  obtain ⟨a₁,v,rfl⟩ := splitSurj R.M R.b.regular (edge a x) r
  obtain ⟨b₁,w,rfl⟩ := splitSurj S.M S.b.regular (edge b x) q
  obtain ⟨E,hE⟩ := commonTangent s x
  let a₂ := E.symm a₁
  have htan := (hE a₁ a₂).mpr (E.apply_symm_apply _)
  have eq := hk l' a₁ b₁ v w z a₂ htan
  simp only [tangentTurn_one] at eq
  rw [he,eq]
  have aux (y y' : S.M) (hy : y = y') (l : normal s.W u (s.j y))
      (l' : normal s.W u (s.j y')) (hl : l.val = l'.val) :
      (C.move (1,y) l).val = (C.move (1,y') l').val := by
    subst y'
    rw [Subtype.ext hl]
  exact congrArg₂ (attach T m) (T.final x a₁ a₂ htan v w z).symm
    (congrArg (_ + ·) (aux _ _ (s.final x).symm l l' hl))

lemma joinComparisons (hu : Embedded s.W u)
    (hfix : ∀ t x v, (C.move (t,edge b x) v).val = v.val)
    (hl : ∀ x, F (s.i x) = ((R.f x).1,portion (R.f x).2))
    (hr : ∀ x, F (s.j (s.shift x)) = ((S.f x).1,last (S.f x).2))
    (hk : ∀ t x, F (s.j (s.strip (t,x))) = (sweep h (t,x),middle t)) :
    Nonempty (Joined T F C) := by
  have l (x : R.M) : ∃ e : Comparison T F u (s.i x), IsLeft T F x e := by
    obtain ⟨e,he⟩ := leftFiber T hu x
    obtain ⟨f,hf⟩ := changeBase T F (u := u) (s.i x) _ (congrArg Prod.fst (hl x)) e
    refine ⟨f,?_⟩
    intro l r v q z
    rw [hf,he]
  have r (y : S.M) : ∃ e : Comparison T F u (s.j (s.shift y)), IsRight T F C y e := by
    obtain ⟨e,he⟩ := rightFiber T hu C y
    obtain ⟨f,hf⟩ := changeBase T F (u := u) (s.j (s.shift y)) _ (congrArg Prod.fst (hr y)) e
    refine ⟨f,?_⟩
    intro l r q w z
    rw [hf,he]
  have k (t : I) (x : M) :
      ∃ e : Comparison T F u (s.j (s.strip (t,x))), IsStrip T F C t x e := by
    obtain ⟨e,he⟩ := stripFiber T hu C t x
    obtain ⟨f,hf⟩ := changeBase T F (u := u) (s.j (s.strip (t,x))) _
      (congrArg Prod.fst (hk t x)) e
    refine ⟨f,?_⟩
    intro l r q v w z r' ht
    rw [hf,he l r q v w z r' ht]
  choose f hf using l
  choose g hg using r
  choose j hj using k
  obtain ⟨e,le,ri,st⟩ := pasteSections s (D := Comparison T F u) f g j
    (fun x => meetStart T F C hfix x _ _ (hf _) (hj _ _))
    (fun x => meetFinish T F C x _ _ (hg _) (hj _ _))
  exact ⟨⟨e,fun x => (le x).symm ▸ hf x,fun y => (ri y).symm ▸ hg y,
    fun t x => (st t x).symm ▸ hj t x⟩⟩

end Joined

open Filter Topology Bundle TOP05.PlaneBundle
section Reflection
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- Local inversion for injective families. A left inverse at the center
reduces the varying maps to a family of endomorphisms near the identity. -/
lemma reflectLinear (L : X → E →ₗ[ℝ] H) (inj : ∀ x, Function.Injective (L x))
    (cl : ∀ v, Continuous (fun x => L x v)) (v : X → E)
    (h : Continuous (fun x => L x (v x))) : Continuous v := by
  let := FiniteDimensional.complete ℝ E
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨g,hg⟩ := (L x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (inj x))
  let D := fun y => (g.comp (L y)).toContinuousLinearMap
  have cd : Continuous D := continuous_clm_apply.mpr fun w =>
    g.continuous_of_finiteDimensional.comp (cl w)
  have one : D x = 1 := by unfold D; rw [hg]; rfl
  have ci : ContinuousAt Ring.inverse (D x) := by
    rw [one]
    exact NormedRing.inverse_continuousAt 1
  have c : ContinuousAt (fun y => (Ring.inverse (D y)) (g (L y (v y)))) x :=
    (ci.comp cd.continuousAt).clm_apply (g.continuous_of_finiteDimensional.comp h).continuousAt
  apply c.congr_of_eventuallyEq
  have hu : IsUnit (D x) := one.symm ▸ isUnit_one
  filter_upwards [cd.continuousAt (x := x) |>.eventually (Units.isOpen.mem_nhds hu)] with y hy
  exact (congrArg (fun f : E →L[ℝ] E => f (v y)) (Ring.inverse_mul_cancel (D y) hy)).symm

lemma reflectSource (D : VBundle ℝ Y) (p : C(X,Y))
    (L : ∀ x, D.E (p x) →ₗ[ℝ] H) (inj : ∀ x, Function.Injective (L x))
    (cl : ∀ {Z : Type} [TopologicalSpace Z] (q : C(Z,X)) (v : ∀ z, D.E (p (q z))),
      Continuous (fun z => (⟨p (q z),v z⟩ : D.Total)) → Continuous (fun z => L (q z) (v z)))
    (v : ∀ x, D.E (p x)) (h : Continuous (fun x => L x (v x))) :
    Continuous (fun x => (⟨p x,v x⟩ : D.Total)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let a := p x
  let e := chart D a
  let U := p ⁻¹' e.baseSet
  have hx : x ∈ U := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply ContinuousOn.continuousAt _ ((e.open_baseSet.preimage p.continuous).mem_nhds hx)
  rw [continuousOn_iff_continuous_domRestrict]
  let f := fun y : U => localFrame D a (p y.val) y.property
  let A := fun y : U => (L y.val).comp (f y).toLinearMap
  let w := fun y : U => (f y).symm (v y.val)
  have ca (b : D.F) : Continuous (fun y => A y b) :=
    cl ⟨Subtype.val,continuous_subtype_val⟩ (fun y : U => f y b)
      ((localContinuous D a b).comp
        ((p.continuous.comp continuous_subtype_val).subtype_mk (fun y : U => y.property)))
  have cw : Continuous w := reflectLinear A (fun y => (inj _).comp (f y).injective) ca w
    ((h.comp continuous_subtype_val).congr fun y =>
      congrArg (L y.val) ((f y).apply_symm_apply _).symm)
  have ct := e.continuousOn_symm.comp_continuous
    ((p.continuous.comp continuous_subtype_val).prodMk cw) (fun y : U => ⟨y.property,trivial⟩)
  apply ct.congr
  intro y
  change (⟨p y.val,e.symm (p y.val) (w y)⟩ : D.Total) = ⟨p y.val,v y.val⟩
  rw [← Trivialization.symmL_apply (R := ℝ) e y.property,← Trivialization.symm_continuousLinearEquivAt_eq' e y.property]
  exact congrArg (fun b => (⟨p y.val,b⟩ : D.Total)) ((f y).apply_symm_apply _)

lemma reflectTarget (D : VBundle ℝ Y) (p : C(X,Y))
    (L : ∀ x, E →ₗ[ℝ] D.E (p x)) (inj : ∀ x, Function.Injective (L x))
    (cl : ∀ b, Continuous (fun x => (⟨p x,L x b⟩ : D.Total)))
    (v : X → E) (h : Continuous (fun x => (⟨p x,L x (v x)⟩ : D.Total))) :
    Continuous v := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let e := chart D (p x)
  let U := p ⁻¹' e.baseSet
  have hx : x ∈ U := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply ContinuousOn.continuousAt _ ((e.open_baseSet.preimage p.continuous).mem_nhds hx)
  rw [continuousOn_iff_continuous_domRestrict]
  let f := fun y : U => (e.continuousLinearEquivAt ℝ (p y.val) y.property).toLinearEquiv
  let A := fun y : U => (f y).toLinearMap.comp (L y.val)
  apply reflectLinear A (fun y => (f y).injective.comp (inj _))
  · intro b
    exact (e.continuousOn.comp_continuous ((cl b).comp continuous_subtype_val)
      (fun y : U => e.mem_source.mpr y.property)).snd
  · exact (e.continuousOn.comp_continuous (h.comp continuous_subtype_val)
      (fun y : U => e.mem_source.mpr y.property)).snd
end Reflection

section Families
variable {X : Type} [TopologicalSpace X] {W Y : Manifold} {m : ℕ}

def tangentBundleData (W : Manifold) : VBundle ℝ W where
  F := V W.dim
  E := TangentSpace W.model

lemma tangentContinuous {u : W → V m} (hu : Embedded W u) {x : X → W}
    {a : ∀ z, Tangent W (x z)}
    (ha : Continuous (fun z => (⟨x z,a z⟩ : TangentBundle W.model W))) :
    Continuous (fun z => derivative W u (x z) (a z)) :=
  ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,V m)).continuous.snd.comp
    (hu.1.continuous_tangentMap (by simp))).comp ha

lemma pushedContinuous {u : W → V m} (hu : Embedded W u) {i : C(Y,W)} (hi : Embedding Y W i)
    {x : X → Y} {a : ∀ z, Tangent Y (x z)}
    (ha : Continuous (fun z => (⟨x z,a z⟩ : TangentBundle Y.model Y))) :
    Continuous (fun z => derivative W u (i (x z)) (push i (x z) (a z))) :=
  tangentContinuous (W := W) hu ((hi.1.1.continuous_tangentMap (by simp)).comp ha)

lemma splitFamily (W : Manifold) [CompactSpace W] {u : W → V m} (hu : Embedded W u)
    (x : C(X,W)) (r : C(X,V m)) :
    ∃ (a : ∀ z, Tangent W (x z)) (v : ∀ z, normal W u (x z)),
      (∀ z, splitVec W u (x z) (a z) (v z) = r z) ∧
      Continuous (fun z => (⟨x z,a z⟩ : TangentBundle W.model W)) ∧
      Continuous (fun z => (v z).val) := by
  choose a v eq using fun z => splitSurj W hu (x z) (r z)
  obtain ⟨p,hp,hk,ht⟩ := tangentProjection W u hu
  have ca : Continuous (fun z => derivative W u (x z) (a z)) := by
    apply ((p.continuous.comp x.continuous).matrix_mulVec r.continuous).congr
    intro z
    change p (x z) *ᵥ r z = _
    rw [← eq]
    unfold splitVec
    rw [Matrix.mulVec_add,ht,(hk _ _).mp (v z).property,add_zero]
  refine ⟨a,v,eq,?_,?_⟩
  · apply reflectSource (tangentBundleData W) x (fun z => derivative W u (x z))
      (fun z => hu.2.2 _) _ a ca
    intro Z _ q b hb
    exact tangentContinuous (W := W) hu hb
  · apply (r.continuous.sub ca).congr
    intro z
    change r z - derivative W u (x z) (a z) = _
    rw [← eq]
    unfold splitVec
    abel

lemma readPushed {u : W → V m} (hu : Embedded W u) {i : C(Y,W)} (hi : Embedding Y W i)
    (x : C(X,Y)) (a : ∀ z, Tangent Y (x z))
    (ha : Continuous (fun z => derivative W u (i (x z)) (push i (x z) (a z)))) :
    Continuous (fun z => (⟨x z,a z⟩ : TangentBundle Y.model Y)) := by
  let L := fun z => (derivative W u (i (x z))).comp (mfderiv Y.model W.model i (x z)).toLinearMap
  apply reflectSource (tangentBundleData Y) x L (fun z => (hu.2.2 _).comp (hi.1.2 _)) _ a ha
  intro Z _ q b hb
  exact pushedContinuous (W := W) (Y := Y) hu hi hb

end Families
section Continuity
variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
  {F : C(s.W,P × I)} {u : s.W → V m} {C : Collapse s u}
  {X : Type} [TopologicalSpace X]

lemma attachContinuous {v : X → (model T).Total} {w : X → V m}
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x => attach T m (v x) (w x)) := by
  let D := model T
  let E := VBundle.trivial ℝ P m
  have cp := (FiberBundle.continuous_proj D.F D.E).comp hv
  exact (FiberBundle.Prod.isInducing_diag D.F D.E E.F E.E).continuous_iff.mpr
    (hv.prodMk ((Trivial.homeomorphProd P E.F).symm.continuous.comp (cp.prodMk hw)))

def Along (J : Joined T F C) {Y : Type} [TopologicalSpace Y] (i : C(Y,s.W)) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (x : C(X,Y))
    (l : ∀ p, normal s.W u (i (x p))) (r : C(X,V R.b.ambient)) (q : C(X,V S.b.ambient))
    (z : C(X,V n)), Continuous (fun p => (l p).val) →
    Continuous (fun p => see T F (J.iso (i (x p))) (l p) (r p) (q p) (z p))

lemma alongLeft (J : Joined T F C) (hu : Embedded s.W u) : Along J s.i := by
  intro X _ x l r q z cl
  let := R.compact
  obtain ⟨a,v,eq,ca,cv⟩ := splitFamily R.M R.b.regular x r
  have cn := (idFamilies (P := P) R.b rfl x v).mp cv
  let y := R.f.comp x
  let w := fun p => R.b.iso (x p) (v p)
  have ct := (T.fromLeft_families y w q z).mpr ⟨cn,q.continuous,z.continuous⟩
  have cb := (T.targetFamilies y (fun p => T.fromLeft (y p) ((w p,q p),z p))).mp ct
  have cd := (pushedContinuous (W := s.W) hu s.left ca).neg.add cl
  apply (attachContinuous (T := T) cb cd).congr
  intro p
  rw [← eq p,J.left]
  unfold splitVec
  rw [map_neg]
  rfl

lemma alongRight (J : Joined T F C) (hu : Embedded s.W u) : Along J (s.j.comp s.shift) := by
  intro X _ x l r q z cl
  let := S.compact
  obtain ⟨a,v,eq,ca,cv⟩ := splitFamily S.M S.b.regular x q
  have cn := (idFamilies (P := P) S.b rfl x v).mp cv
  let y := S.f.comp x
  let w := fun p => S.b.iso (x p) (v p)
  have ct := (T.fromRight_families y w r z).mpr ⟨cn,r.continuous,z.continuous⟩
  have cb := (T.targetFamilies y (fun p => T.fromRight (y p) ((w p,r p),z p))).mp ct
  let path : C(X,I × S.M) := ⟨fun p => (1,s.shift (x p)),
    continuous_const.prodMk (s.shift.continuous.comp x.continuous)⟩
  have cm := (C.families path l).mp cl
  have cd := (pushedContinuous (W := s.W) hu s.right ca).add cm
  apply (attachContinuous (T := T) cb cd).congr
  intro p
  rw [← eq p]
  exact (J.right (x p) (l p) (r p) (a p) (v p) (z p)).symm

lemma stripTarget (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h)
    (p : C(X,I × M)) (v : ∀ x, (stabilized A R.b.extra).Fiber (R.f (edge a (p x).2)))
    (q : X → V S.b.ambient) (z : X → V n)
    (cv : Continuous (fun x => (stabilized A R.b.extra).point (R.f (edge a (p x).2)) (v x)))
    (cq : Continuous q) (cz : Continuous z) :
    Continuous (fun x => (⟨sweep h (p x),T.u.equiv (p x)
      ((T.D.equiv (R.f (edge a (p x).2)) (v x),q x),z x)⟩ : (model T).Total)) := by
  let f := baseMap R (faceMap a)
  let y := (projection M.carrier).comp p
  let N := T.D.model.pullback f
  let L := paddedModel N S.b.ambient n
  let w := fun x => T.D.equiv (R.f (edge a (p x).2)) (v x)
  have cd := (T.D.families (R.f.comp ((faceMap a).comp y)) v).mp cv
  have cn : Continuous (fun x => (⟨y x,w x⟩ : N.Total)) :=
    (inducing_pullbackTotalSpaceEmbedding T.D.model.F T.D.model.E f).continuous_iff.mpr
      (y.continuous.prodMk cd)
  have cl := (TransportData.paddedFamilies N S.b.ambient n y w q z).mpr ⟨cn,cq,cz⟩
  have cp : Continuous (fun x => (⟨p x,((w x,q x),z x)⟩ :
      (L.pullback (projection M.carrier)).Total)) :=
    (inducing_pullbackTotalSpaceEmbedding L.F L.E (projection M.carrier)).continuous_iff.mpr
      (p.continuous.prodMk cl)
  exact (Pullback.continuous_lift (model T).F (model T).E (sweep h)).comp
    (T.u.continuous.comp cp)

lemma alongStrip (J : Joined T F C) (hu : Embedded s.W u) : Along J (s.j.comp s.strip) := by
  intro X _ p l r q z cl
  let := R.compact
  let := S.compact
  let x := (projection M.carrier).comp p
  let y := (faceMap a).comp x
  let w := (faceMap b).comp x
  obtain ⟨r₁,v,er,cr,cv⟩ := splitFamily R.M R.b.regular y r
  obtain ⟨q₁,bv,eq,cq,cw⟩ := splitFamily S.M S.b.regular w q
  choose E hE using commonTangent s
  let r₂ : ∀ i, Tangent S.M (w i) := fun i => (E (x i)).symm (r₁ i)
  have ht (i : X) : tangentMap R.M.model s.W.model s.i ⟨y i,r₁ i⟩ =
      tangentMap S.M.model s.W.model s.j ⟨w i,r₂ i⟩ :=
    (hE _ _ _).mpr ((E _).apply_symm_apply _)
  have c₂ := readPushed hu s.right w r₂
    ((pushedContinuous hu s.left cr).congr fun i => congrArg (tangentValue s.W u) (ht i))
  let α := fun i => Real.cos (Real.pi*(p i).1.val/2)
  let β := fun i => Real.sin (Real.pi*(p i).1.val/2)
  have ca : Continuous α := by unfold α; fun_prop
  have cb : Continuous β := by unfold β; fun_prop
  let turn := fun i => tangentTurn _ (p i).1 (r₂ i,q₁ i)
  let Q := fun i => splitVec S.M S.b.emb (w i) (turn i).1 (bv i)
  have cQ : Continuous Q := by
    apply (((cb.smul (tangentContinuous (W := S.M) S.b.regular c₂)).add
      (ca.smul (tangentContinuous (W := S.M) S.b.regular cq))).add cw).congr
    intro i
    change _ = derivative S.M S.b.emb (w i) (β i • r₂ i + α i • q₁ i) + (bv i).val
    rw [map_add,map_smul,map_smul]
    rfl
  have cn := (idFamilies (P := P) R.b rfl y v).mp cv
  have ct := stripTarget T p (fun i => R.b.iso (y i) (v i)) Q z cn cQ z.continuous
  let path : C(X,I × S.M) := ⟨fun i => (1,s.strip (p i)),
    continuous_const.prodMk (s.strip.continuous.comp p.continuous)⟩
  have cm := (C.families path l).mp cl
  have cd := ((cb.smul (pushedContinuous hu s.right cq)).sub
    (ca.smul (pushedContinuous hu s.right c₂))).add cm
  apply (attachContinuous (T := T) ct cd).congr
  intro i
  rw [← er i,← eq i]
  refine Eq.trans ?_ (J.strip (p i).1 (x i) (l i) (r₁ i) (q₁ i) (v i) (bv i) (z i)
    (r₂ i) (ht i)).symm
  have he : derivative s.W u (s.j (w i)) (push s.j (w i) (turn i).2) =
      β i • derivative s.W u (s.j (w i)) (push s.j (w i) (q₁ i)) -
      α i • derivative s.W u (s.j (w i)) (push s.j (w i) (r₂ i)) := by
    change derivative s.W u (s.j (w i)) (push s.j (w i) (β i • q₁ i - α i • r₂ i)) = _
    unfold push
    rw [map_sub,map_smul,map_smul,map_sub,map_smul,map_smul]
  exact congrArg (fun a => attach T m
    ⟨sweep h (p i),T.u.equiv (p i) ((T.D.equiv (R.f (y i)) (R.b.iso (y i) (v i)),Q i),z i)⟩
    (a + (C.move (path i) (l i)).val)) he.symm

lemma alongCover {U V' Y : Type} [TopologicalSpace U] [TopologicalSpace V'] [TopologicalSpace Y]
    (J : Joined T F C) (i : C(U,Y)) (j : C(V',Y)) (k : C(Y,s.W))
    (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j) (cov : range i ∪ range j = univ)
    (ci : Along J (k.comp i)) (cj : Along J (k.comp j)) : Along J k := by
  intro X _ p l r q z cl
  let out := fun x => see T F (J.iso (k (p x))) (l x) (r x) (q x) (z x)
  have side {B : Type} [TopologicalSpace B] (f : C(B,Y))
      (hf : IsClosedEmbedding f) (h : Along J (k.comp f)) :
      ContinuousOn out (p ⁻¹' range f) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let D := p ⁻¹' range f
    let a : C(D,X) := ⟨Subtype.val,continuous_subtype_val⟩
    let b : C(D,range f) := ⟨fun x => ⟨p x.val,x.property⟩,
      (p.continuous.comp a.continuous).subtype_mk _⟩
    let e := hf.isEmbedding.toHomeomorph
    let y : C(D,B) := ⟨fun x => e.symm (b x),e.symm.continuous.comp b.continuous⟩
    have eq : f.comp y = p.comp a := ContinuousMap.ext fun x =>
      congrArg Subtype.val (e.apply_symm_apply (b x))
    have aux (d : C(D,Y)) (hd : d = f.comp y)
        (v : ∀ x, normal s.W u (k (d x))) (hv : Continuous (fun x => (v x).val)) :
        Continuous (fun x => see T F (J.iso (k (d x))) (v x)
          (r (a x)) (q (a x)) (z (a x))) := by
      subst d
      exact h y v (r.comp a) (q.comp a) (z.comp a) hv
    exact aux (p.comp a) eq.symm (fun x => l (a x)) (cl.comp a.continuous)
  have ho := (side i hi ci).union_of_isClosed (side j hj cj)
    (hi.isClosed_range.preimage p.continuous) (hj.isClosed_range.preimage p.continuous)
  rw [← preimage_union,cov,preimage_univ] at ho
  exact continuousOn_univ.mp ho

lemma joinedContinuous (J : Joined T F C) (hu : Embedded s.W u) :
    Along J (ContinuousMap.id s.W) := by
  let := R.compact
  let := S.compact
  have cj : Along J s.j := alongCover J s.strip s.shift s.j
    (s.strip.continuous.isClosedEmbedding s.inserted.injective)
    (s.shift.continuous.isClosedEmbedding s.shifted.injective)
    s.partition (alongStrip J hu) (alongRight J hu)
  have H : Along J (ContinuousMap.id s.W) := alongCover J s.i s.j (ContinuousMap.id s.W)
    (s.i.continuous.isClosedEmbedding s.left.2.injective)
    (s.j.continuous.isClosedEmbedding s.right.2.injective)
    s.cover (alongLeft J hu) cj
  exact @H
end Continuity
section Pad
variable {W : Manifold} {m d j n : ℕ}

def appendLinear (m d : ℕ) : (V m × V d) ≃ₗ[ℝ] V (m+d) :=
  LinearEquiv.ofBijective NormalBundles.join
    ⟨NormalBundles.join_inj,by
      intro v
      refine ⟨(fun k => v (Fin.castAdd d k),fun k => v (Fin.natAdd m k)),?_⟩
      funext k
      cases k using Fin.addCases <;> simp [NormalBundles.join]⟩

def fourBlocks (m d j n : ℕ) : (V m × V d × V j × V n) ≃ₗ[ℝ] V (m+(d+(j+n))) :=
  ((LinearEquiv.refl ℝ _).prodCongr (((LinearEquiv.refl ℝ _).prodCongr
    (appendLinear j n)).trans (appendLinear d _))).trans (appendLinear m _)

lemma normalBlocks [CompactSpace W] {u : W → V m} (hu : Embedded W u)
    (d j n : ℕ) (p : W) :
    ∃ e : (normal W u p × V d × V j × V n) ≃ₗ[ℝ]
        normal W (paddedEmbedding (W := W) u (d+(j+n))) p,
      ∀ l r q z, (e (l,r,q,z)).val = combine l.val r q z := by
  let N := normal W (paddedEmbedding (W := W) u (d+(j+n))) p
  let f := fourBlocks m d j n
  let g := (normal W u p).subtype.prodMap (LinearMap.id : Module.End ℝ (V d × V j × V n))
  have test (v : V m × V d × V j × V n) : f v ∈ N ↔ v.1 ∈ normal W u p :=
    (NormalBundles.padding W m u hu (d+(j+n))).2 p _ (Fin.append v.2.1 (Fin.append v.2.2.1 v.2.2.2))
  let L := (f.toLinearMap.comp g).codRestrict N (fun v => (test (g v)).mpr v.1.property)
  have inj : Function.Injective L := by
    intro v w h
    have he : g v = g w := f.injective (show f (g v) = f (g w) from congrArg (fun z : N => z.val) h)
    have h₁ : v.1.val = w.1.val := congrArg Prod.fst he
    have h₂ : v.2 = w.2 := congrArg (fun p : V m × V d × V j × V n => p.2) he
    exact Prod.ext (Subtype.ext h₁) h₂
  have sur : Function.Surjective L := by
    rintro ⟨y,hy⟩
    obtain ⟨v,rfl⟩ := f.surjective y
    exact ⟨(⟨v.1,(test v).mp hy⟩,v.2),rfl⟩
  exact ⟨LinearEquiv.ofBijective L ⟨inj,sur⟩,fun _ _ _ _ => rfl⟩

end Pad

section Inverse
variable {W : Manifold} {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Add the orthogonal tangent projection as an extra coordinate to
reduce continuity of the inverse to reflection from a fixed space. -/
lemma normalReflect [CompactSpace W] {u : W → V d} (hu : Embedded W u)
    (D : VBundle ℝ Y) (x : C(X,W)) (y : C(X,Y))
    (e : ∀ z, normal W u (x z) ≃ₗ[ℝ] D.E (y z))
    (ce : ∀ v : ∀ z, normal W u (x z), Continuous (fun z => (v z).val) →
      Continuous (fun z => (⟨y z,e z (v z)⟩ : D.Total)))
    (v : ∀ z, normal W u (x z))
    (h : Continuous (fun z => (⟨y z,e z (v z)⟩ : D.Total))) :
    Continuous (fun z => (v z).val) := by
  obtain ⟨p,hp,hk,_⟩ := tangentProjection W u hu
  let P := fun z => (p (x z)).mulVecLin
  let N := fun z => (LinearMap.id - P z).codRestrict (normal W u (x z)) (by
    intro w
    apply (hk _ _).mpr
    change p (x z) *ᵥ (w - p (x z) *ᵥ w) = 0
    rw [mulVec_sub,mulVec_mulVec,hp,sub_self])
  let B := VBundle.trivial ℝ Y d
  let L : ∀ z, V d →ₗ[ℝ] (D.sum B).E (y z) :=
    fun z => ((e z).toLinearMap.comp (N z)).prod (P z)
  have inj (z) : Function.Injective (L z) := by
    intro a b he
    have hn := congrArg Subtype.val ((e z).injective (show e z (N z a) = e z (N z b)
      from congrArg Prod.fst he))
    have he' : P z a = P z b := congrArg Prod.snd he
    change a - P z a = b - P z b at hn
    rw [he'] at hn
    simpa using congrArg (· + P z b) hn
  have cp (a : V d) : Continuous (fun z => P z a) :=
    (p.continuous.comp x.continuous).matrix_mulVec continuous_const
  have cl (a : V d) : Continuous (fun z => (⟨y z,L z a⟩ : (D.sum B).Total)) :=
    (FiberBundle.Prod.isInducing_diag D.F D.E B.F B.E).continuous_iff.mpr
      ((ce (fun z => N z a) (continuous_const.sub (cp a))).prodMk
        ((Trivial.homeomorphProd Y B.F).symm.continuous.comp (y.continuous.prodMk (cp a))))
  apply reflectTarget (D.sum B) y L inj cl
  have hz (z) : P z (v z).val = 0 := (hk _ _).mp (v z).property
  have hn (z) : N z (v z).val = v z := Subtype.ext
    (show (v z).val - P z (v z).val = (v z).val by rw [hz,sub_zero])
  apply (FiberBundle.Prod.isInducing_diag D.F D.E B.F B.E).continuous_iff.mpr
  exact (h.congr (fun z => congrArg (fun w => (⟨y z,e z w⟩ : D.Total)) (hn z).symm)).prodMk
    ((Trivial.homeomorphProd Y B.F).symm.continuous.comp
      (y.continuous.prodMk (continuous_const.congr (fun z => (hz z).symm))))
end Inverse

section Geometric
variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
  {F : C(s.W,P × I)} {u : s.W → V m} {C : Collapse s u}
  {X : Type} [TopologicalSpace X]

lemma geometric (J : Joined T F C) (hu : Embedded s.W u) : Nonempty (Geometric J) := by
  let := s.compact
  let f := padded R S (W := s.W) u
  have hf : Embedded s.W f := (NormalBundles.padding s.W m u hu (padSize R S)).1
  choose e he using normalBlocks hu R.b.ambient S.b.ambient n
  let g := fun p => (e p).symm.trans (J.iso p)
  have forward {X : Type} [TopologicalSpace X] (x : C(X,s.W))
      (v : ∀ z, normal s.W f (x z)) (hv : Continuous (fun z => (v z).val)) :
      Continuous (fun z => (⟨(F (x z)).1,g (x z) (v z)⟩ : (extended T m).Total)) := by
    let w := fun z => (e (x z)).symm (v z)
    let D := fourBlocks m R.b.ambient S.b.ambient n
    have hw : Continuous (fun z => ((w z).1.val,(w z).2)) := by
      apply (D.symm.toLinearMap.continuous_of_finiteDimensional.comp hv).congr
      intro z
      apply D.injective
      change D (D.symm (v z).val) = _
      rw [LinearEquiv.apply_symm_apply]
      exact (congrArg Subtype.val ((e (x z)).apply_symm_apply (v z))).symm.trans
        (he (x z) (w z).1 (w z).2.1 (w z).2.2.1 (w z).2.2.2)
    exact joinedContinuous J hu x (fun z => (w z).1)
      ⟨_,hw.snd.fst⟩ ⟨_,hw.snd.snd.fst⟩ ⟨_,hw.snd.snd.snd⟩ hw.fst
  refine ⟨⟨g,?_,?_⟩⟩
  · intro p l r q z
    change (e p ((J.iso p).symm (J.iso p (l,r,q,z)))).val = _
    rw [LinearEquiv.symm_apply_apply,he]
  · intro X _ x v
    exact ⟨forward x v,normalReflect hf (extended T m) x (ContinuousMap.fst.comp (F.comp x))
      (fun z => g (x z)) (forward x) v⟩
end Geometric

section ConstantRank
open Transport
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {r : ℕ}

/-- Chartwise reflection for bundle injections with varying base. -/
lemma reflectBundle {Z : Type} [TopologicalSpace Z] (D : VBundle ℝ X) (E : VBundle ℝ Y)
    (x : C(Z,X)) (y : C(Z,Y)) (g : ∀ z, D.E (x z) ≃ₗ[ℝ] E.E (y z))
    (cg : ∀ {U : Type} [TopologicalSpace U] (p : C(U,Z)) (v : ∀ i, D.E (x (p i))),
      Continuous (fun i => (⟨x (p i),v i⟩ : D.Total)) →
      Continuous (fun i => (⟨y (p i),g (p i) (v i)⟩ : E.Total)))
    (v : ∀ z, D.E (x z))
    (h : Continuous (fun z => (⟨y z,g z (v z)⟩ : E.Total))) :
    Continuous (fun z => (⟨x z,v z⟩ : D.Total)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let a := x z
  let e := chart D a
  let U := x ⁻¹' e.baseSet
  have hz : z ∈ U := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply ContinuousOn.continuousAt _ ((e.open_baseSet.preimage x.continuous).mem_nhds hz)
  rw [continuousOn_iff_continuous_domRestrict]
  let p : C(U,Z) := ⟨Subtype.val,continuous_subtype_val⟩
  let f := fun i : U => localFrame D a (x i.val) i.property
  let A := fun i : U => ((f i).trans (g i.val)).toLinearMap
  let w := fun i : U => (f i).symm (v i.val)
  have cw : Continuous w := by
    apply reflectTarget E (y.comp p) A (fun i => (g _).injective.comp (f i).injective)
    · intro b
      exact cg p (fun i => f i b) ((localContinuous D a b).comp
        ((x.continuous.comp p.continuous).subtype_mk (fun i : U => i.property)))
    · exact (h.comp p.continuous).congr fun i =>
        congrArg (fun b => (⟨y i.val,g i.val b⟩ : E.Total)) ((f i).apply_symm_apply _).symm
  have ct := e.continuousOn_symm.comp_continuous
    ((x.continuous.comp continuous_subtype_val).prodMk cw) (fun i : U => ⟨i.property,trivial⟩)
  apply ct.congr
  intro i
  change (⟨x i.val,e.symm (x i.val) (w i)⟩ : D.Total) = ⟨x i.val,v i.val⟩
  rw [← Trivialization.symmL_apply (R := ℝ) e i.property,
    ← Trivialization.symm_continuousLinearEquivAt_eq' e i.property]
  exact congrArg (fun b => (⟨x i.val,b⟩ : D.Total)) ((f i).apply_symm_apply _)

def levelProjection (f : C(X,Y)) (s : C(X,ℕ)) (j : ℕ) : C(Level s j,Y) :=
  ⟨fun x => f x.val,f.continuous.comp continuous_subtype_val⟩

lemma fixedPlane (D : VBundle ℝ Y) (f : C(X,Y)) (hd : D.rank = r) :
    ∃ B : PlaneBundle ℝ X, (∀ x, B.rank x = r) ∧
      B.part r = D.pullback (levelProjection f B.rank r) := by
  let a := ContinuousMap.const X r
  let part := fun j => if j = r then D.pullback (levelProjection f a j)
    else VBundle.trivial ℝ (Level a j) j
  have dim (j) : (part j).rank = j := by
    unfold part
    split
    · rename_i h
      exact hd.trans h.symm
    · change Module.finrank ℝ (V j) = j
      simp [V]
  exact ⟨⟨a,part,dim⟩,fun _ => rfl,ite_eq_left rfl⟩

lemma liftLevel (D : VBundle ℝ Y) (f : C(X,Y)) (B : VBundle ℝ X) (h : B = D.pullback f) :
    ∃ l : ∀ x, B.E x ≃ₗ[ℝ] D.E (f x),
    ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,X)) (v : ∀ z, B.E (p z)),
      Continuous (fun z => (⟨p z,v z⟩ : B.Total)) →
      Continuous (fun z => (⟨f (p z),l (p z) (v z)⟩ : D.Total)) := by
  subst B
  exact ⟨fun _ => LinearEquiv.refl ℝ _,fun _ _ h => (Pullback.continuous_lift D.F D.E f).comp h⟩

lemma orientLevel (B : PlaneBundle ℝ X) (hr : ∀ x, B.rank x = r)
    (o : FrameOrientation (B.part r)) :
    ∃ a : B.Orientation, a r = o := by
  have empty (j : ℕ) (hj : j ≠ r) : IsEmpty (Level B.rank j) :=
    ⟨fun x => hj (x.property.symm.trans (hr x.val))⟩
  have aux (j : ℕ) : ∃ a : FrameOrientation (B.part j), ∀ h : j = r, HEq a o := by
    by_cases h : j = r
    · subst j
      exact ⟨o,fun _ => HEq.rfl⟩
    let := empty j h
    exact ⟨⟨fun x => isEmptyElim x,fun x => isEmptyElim x⟩,fun e => (h e).elim⟩
  choose a ha using aux
  exact ⟨a,eq_of_heq (ha _ rfl)⟩

lemma relativeSign {U : Type} [AddCommGroup U] [Module ℝ U] (D : VBundle ℝ Y)
    (o : FrameOrientation D) (y : Y) (b : Module.Basis (Fin r) ℝ D.F)
    (a : Module.Basis (Fin r) ℝ U) (l : U ≃ₗ[ℝ] D.E y)
    (s : ℝ) (hs : |s| = 1) (e : D.F ≃ₗ[ℝ] D.E y)
    (he : ∀ i, e (b i) = l (a i)) (ho : Positive o y e ↔ s = 1)
    (g : D.F ≃ₗ[ℝ] D.E y) :
    Positive o y g ↔ polarity (a.toMatrix (b.map (g.trans l.symm))).det = s := by
  let h := g.trans e.symm
  have ep : h.trans e = g := by ext; simp [h]
  have H := changePositive o y e h
  rw [ep,ho] at H
  have eq : a.toMatrix (b.map (g.trans l.symm)) = LinearMap.toMatrix b b h.toLinearMap := by
    have ea : a = b.map (e.trans l.symm) := by
      ext i
      simp [he]
    rw [ea]
    ext i j
    simp [Module.Basis.toMatrix_apply,LinearMap.toMatrix_apply,h]
  rw [eq,LinearMap.det_toMatrix,H]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl | rfl <;>
    unfold polarity <;> split <;> norm_num <;> first | assumption | exact le_of_not_gt (by assumption)

lemma planeFamilies (B : PlaneBundle ℝ X) (D : VBundle ℝ Y) (f : C(X,Y))
    (e : ∀ x, B.Fiber x ≃ₗ[ℝ] D.E (f x))
    (ce : ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,X)) (v : ∀ z, B.Fiber (p z)),
      Continuous (fun z => B.point (p z) (v z)) →
      Continuous (fun z => (⟨f (p z),e (p z) (v z)⟩ : D.Total)))
    {Z : Type} [TopologicalSpace Z] (p : C(Z,X)) (v : ∀ z, B.Fiber (p z)) :
    Continuous (fun z => B.point (p z) (v z)) ↔
      Continuous (fun z => (⟨f (p z),e (p z) (v z)⟩ : D.Total)) := by
  refine ⟨ce p v,?_⟩
  intro hv
  let s := B.rank.comp p
  apply local_rank s
  intro k
  let a : C(Level s k,Level B.rank k) :=
    ⟨fun z => ⟨p z.val,z.property⟩,(p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let b : C(Level s k,X) := ⟨fun z => p z.val,p.continuous.comp continuous_subtype_val⟩
  let L := fun z => atLevel B k (a z)
  let g := fun z => (L z).symm.trans (e (b z))
  apply (level_cont B k a (fun z => v z.val)).mpr
  apply reflectBundle (B.part k) D a (f.comp b) g
  · intro U _ q w hw
    apply ce (b.comp q) (fun i => (L (q i)).symm (w i))
    apply (level_cont B k (a.comp q) (fun i => (L (q i)).symm (w i))).mpr
    exact hw.congr fun i => congrArg (fun t => (⟨a (q i),t⟩ : (B.part k).Total))
      ((L (q i)).apply_symm_apply _).symm
  · apply (hv.comp continuous_subtype_val).congr
    intro z
    exact congrArg (fun w => (⟨f (b z),e (b z) w⟩ : D.Total))
      ((L z).symm_apply_apply _).symm

def dropZero (A : Oriented X) (r : ℕ) (p : Level A.bundle.rank r) :
    (stabilized A 0).Fiber p.val ≃ₗ[ℝ] (A.bundle.part r).E p :=
  (readBlock A 0 r p).trans (LinearEquiv.prodUnique (M₂ := V 0))

def zeroBasis (B : PlaneBundle ℝ X) (r : ℕ) :=
  (orderedProd (Module.finBasis ℝ (B.part r).F) (Pi.basisFun ℝ (Fin 0))).map
    (LinearEquiv.prodUnique (R := ℝ) (M := (B.part r).F) (M₂ := V 0))

lemma dropFrame (A : Oriented X) (p : Level A.bundle.rank r)
    (h : (A.bundle.part (A.bundle.rank p.val)).rank + 0 = r)
    (k : (A.bundle.part r).rank + 0 = r) (i : Fin r) :
    let a := ((blockFrame A 0 p.val).reindex finSumFinEquiv).reindex (finCongr h)
    let u := (VectorBundle.continuousLinearEquivAt ℝ (A.bundle.part r).F
      (A.bundle.part r).E p).symm.toLinearEquiv
    dropZero A r p (a i) = u (((zeroBasis A.bundle r).reindex (finCongr k)) i) := by
  let j := (finCongr k).symm i
  have eq := DFunLike.congr_fun (modelFrame A 0 r p (h.trans k.symm)) (modelBasis A 0 r j)
  simp only [LinearEquiv.trans_apply,Module.Basis.equiv_apply,
    Module.Basis.reindex_apply,finCongr_symm,finCongr_apply] at eq
  have castEq : Fin.cast (h.trans k.symm).symm j = Fin.cast h.symm i := by
    apply Fin.ext
    rfl
  change readBlock A 0 r p ((blockFrame A 0 p.val) (finSumFinEquiv.symm (Fin.cast (h.trans k.symm).symm j))) = _ at eq
  rw [castEq] at eq
  dsimp only
  simp only [Module.Basis.reindex_apply,zeroBasis,Module.Basis.map_apply]
  exact congrArg Prod.fst eq

lemma representModel (D : VBundle ℝ Y) (o : FrameOrientation D)
    (b : Module.Basis (Fin r) ℝ D.F) (f : C(X,Y)) :
    ∃ (A : Oriented X) (e : ∀ p, (stabilized A 0).Fiber p ≃ₗ[ℝ] D.E (f p))
      (size : ∀ p, (A.bundle.part (A.bundle.rank p)).rank + 0 = r),
      (∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,X)) (v : ∀ z, (stabilized A 0).Fiber (p z)),
        Continuous (fun z => (stabilized A 0).point (p z) (v z)) ↔
        Continuous (fun z => (⟨f (p z),e (p z) (v z)⟩ : D.Total))) ∧
      ∀ p (g : D.F ≃ₗ[ℝ] D.E (f p)), Positive o (f p) g ↔ polarity
        ((((blockFrame A 0 p).reindex finSumFinEquiv).reindex (finCongr (size p))).toMatrix
          (b.map (g.trans (e p).symm))).det = chartSign A p := by
  have hd : D.rank = r := by
    change Module.finrank ℝ D.F = r
    rw [Module.finrank_eq_card_basis b,Fintype.card_fin]
  obtain ⟨B,hr,hB⟩ := fixedPlane D f hd
  let y := levelProjection f B.rank r
  obtain ⟨l,cl⟩ := liftLevel D y (B.part r) hB
  have k : (B.part r).rank + 0 = r := B.dimension r
  let m := b.equiv ((zeroBasis B r).reindex (finCongr k)) (Equiv.refl _)
  obtain ⟨ori,ho⟩ := induceOrientation (B.part r) D o y m l cl
  obtain ⟨a,ha⟩ := orientLevel B hr ori
  let A : Oriented X := ⟨B,a⟩
  let j : C(X,Level B.rank r) := ⟨fun x => ⟨x,hr x⟩,continuous_id.subtype_mk _⟩
  let e := fun x => (dropZero A r (j x)).trans (l (j x))
  have sz (x : X) : (B.part (B.rank x)).rank + 0 = r := (B.dimension _).trans (hr x)
  refine ⟨A,e,sz,?_,?_⟩
  · intro Z _ p v
    apply planeFamilies (stabilized A 0) D f e
    intro U _ q w hw
    apply cl (j.comp q) (fun i => dropZero A r (j (q i)) (w i))
    let C := VBundle.trivial ℝ (Level B.rank r) 0
    exact ((FiberBundle.Prod.isInducing_diag (B.part r).F (B.part r).E C.F C.E).continuous.comp
      (readBlockContinuous A 0 r (j.comp q) w hw)).fst
  · intro x g
    let u := (VectorBundle.continuousLinearEquivAt ℝ (B.part r).F
      (B.part r).E (j x)).symm.toLinearEquiv
    let E := (m.trans u).trans (l (j x))
    have h0 : Positive ori (j x) u ↔ chartSign A x = 1 := by
      rw [← ha]
      exact chartPositive A r (j x)
    refine relativeSign D o _ b _ (e x) _ (by unfold chartSign; dsimp only; split <;> simp) E ?_
      ((ho (j x) u).symm.trans h0) g
    intro i
    have hm : m (b i) = ((zeroBasis B r).reindex (finCongr k)) i :=
      Module.Basis.equiv_apply _ _ _ _
    change l (j x) (u (m (b i))) = l (j x) _
    rw [hm]
    exact congrArg (l (j x)) (dropFrame A (j x) (sz x) k i).symm

end ConstantRank

section TargetConstruction
variable {n : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h)

lemma targetExists (m : ℕ) : Nonempty (Target T m) := by
  let o := addOrientation (model T) T.right m
  let b' := orderedProd (padBasis S T.E T.b R.b.ambient) (Pi.basisFun ℝ (Fin m))
  obtain ⟨ξ,e,sz,hc,hs⟩ := representModel (extended T m) o b' (ContinuousMap.fst : C(P × I,P))
  refine ⟨⟨ξ,0,e,?_,sz,?_⟩⟩
  · intro Z _ p v
    exact hc p v
  · intro p g
    exact (addPositive (model T) T.right m p.1 g).symm.trans
      (hs p (g.prodCongr (LinearEquiv.refl ℝ _)))
end TargetConstruction

section Assembly
open Transport
variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
  {F : C(s.W,P × I)} {u : s.W → V m} {C : Collapse s u}
  {J : Joined T F C}

def finalIso (G : Geometric J) (D : Target T m) (p : s.W) :=
  (G.iso p).trans (D.eqv (F p)).symm

lemma finalFamilies (G : Geometric J) (D : Target T m)
    {X : Type} [TopologicalSpace X] (x : C(X,s.W))
    (v : ∀ z, normal s.W (padded R S (W := s.W) u) (x z)) :
    Continuous (fun z => (v z).val) ↔ Continuous (fun z =>
      (stabilized D.ξ D.extra).point (F (x z)) (finalIso G D (x z) (v z))) := by
  refine (G.families x v).trans (Iff.trans ?_
    (D.families (F.comp x) (fun z => finalIso G D (x z) (v z))).symm)
  apply (congrArg Continuous _).to_iff
  funext z
  exact congrArg (fun w => (⟨(F (x z)).1,w⟩ : (extended T m).Total))
    ((D.eqv (F (x z))).apply_symm_apply (G.iso (x z) (v z))).symm

lemma finalSize [ConnectedSpace P] (D : Target T m) (hm : Even m) (F : C(s.W,P × I)) (p : s.W) :
    m + padSize R S = s.W.dim + ((D.ξ.bundle.part (D.ξ.bundle.rank (F p))).rank + D.extra) := by
  rw [D.ξ.bundle.dimension,s.dim,R.dim]
  exact (targetDimensions hm D (F p)).1

def TangentFirst [ConnectedSpace P] (G : Geometric J) (D : Target T m)
    (hm : Even m) (o : GEO12.Orientation s.W) : Prop :=
  ∀ p (b : Frame s.W p),
    let nc := ((blockFrame D.ξ D.extra (F p)).map (finalIso G D p).symm).reindex finSumFinEquiv
    o.sign p b * chartSign D.ξ (F p) =
      polarity (ordered (finalSize D hm F p)
        (derivative s.W (padded R S (W := s.W) u) p) b nc).det

lemma assembleRealization [ConnectedSpace P] (G : Geometric J) (D : Target T m)
    (hm : Even m) (hu : Embedded s.W u) (o : GEO12.Orientation s.W)
    (ht : TangentFirst G D hm o) : Nonempty (Realization T F o) := by
  let := s.compact
  let f := padded R S (W := s.W) u
  let B := (stabilized D.ξ D.extra).pullback F
  have forward : Continuous (fun p : {z : s.W × V (m + padSize R S) // z.2 ∈ normal s.W f z.1} =>
      (stabilized D.ξ D.extra).point (F p.val.1) (finalIso G D p.val.1 ⟨p.val.2,p.property⟩)) :=
    (finalFamilies (X := {z : s.W × V (m + padSize R S) // z.2 ∈ normal s.W f z.1}) G D ⟨fun p => p.val.1,continuous_subtype_val.fst⟩
      (fun p => ⟨p.val.2,p.property⟩)).mp continuous_subtype_val.snd
  have inverse : Continuous (fun p : B.Total =>
      ((finalIso G D (B.proj p)).symm (B.vector p)).val) := by
    let x : C(B.Total,s.W) := ⟨B.proj,proj_cont B⟩
    apply (finalFamilies G D x (fun p => (finalIso G D (x p)).symm (B.vector p))).mpr
    have cb : Continuous (fun p : B.Total => B.point (B.proj p) (B.vector p)) :=
      continuous_id.congr fun p => (point_vector B p).symm
    have cp := (pull_cont (stabilized D.ξ D.extra) F x x.continuous B.vector).mp cb
    exact cp.congr fun p => congrArg ((stabilized D.ξ D.extra).point (F (x p)))
      ((finalIso G D (x p)).apply_symm_apply _).symm
  let Iden : Identification s.W o D.ξ F :=
    ⟨_,f,(NormalBundles.padding s.W m u hu (padSize R S)).1,D.extra,
      finalSize D hm F,finalIso G D,forward,inverse,ht⟩
  have eval (p : s.W) (l : normal s.W u p) (r : V R.b.ambient) (q : V S.b.ambient) (z : V n) :
      Reads T D Iden rfl rfl p (combine l.val r q z) (see T F (J.iso p) l r q z) := by
    let w := J.iso p (l,r,q,z)
    refine ⟨(G.iso p).symm w,G.reads p l r q z,?_⟩
    change (⟨(F p).1,D.eqv (F p) ((D.eqv (F p)).symm
      (G.iso p ((G.iso p).symm w)))⟩ : (extended T m).Total) = ⟨(F p).1,w⟩
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  refine ⟨⟨m,hm,u,hu,C,D,Iden,rfl,fun _ => rfl,fun p => (targetDimensions hm D p).1,
    fun p => (targetDimensions hm D p).2,rfl,?_,?_,?_⟩⟩
  · intro x l r v q z
    exact (J.left x l r v q z) ▸ eval _ l (splitVec R.M R.b.emb x r v) q z
  · intro y l r q w z
    exact (J.right y l r q w z) ▸ eval _ l r (splitVec S.M S.b.emb y q w) z
  · intro t x l r q v w z r' ht
    have eq := J.strip t x l r q v w z r' ht
    have h0 := eval (s.j (s.strip (t,x))) l (splitVec R.M R.b.emb (edge a x) r v)
      (splitVec S.M S.b.emb (edge b x) q w) z
    rw [eq] at h0
    dsimp only
    rw [add_comm (_ • q)]
    exact h0

end Assembly

/-- It suffices to check the tangent-first sign of the explicit exchange. -/
def ExchangeOrientation : Prop :=
  ∀ {P M : Manifold} [ConnectedSpace P] [CompactSpace P] [CompactSpace M]
    {n m : ℕ} {A B : Oriented (cylinder P)}
    {R : Representative n A} {S : Representative n B}
    {a : Face M R.M} {b : Face M S.M}
    {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
    {s : Stack a b c d} {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
    {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
    {F : C(s.W,P × I)} {u : s.W → V m} {C : Collapse s u}
    {J : Joined T F C}
    (G : Geometric J) (D : Target T m) (hm : Even m), Embedded s.W u →
    ∀ o : GEO12.Orientation s.W, Agrees R s.i o (s.dim.trans R.dim) →
      Agrees S s.j o (s.dim.trans R.dim) → TangentFirst G D hm o

section Signs
open Transport
open scoped Classical

lemma orderResize {W : Manifold} {m r k : ℕ} {x : W}
    (L : Tangent W x →ₗ[ℝ] V m) (h : m = W.dim + r) (e : r = k)
    (b : Frame W x) (c : Module.Basis (Fin r) ℝ (perp (LinearMap.range L))) :
    ordered h L b c = ordered (h.trans (congrArg (W.dim + ·) e)) L b
      (c.reindex (finCongr e)) := by
  subst k
  simp

lemma signPair {a b : ℝ} (ha : |a| = 1) (hb : |b| = 1) :
    a = b ↔ (a = 1 ↔ b = 1) := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ha with rfl | rfl <;>
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hb with rfl | rfl <;> norm_num

lemma signCancel {a b : ℝ} (ha : |a| = 1) (hb : |b| = 1) :
    a*b = 1 ↔ a = b := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ha with rfl | rfl <;>
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hb with rfl | rfl <;> norm_num

variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
  {F : C(s.W,P × I)} {u : s.W → V m} {C : Collapse s u}
  {J : Joined T F C} (G : Geometric J) (D : Target T m)
  [ConnectedSpace P] (hm : Even m) (o : GEO12.Orientation s.W)

def mappedFrame (p : s.W) (g : (model T).F ≃ₗ[ℝ] (model T).E (F p).1) :
    FrameAt T u p :=
  (fullFrame T m).map ((g.prodCongr (LinearEquiv.refl ℝ _)).trans (G.iso p).symm)

def reference (p : s.W) : FrameAt T u p :=
  (((blockFrame D.ξ D.extra (F p)).map (finalIso G D p).symm).reindex finSumFinEquiv).reindex
    (finCongr (D.size (F p)))

omit [ConnectedSpace P] in
/-- In normal coordinates a lifted frame has the given sign precisely
when the model frame has it. The auxiliary basis stays in its last block. -/
lemma chartCriterion (D : Target T m) {N : Type} [AddCommGroup N] [Module ℝ N]
    (sign : Module.Basis (Fin (totalRank T m)) ℝ N → ℝ)
    (unit : ∀ c, |sign c| = 1)
    (change : ∀ a b, sign b = polarity (a.toMatrix b).det * sign a)
    (p : cylinder P) {k : ℕ} (stage : k = D.extra)
    (iso : N ≃ₗ[ℝ] (stabilized D.ξ k).Fiber p)
    (g : (model T).F ≃ₗ[ℝ] (model T).E p.1) :
    sign ((((blockFrame D.ξ k p).map iso.symm).reindex finSumFinEquiv).reindex
      (finCongr ((congrArg (_ + ·) stage).trans (D.size p)))) = chartSign D.ξ p ↔
    (Positive T.right p.1 g ↔ sign ((fullFrame T m).map
      ((g.prodCongr (LinearEquiv.refl ℝ _)).trans
        (((iso.trans (stageIso D.ξ p stage)).trans (D.eqv p)).symm))) = 1) := by
  subst k
  let a := (((blockFrame D.ξ D.extra p).map iso.symm).reindex finSumFinEquiv).reindex
    (finCongr (D.size p))
  let b := (fullFrame T m).map ((g.prodCongr (LinearEquiv.refl ℝ _)).trans
    ((iso.trans (D.eqv p)).symm))
  change sign a = chartSign D.ξ p ↔ (Positive T.right p.1 g ↔ sign b = 1)
  have cmp : Positive T.right p.1 g ↔ polarity (a.toMatrix b).det = chartSign D.ξ p := by
    have eq : a.toMatrix b = (((blockFrame D.ξ D.extra p).reindex finSumFinEquiv).reindex
        (finCongr (D.size p))).toMatrix
          ((fullFrame T m).map ((g.prodCongr (LinearEquiv.refl ℝ _)).trans (D.eqv p).symm)) := by
      ext i j
      simp [Module.Basis.toMatrix_apply,a,b]
      erw [iso.apply_symm_apply]
    rw [eq]
    exact D.sign p g
  have hp : |polarity (a.toMatrix b).det| = 1 := by unfold polarity; split <;> simp
  have hs : |chartSign D.ξ p| = 1 := by unfold chartSign; dsimp only; split <;> simp
  rw [cmp,change a b,signCancel hp (unit a)]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hp with h|h <;>
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with k|k <;>
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (unit a) with l|l <;>
    rw [h,k,l] <;> norm_num

def Test (p : s.W) : Prop :=
  ∀ b : Frame s.W p, o.sign p b * chartSign D.ξ (F p) =
    polarity (ordered (finalSize D hm F p)
      (derivative s.W (padded R S (W := s.W) u) p) b
      (((blockFrame D.ξ D.extra (F p)).map (finalIso G D p).symm).reindex finSumFinEquiv)).det

structure SignData (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h)
    (u : s.W → V m) (o : GEO12.Orientation s.W) [ConnectedSpace P] where
  sign : ∀ p, FrameAt T u p → ℝ
  unit : ∀ p c, |sign p c| = 1
  orderedSign : ∀ p b c, o.sign p b * sign p c =
    polarity (ordered (uniformSize T m) (derivative s.W (padded R S (W := s.W) u) p) b c).det
  change : ∀ p a c, sign p c = polarity (a.toMatrix c).det * sign p a
  continuous : ∀ (Z : Type) [TopologicalSpace Z] (q : Z → s.W), Continuous q →
    ∀ c : ∀ z, FrameAt T u (q z), (∀ i, Continuous fun z => (c z i).val) →
      Continuous fun z => sign (q z) (c z)

lemma makeSign (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h)
    (o : GEO12.Orientation s.W) (hu : Embedded s.W u) :
    Nonempty (SignData T u o) := by
  let := s.compact
  have hf := (NormalBundles.padding s.W m u hu (padSize R S)).1
  obtain ⟨sign,unit,ord,ch,ct⟩ :=
    (NormalBundles.induced s.W o _ _ hf).1 _ (uniformSize T m)
  exact ⟨⟨sign,unit,ord,ch,ct⟩⟩

variable (data : SignData T u o)

include data in
lemma testIff (p : s.W) (g : (model T).F ≃ₗ[ℝ] (model T).E (F p).1) :
    Test G D hm o p ↔ (Positive T.right (F p).1 g ↔ data.sign p (mappedFrame G p g) = 1) := by
  have iff : Test G D hm o p ↔ data.sign p (reference G D p) = chartSign D.ξ (F p) := by
    have aux (b : Frame s.W p) :
        o.sign p b * data.sign p (reference G D p) =
          polarity (ordered (finalSize D hm F p)
            (derivative s.W (padded R S (W := s.W) u) p) b
            (((blockFrame D.ξ D.extra (F p)).map (finalIso G D p).symm).reindex finSumFinEquiv)).det := by
      rw [orderResize _ _ (D.size (F p))]
      exact data.orderedSign p b _
    constructor
    · intro h
      let b : Frame s.W p := Pi.basisFun ℝ _
      have nz : o.sign p b ≠ 0 := by
        intro hz
        have := o.unit p b
        simp [hz] at this
      exact mul_left_cancel₀ nz ((aux b).trans (h b).symm)
    · intro h b
      rw [← h]
      exact aux b
  refine iff.trans ?_
  have hc := chartCriterion D (data.sign p) (data.unit p) (data.change p)
    (F p) rfl (finalIso G D p) g
  have eq : ((finalIso G D p).trans (stageIso D.ξ (F p) rfl)).trans (D.eqv (F p)) = G.iso p := by
    apply LinearEquiv.ext
    intro v
    exact (D.eqv (F p)).apply_symm_apply _
  rw [eq] at hc
  exact hc

include data in
lemma testContinuous : Continuous (fun p => decide (Test G D hm o p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let E := model T
  let f : C(s.W,P) := ContinuousMap.fst.comp F
  let a := f p
  let U := f ⁻¹' (chart E a).baseSet
  have hp : p ∈ U := FiberBundle.mem_baseSet_trivializationAt E.F E.E a
  apply ContinuousOn.continuousAt _
    (((chart E a).open_baseSet.preimage f.continuous).mem_nhds hp)
  rw [continuousOn_iff_continuous_domRestrict]
  let i : C(U,s.W) := ⟨Subtype.val,continuous_subtype_val⟩
  let g := fun x : U => localFrame E a (f x.val) x.property
  have cg (v : E.F) : Continuous fun x => (⟨f (i x),g x v⟩ : E.Total) :=
    (localContinuous E a v).comp ((f.continuous.comp i.continuous).subtype_mk
      (fun x : U => x.property))
  have c1 := signContinuous T.right (f.comp i) g cg
  let c := fun x : U => mappedFrame G (i x) (g x)
  have cc (k) : Continuous (fun x => (c x k).val) := by
    apply (G.families i (fun x => c x k)).mpr
    let v := fullFrame T m k
    apply (attachContinuous (T := T) (cg v.1) (continuous_const (y := v.2))).congr
    intro x
    have e : c x k = (G.iso (i x)).symm (g x v.1,v.2) := by
      unfold c mappedFrame
      rw [Module.Basis.map_apply]
      rfl
    rw [e]
    exact congrArg (fun w => (⟨f (i x),w⟩ : (extended T m).Total))
      ((G.iso (i x)).apply_symm_apply _).symm
  have c2 := data.continuous U i i.continuous c cc
  apply continuous_iff_continuousAt.mpr
  intro x
  have he : ∀ᶠ y in 𝓝 x, Positive T.right (f (i y)) (g y) ↔ Positive T.right (f (i x)) (g x) := by
    have hh := c1.continuousAt (x := x) |>.eventually
      ((isOpen_discrete {decide (Positive T.right (f (i x)) (g x))}).mem_nhds (mem_singleton _))
    filter_upwards [hh] with y hy
    exact decide_eq_decide.mp hy
  have hs : ∀ᶠ y in 𝓝 x, data.sign (i y) (c y) = 1 ↔ data.sign (i x) (c x) = 1 := by
    have nz := data.unit (i x) (c x)
    have pol (z : ℝ) (h : |z| = 1) : polarity z = z := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with rfl|rfl <;> norm_num [polarity]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp nz with h|h
    · filter_upwards [c2.continuousAt (x := x) |>.eventually
        (lt_mem_nhds (show 0 < data.sign (i x) (c x) by linarith))] with y hy
      change 0 < data.sign (i y) (c y) at hy
      rw [h,← pol _ (data.unit (i y) (c y)),polarity,ite_eq_left hy]
    · filter_upwards [c2.continuousAt (x := x) |>.eventually
        (gt_mem_nhds (show data.sign (i x) (c x) < 0 by linarith))] with y hy
      rw [h,← pol _ (data.unit (i y) (c y)),polarity,ite_eq_right (not_lt.mpr (le_of_lt hy))]
  apply (continuousAt_const (y := decide (Test G D hm o (i x)))).congr_of_eventuallyEq
  filter_upwards [he,hs] with y hy hz
  have iff : Test G D hm o (i y) ↔ Test G D hm o (i x) := by
    rw [testIff G D hm o data (i y) (g y),testIff G D hm o data (i x) (g x)]
    exact iff_congr hy hz
  exact decide_eq_decide.mpr iff

include data in
lemma propagate
    (left : ∀ x, Test G D hm o (s.i x))
    (right : ∀ y, s.shift y = y → Test G D hm o (s.j y)) :
    TangentFirst G D hm o := by
  have hc := testContinuous G D hm o data
  intro p
  have h : p ∈ range s.i ∪ range s.j := s.cover.symm ▸ mem_univ p
  rcases h with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact left x
  by_cases hy : y ∈ zone b d
  · obtain ⟨x,r,_,rfl⟩ := zoneBand _ hy
    let f : C(I,s.W) := ⟨fun t => s.j (band b d (x,t)),
      s.j.continuous.comp ((band b d).continuous.comp (continuous_const.prodMk continuous_id))⟩
    have h0 : f 0 = s.i (edge a x) := by
      have ht : half 0 = timeZero := Subtype.ext (show (0:ℝ)/2 = 0 by ring)
      have e : band b d (x,0) = edge b x :=
        (congrArg (atTime d (b.incl x)) ht).trans (d.zero_section _)
      exact (congrArg s.j e).trans ((s.seam _ _).mpr ⟨x,rfl,rfl⟩).symm
    have e : decide (Test G D hm o (f r)) = decide (Test G D hm o (f 0)) :=
      PreconnectedSpace.constant inferInstance (hc.comp f.continuous)
    rw [h0] at e
    exact (decide_eq_decide.mp e).mpr (left _)
  exact right y (s.fixed _ hy)

omit [ConnectedSpace P] in
lemma adjustmentDet (p : s.W) (g : (model T).F ≃ₗ[ℝ] (model T).E (F p).1)
    (H : V m ≃ₗ[ℝ] V m) :
    ((mappedFrame G p g).toMatrix (adjustedFrame G p g H)).det = H.toLinearMap.det := by
  let f := (LinearEquiv.refl ℝ (model T).F).prodCongr H
  let b := fullFrame T m
  have eq : (mappedFrame G p g).toMatrix (adjustedFrame G p g H) =
      LinearMap.toMatrix b b f.toLinearMap := by
    ext i j
    simp [Module.Basis.toMatrix_apply,mappedFrame,adjustedFrame,LinearMap.toMatrix_apply,f,b]
    erw [(G.iso p).apply_symm_apply]
    have he : (g.symm.prodCongr (LinearEquiv.refl ℝ (V m))) ((g.prodCongr H) (b j)) = f (b j) :=
      Prod.ext (g.symm_apply_apply _) rfl
    exact congrArg (fun v => b.repr v i) he
  rw [eq,LinearMap.det_toMatrix]
  change (LinearMap.prodMap (LinearMap.id : Module.End ℝ (model T).F) H.toLinearMap).det = _
  rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul]

include data in
lemma pieceCriterion (p : s.W) (g : (model T).F ≃ₗ[ℝ] (model T).E (F p).1)
    (H : V m ≃ₗ[ℝ] V m) (b : Frame s.W p) (d : ℝ)
    (pos : (Positive T.right (F p).1 g ↔ 0 < d) ↔ o.sign p b = 1)
    (hd : polarity (ordered (uniformSize T m)
      (derivative s.W (padded R S (W := s.W) u) p) b (adjustedFrame G p g H)).det =
        polarity H.toLinearMap.det * polarity d) :
    Test G D hm o p := by
  rw [testIff G D hm o data p g]
  have h1 := data.orderedSign p b (adjustedFrame G p g H)
  rw [data.change p (mappedFrame G p g) (adjustedFrame G p g H),adjustmentDet,hd,
    mul_left_comm] at h1
  have hn : polarity H.toLinearMap.det ≠ 0 := by unfold polarity; split <;> norm_num
  have he := mul_left_cancel₀ hn h1
  have h2 := signArithmetic _ _ _ (o.unit p b) (data.unit p _) he
  tauto
end Signs

def PieceSigns : Prop :=
  ∀ {P M : Manifold} [ConnectedSpace P] [CompactSpace P] [CompactSpace M]
    {n m : ℕ} {A B : Oriented (cylinder P)}
    {R : Representative n A} {S : Representative n B}
    {a : Face M R.M} {b : Face M S.M}
    {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
    {s : Stack a b c d} {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
    {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
    {F : C(s.W,P × I)} {u : s.W → V m} {C : Collapse s u}
    {J : Joined T F C}
    (G : Geometric J) (D : Target T m) (hm : Even m), Embedded s.W u →
    ∀ o : GEO12.Orientation s.W, Agrees R s.i o (s.dim.trans R.dim) →
      Agrees S s.j o (s.dim.trans R.dim) → (∀ x, Test G D hm o (s.i x)) ∧
        ∀ y, s.shift y = y → Test G D hm o (s.j y)

lemma orientationFromPieces (sign : PieceSigns) : ExchangeOrientation := by
  intro P M _ _ _ n m A B R S a b c d s h T F u C J G D hm hu o oa ob
  obtain ⟨data⟩ := makeSign T o hu
  obtain ⟨left,right⟩ := sign G D hm hu o oa ob
  exact propagate G D hm o data left right

section MatrixChecks
open Transport
variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
  {F : C(s.W,P × I)} {u : s.W → V m} {C : Collapse s u}
  {J : Joined T F C} (G : Geometric J) (D : Target T m)
  [ConnectedSpace P] (hm : Even m) (o : GEO12.Orientation s.W)

lemma byMatrix (hu : Embedded s.W u) (p : s.W) (c : Frame s.W p) (y : P)
    (hy : (F p).1 = y) (g : (model T).F ≃ₗ[ℝ] (model T).E y) (d : ℝ)
    (pos : (Positive T.right y g ↔ 0 < d) ↔ o.sign p c = 1)
    (hd : MatrixTest G p c y g d) : Test G D hm o p := by
  subst y
  obtain ⟨data⟩ := makeSign T o hu
  obtain ⟨H,he⟩ := hd g (fun _ _ => rfl)
  exact pieceCriterion G D hm o data p g H c d pos he

lemma leftTest (hu : Embedded s.W u) (oa : Agrees R s.i o (s.dim.trans R.dim))
    (x : R.M)
    (calcDet : ∀ (c : Frame s.W (s.i x)) (b : Frame R.M x)
        (g : V R.b.ambient ≃ₗ[ℝ] V R.b.ambient),
      (∀ k : Fin n, tangentMap R.M.model s.W.model s.i ⟨x,b (Fin.cast R.dim.symm k)⟩ =
        ⟨s.i x,c (Fin.cast (s.dim.trans R.dim).symm k)⟩) →
      Columns R T.D T.a x b g →
      MatrixTest G (s.i x) c (R.f x).1 (leftFrame T x) g.toLinearMap.det) :
    Test G D hm o (s.i x) := by
  let c : Frame s.W (s.i x) := Pi.basisFun ℝ _
  obtain ⟨b,sb,hb⟩ := tangentFrame R s.left oa x _ rfl c
  obtain ⟨g,tg,ng,sg⟩ := ambientCols R T.D T.a x b (orderedSize R T.D T.a x)
  have e : (F (s.i x)).1 = (R.f x).1 :=
    congrArg (fun t : (extended T m).Total => t.proj) (J.left x 0 0 0 0 0)
  refine byMatrix G D hm o hu _ c _ e _ _ ?_ (calcDet c b g hb ⟨tg,ng⟩)
  unfold leftFrame
  erw [← T.transitionSign,T.leftSign,sg,sb]

lemma rightTest (hu : Embedded s.W u) (ob : Agrees S s.j o (s.dim.trans R.dim))
    (y : S.M) (hy : s.shift y = y)
    (calcDet : ∀ (c : Frame s.W (s.j y)) (b : Frame S.M y)
        (g : V S.b.ambient ≃ₗ[ℝ] V S.b.ambient),
      (∀ k : Fin n, tangentMap S.M.model s.W.model s.j ⟨y,b (Fin.cast S.dim.symm k)⟩ =
        ⟨s.j y,c (Fin.cast (s.dim.trans R.dim).symm k)⟩) →
      Columns S T.E T.b y b g →
      MatrixTest G (s.j y) c (S.f y).1 (rightFrame T y) g.toLinearMap.det) :
    Test G D hm o (s.j y) := by
  let c : Frame s.W (s.j y) := Pi.basisFun ℝ _
  obtain ⟨b,sb,hb⟩ := tangentFrame S s.right ob y _ rfl c
  obtain ⟨g,tg,ng,sg⟩ := ambientCols S T.E T.b y b (orderedSize S T.E T.b y)
  have e : (F (s.j (s.shift y))).1 = (S.f y).1 :=
    congrArg (fun t : (extended T m).Total => t.proj) (J.right y 0 0 0 0 0)
  rw [hy] at e
  refine byMatrix G D hm o hu _ c _ e _ _ ?_ (calcDet c b g hb ⟨tg,ng⟩)
  unfold rightFrame
  rw [T.rightSign,sg,sb]

end MatrixChecks

lemma exchangeOrientation : ExchangeOrientation := by
  apply orientationFromPieces
  intro P M _ _ _ n m A B R S a b c d s h T F u C J G D hm hu o oa ob
  constructor
  · intro x
    exact leftTest G D hm o hu oa x (leftMatrix G hm hu x)
  · intro y hy
    exact rightTest G D hm o hu ob y hy (rightMatrix G hm hu y hy)

/-- The normal comparison uses only the equations on the two pieces and
the inserted strip. In particular it precedes any outer collar adjustment. -/
lemma realizeStack [ConnectedSpace P] [CompactSpace P] [CompactSpace M]
    {n : ℕ} {A B : Oriented (cylinder P)}
    {R : Representative n A} {S : Representative n B}
    {a : Face M R.M} {b : Face M S.M}
    {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
    (s : Stack a b c d) (h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b)))
    (F : C(s.W,P × I)) (o : GEO12.Orientation s.W)
    (hc : Compression s)
    (hl : ∀ x, F (s.i x) = ((R.f x).1,portion (R.f x).2))
    (hr : ∀ x, F (s.j (s.shift x)) = ((S.f x).1,last (S.f x).2))
    (hk : ∀ t x, F (s.j (s.strip (t,x))) = (sweep h (t,x),middle t))
    (oa : Agrees R s.i o (s.dim.trans R.dim)) (ob : Agrees S s.j o (s.dim.trans R.dim))
    (T : TransportData R S (faceMap a) (faceMap b) s.i s.j h) : Nonempty (Realization T F o) := by
  let := s.compact
  obtain ⟨m,hm,u,hu⟩ := evenEmbedding s.W
  obtain ⟨C,hfix⟩ := collapseExists s hc u hu
  obtain ⟨J⟩ := joinComparisons T F C hu hfix hl hr hk
  obtain ⟨G⟩ := geometric J hu
  obtain ⟨D⟩ := targetExists T m
  exact assembleRealization G D hm hu o (exchangeOrientation G D hm hu o oa ob)

/-- Realize the transported normal comparisons on the glued manifold, with
the prescribed map on the three pieces and product coordinates at both outer ends. -/
theorem realize : realizeType := by
  intro P M _ _ _ n A B R S a b c d s h F o hc hl hr hk ua ub oa ob T
  obtain ⟨g⟩ := realizeStack s h F o hc hl hr hk oa ob T
  have e := productEnds s R.f S.f F hl hr ua ub
  exact ⟨⟨g,productNormal g a c s.i e.1,productNormal g b d s.j e.2⟩,e⟩

section Straightening

/-- Glue two homotopies along closed pieces. The two maps into the union
are the original embeddings and do not involve the seam compression. -/
lemma pasteTracks {X Y W Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] [TopologicalSpace Z] [CompactSpace X] [CompactSpace Y] [T2Space W]
    (i : C(X,W)) (j : C(Y,W)) (hi : Function.Injective i) (hj : Function.Injective j)
    (cover : range i ∪ range j = univ) (f : C(I × X,Z)) (g : C(I × Y,Z))
    (agree : ∀ t x y, i x = j y → f (t,x) = g (t,y)) :
    ∃ H : C(I × W,Z), (∀ t x, H (t,i x) = f (t,x)) ∧ ∀ t y, H (t,j y) = g (t,y) := by
  let q : (I × X) ⊕ (I × Y) → I × W := Sum.elim (Prod.map id i) (Prod.map id j)
  let u := Sum.elim f g
  have sur : Function.Surjective q := by
    rintro ⟨t,w⟩
    have hw : w ∈ range i ∪ range j := cover.symm ▸ mem_univ w
    rcases hw with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact ⟨.inl (t,x),rfl⟩
    · exact ⟨.inr (t,y),rfl⟩
  have factor : ∀ p r, q p = q r → u p = u r := by
    rintro (⟨t,x⟩|⟨t,y⟩) (⟨s,z⟩|⟨s,w⟩) e <;>
      have ts : t = s := congrArg Prod.fst e <;> subst s
    · exact congrArg (fun x => f (t,x)) (hi (congrArg Prod.snd e))
    · exact agree t x w (congrArg Prod.snd e)
    · exact (agree t z y (congrArg Prod.snd e.symm)).symm
    · exact congrArg (fun y => g (t,y)) (hj (congrArg Prod.snd e))
  have cq : Continuous q := (continuous_fst.prodMk (i.continuous.comp continuous_snd)).sumElim
    (continuous_fst.prodMk (j.continuous.comp continuous_snd))
  choose k hk using (show ∀ w, ∃ x, q x = w from sur)
  have eq (x) : u (k (q x)) = u x := factor _ _ (hk _)
  have cu : Continuous (u ∘ k) := by
    apply (Topology.IsQuotientMap.of_surjective_continuous sur cq).continuous_iff.mpr
    rw [show (u ∘ k) ∘ q = u from funext eq]
    exact f.continuous.sumElim g.continuous
  exact ⟨⟨_,cu⟩,fun t x => eq (.inl (t,x)),fun t y => eq (.inr (t,y))⟩

/-- At time one, the inner quarter of the collar has weight one, and
at and beyond half a collar the map is unchanged. -/
def weight (u : I) (t : CollarTime) : I :=
  ⟨u.val * min 1 (max 0 (2-4*t.val)),by
    have h := le_max_left (0:ℝ) (2-4*t.val)
    exact ⟨mul_nonneg u.property.1 (le_min zero_le_one h),
      le_trans (mul_le_of_le_one_right u.property.1 (min_le_left _ _)) u.property.2⟩⟩

def shorten (r : I) (t : CollarTime) : CollarTime :=
  ⟨(1-r.val)*t.val, mul_nonneg (sub_nonneg.mpr r.property.2) t.property.1,
    lt_of_le_of_lt (mul_le_of_le_one_left t.property.1 (by linarith [r.property.1])) t.property.2⟩

def mixHeight (r x y : I) : I :=
  ⟨(1-r.val)*x.val + r.val*y.val,by
    have h := sub_nonneg.mpr r.property.2
    exact ⟨add_nonneg (mul_nonneg h x.property.1) (mul_nonneg r.property.1 y.property.1),
      by linarith [mul_le_of_le_one_right h x.property.2,
        mul_le_of_le_one_right r.property.1 y.property.2]⟩⟩

def ray (c : CollarSpec.Collar Y) (f : C(Y,P × I)) (height : C(CollarTime,I))
    (u : I) (q : Boundary Y) (t : CollarTime) : P × I :=
  ((f (atTime c q (shorten (weight u t) t))).1,
    mixHeight (weight u t) (f (atTime c q t)).2 (height t))

lemma ray_zero (c : CollarSpec.Collar Y) (f : C(Y,P × I)) (height : C(CollarTime,I))
    (u : I) (q : Boundary Y) (t : CollarTime) (hw : weight u t = 0) :
    ray c f height u q t = f (atTime c q t) := by
  unfold ray
  rw [hw,show shorten 0 t = t by ext; simp [shorten]]
  exact Prod.ext rfl (Subtype.ext (by simp [mixHeight]))

lemma ray_cont (c : CollarSpec.Collar Y) (f : C(Y,P × I)) (height : C(CollarTime,I)) :
    Continuous (fun p : I × Boundary Y × CollarTime => ray c f height p.1 p.2.1 p.2.2) := by
  unfold ray atTime mixHeight shorten weight
  fun_prop

def outerZone (a : Face M Y) (c : CollarSpec.Collar Y) : Set Y :=
  {y | ∃ (q : Boundary Y) (t : CollarTime), q.val ∈ outer a ∧ t.val < 1/2 ∧ atTime c q t = y}

lemma outerIff (a : Face M Y) (q : Boundary Y) : q.val ∈ outer a ↔ q ∉ range a.incl := by
  constructor
  · rintro h ⟨z,he⟩
    exact h.2 ⟨z,congrArg Subtype.val he⟩
  · intro h
    refine ⟨q.property,?_⟩
    rintro ⟨z,he⟩
    exact h ⟨z,Subtype.ext he⟩

lemma outerZone_open (a : Face M Y) (c : CollarSpec.Collar Y) : IsOpen (outerZone a c) := by
  let E := (range a.incl)ᶜ
  let S := E ×ˢ {t : CollarTime | t.val < 1/2}
  let j : Boundary Y × CollarTime → Y := fun p => atTime c p.1 p.2
  have op : Topology.IsOpenEmbedding j :=
    c.isOpen_neighborhood.isOpenEmbedding_subtypeVal.comp c.toHomeomorph.isOpenEmbedding
  have eq : outerZone a c = j '' S := by
    ext y
    constructor
    · rintro ⟨q,t,h,k,rfl⟩
      exact ⟨(q,t),⟨(outerIff a q).mp h,k⟩,rfl⟩
    · rintro ⟨⟨q,t⟩,⟨h,k⟩,rfl⟩
      exact ⟨q,t,(outerIff a q).mpr h,k,rfl⟩
  rw [eq]
  exact op.isOpenMap _ (a.clopen.isClosed.isOpen_compl.prod
    (isOpen_lt continuous_subtype_val continuous_const))

lemma straightenPiece [CompactSpace Y] (a : Face M Y) (c : CollarSpec.Collar Y)
    (f : C(Y,P × I)) (height : C(CollarTime,I))
    (h0 : ∀ y ∈ outer a, (f y).2 = height timeZero) :
    ∃ H : C(I × Y,P × I), (∀ y, H (0,y) = f y) ∧
      (∀ u y, y ∈ Boundary Y ∨ y ∉ outerZone a c → H (u,y) = f y) ∧
      ∀ q : Boundary Y, q.val ∈ outer a → ∀ t : CollarTime, t.val < 1/4 →
        H (1,atTime c q t) = ((f q.val).1,height t) := by
  let E := (range a.incl)ᶜ
  let K := (outerZone a c)ᶜ
  have hb : IsClosed (Boundary Y) := SmoothManifolds.isClosed_intrinsicBoundary Y.presentation
  let : CompactSpace (Boundary Y) := isCompact_iff_compactSpace.mp hb.isCompact
  let : CompactSpace E := isCompact_iff_compactSpace.mp a.clopen.isOpen.isClosed_compl.isCompact
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (outerZone_open a c).isClosed_compl.isCompact
  let i : C(E × I,Y) := ⟨fun p => atTime c p.1.val (half p.2),
    continuous_subtype_val.comp (c.toHomeomorph.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (by unfold half; fun_prop)))⟩
  let j : C(K,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  have hi : Function.Injective i := by
    rintro ⟨q,t⟩ ⟨p,r⟩ e
    have eq : (q.val,half t) = (p.val,half r) := c.toHomeomorph.injective (Subtype.ext e)
    have ht : t.val/2 = r.val/2 := congrArg (fun x => x.2.val) eq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (show t.val = r.val by linarith))
  have halfRep (t : CollarTime) (ht : t.val < 1/2) : ∃ r, half r = t :=
    ⟨⟨2*t.val,by constructor <;> linarith [t.property.1]⟩,
      Subtype.ext (show 2*t.val/2 = t.val by ring)⟩
  have cover : range i ∪ range j = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases h : y ∈ outerZone a c
    · obtain ⟨q,t,hq,ht,rfl⟩ := h
      obtain ⟨r,rfl⟩ := halfRep t ht
      exact Or.inl ⟨(⟨q,(outerIff a q).mp hq⟩,r),rfl⟩
    exact Or.inr ⟨⟨y,h⟩,rfl⟩
  let g : C(I × E × I,P × I) := ⟨fun p => ray c f height p.1 p.2.1.val (half p.2.2),
    (ray_cont c f height).comp (show Continuous
      (fun p : I × E × I => (p.1,p.2.1.val,half p.2.2)) by unfold half; fun_prop)⟩
  let k : C(I × K,P × I) := f.comp (j.comp ContinuousMap.snd)
  obtain ⟨H,hiH,hjH⟩ := pasteTracks i j hi Subtype.val_injective cover g k (by
    rintro u ⟨q,r⟩ y e
    have hn : ¬(half r).val < 1/2 := fun ht =>
      y.property ⟨q.val,half r,(outerIff a q.val).mpr q.property,ht,e⟩
    have hw : weight u (half r) = 0 := by
      apply Subtype.ext
      simp only [weight,max_eq_left (by linarith : 2-4*(half r).val ≤ 0),
        min_eq_right zero_le_one,mul_zero]
      rfl
    exact (ray_zero c f height u q.val (half r) hw).trans (congrArg f e))
  have line (u : I) (q : Boundary Y) (hq : q.val ∈ outer a)
      (t : CollarTime) (ht : t.val < 1/2) :
      H (u,atTime c q t) = ray c f height u q t := by
    obtain ⟨r,rfl⟩ := halfRep t ht
    exact hiH u (⟨q,(outerIff a q).mp hq⟩,r)
  have off (u : I) (y : Y) (hy : y ∉ outerZone a c) : H (u,y) = f y := hjH u ⟨y,hy⟩
  refine ⟨H,?_,?_,?_⟩
  · intro y
    by_cases h : y ∈ outerZone a c
    · obtain ⟨q,t,hq,ht,rfl⟩ := h
      exact (line 0 q hq t ht).trans (ray_zero _ _ _ _ _ _ (by ext; simp [weight]))
    exact off 0 y h
  · intro u y hy
    by_cases h : y ∈ outerZone a c
    · obtain ⟨q,t,hq,ht,rfl⟩ := h
      have hbd := hy.resolve_right (not_not.mpr (show atTime c q t ∈ outerZone a c from
        ⟨q,t,hq,ht,rfl⟩))
      have eq : (q,t) = (⟨atTime c q t,hbd⟩,timeZero) :=
        c.toHomeomorph.injective (Subtype.ext (c.zero_section ⟨atTime c q t,hbd⟩).symm)
      have et : t = timeZero := congrArg Prod.snd eq
      rw [line u q hq t ht,et]
      have ez : atTime c q timeZero = q.val := c.zero_section q
      unfold ray
      rw [show shorten (weight u timeZero) timeZero = timeZero by ext; simp [shorten,timeZero],ez]
      refine Prod.ext rfl (Subtype.ext ?_)
      change (1-(weight u timeZero).val)*(f q.val).2.val +
        (weight u timeZero).val*(height timeZero).val = (f q.val).2.val
      rw [h0 _ hq]
      ring
    exact off u y h
  · intro q hq t ht
    have hw : weight 1 t = 1 := by
      apply Subtype.ext
      simp only [weight,min_eq_left (le_trans (by linarith : 1 ≤ 2-4*t.val) (le_max_right _ _)),
        mul_one]
    rw [line 1 q hq t (by linarith)]
    unfold ray
    rw [hw,show shorten 1 t = timeZero by ext; simp [shorten,timeZero],
      show atTime c q timeZero = q.val from c.zero_section q]
    exact Prod.ext rfl (Subtype.ext (by simp [mixHeight]))

/-- Compare the intrinsic boundary of a collar with the model boundary
used in relative homology, by testing in the chosen chart. -/
lemma collarBoundary (W : Manifold) : Boundary W = bd W := by
  let e := fun x : W => chartAt (TOP05.Collars.CSpace W) x
  have hr : range W.model = SmoothManifolds.ModelData.modelSet W.dim W.kind := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      rw [W.inclusion]
      exact z.property
    · exact fun h => ⟨⟨y,h⟩,W.inclusion _⟩
  ext x
  refine (SmoothManifolds.intrinsicBoundary_iff_chart W.presentation (e x)
    (W.compatible (chart_mem_atlas _ _)) x (mem_chart_source _ _)).trans ?_
  rw [SmoothManifolds.mem_modelFace_iff_not_mem_interior]
  change _ ↔ W.model.IsBoundaryPoint x
  rw [W.model.isBoundaryPoint_iff_not_isInteriorPoint,ModelWithCorners.IsInteriorPoint,
    hr,TOP05.Collars.ext_value]

def endSlice {X D : Type} [TopologicalSpace X] [TopologicalSpace D] (H : C(I × X,D)) :
    C(X,D) := ⟨fun x => H (1,x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Straighten the two outer ends, with no hypotheses on the interiors of
the given collars. All seam values and both boundary markings stay fixed. -/
lemma straightenStack [CompactSpace Y] [CompactSpace Z] (s : Stack a b c d)
    (F : C(s.W,P × I)) (left : ∀ y ∈ outer a, (F (s.i y)).2 = 0)
    (right : ∀ z ∈ outer b, (F (s.j z)).2 = 1) :
    ∃ H : C(I × s.W,P × I), (∀ w, H (0,w) = F w) ∧
      (∀ u w, w ∈ bd s.W → H (u,w) = F w ∧ H (u,w) ∈ ends P) ∧
      (∀ u w, w ∈ Boundary s.W ∨ w ∈ bd s.W ∨
        w ∉ outerCollar a c s.i ∪ outerCollar b d s.j → H (u,w) = F w) ∧
      ProductEnd a c (endSlice H ∘ s.i) (fun t => t/3) ∧
      ProductEnd b d (endSlice H ∘ s.j) (fun t => 1-t/3) := by
  let lo : C(CollarTime,I) :=
    ⟨fun t => ⟨t.val/3,by constructor <;> linarith [t.property.1,t.property.2]⟩,by fun_prop⟩
  let hi : C(CollarTime,I) :=
    ⟨fun t => ⟨1-t.val/3,by constructor <;> linarith [t.property.1,t.property.2]⟩,by fun_prop⟩
  obtain ⟨L,l0,lf,le⟩ := straightenPiece a c (F.comp s.i) lo (fun y h =>
    (left y h).trans (Subtype.ext (show (0:ℝ) = 0/3 by ring)))
  obtain ⟨R,r0,rf,re⟩ := straightenPiece b d (F.comp s.j) hi (fun z h =>
    (right z h).trans (Subtype.ext (show (1:ℝ) = 1-0/3 by ring)))
  obtain ⟨H,hL,hR⟩ := pasteTracks s.i s.j s.left.2.injective s.right.2.injective
    s.cover L R (by
      intro t x y e
      obtain ⟨z,rfl,rfl⟩ := (s.seam _ _).mp e
      exact (lf t _ (.inl (a.incl z).property)).trans
        ((congrArg F e).trans (rf t _ (.inl (b.incl z).property)).symm))
  have atBd (u : I) (w : s.W) (hw : w ∈ Boundary s.W) :
      H (u,w) = F w ∧ H (u,w) ∈ ends P := by
    rw [s.bd] at hw
    rcases hw with ⟨y,hy,rfl⟩|⟨z,hz,rfl⟩
    · rw [hL,lf u y (.inl hy.1)]
      exact ⟨rfl,Or.inl (left y hy)⟩
    · rw [hR,rf u z (.inl hz.1)]
      exact ⟨rfl,Or.inr (right z hz)⟩
  refine ⟨H,?_,fun u w hw => atBd u w ((collarBoundary s.W).symm ▸ hw),?_,
    ⟨1/4,by norm_num,?_⟩,⟨1/4,by norm_num,?_⟩⟩
  · intro w
    have h : w ∈ range s.i ∪ range s.j := s.cover.symm ▸ mem_univ w
    rcases h with ⟨y,rfl⟩|⟨z,rfl⟩
    · exact (hL _ _).trans (l0 _)
    · exact (hR _ _).trans (r0 _)
  · rintro u w (hw|hw|hw)
    · exact (atBd u w hw).1
    · exact (atBd u w ((collarBoundary s.W).symm ▸ hw)).1
    have h : w ∈ range s.i ∪ range s.j := s.cover.symm ▸ mem_univ w
    rcases h with ⟨y,rfl⟩|⟨z,rfl⟩
    · refine (hL u y).trans (lf u y (.inr ?_))
      rintro ⟨q,t,hq,ht,rfl⟩
      exact hw (.inl ⟨q,t,hq,ht,rfl⟩)
    · refine (hR u z).trans (rf u z (.inr ?_))
      rintro ⟨q,t,hq,ht,rfl⟩
      exact hw (.inr ⟨q,t,hq,ht,rfl⟩)
  · intro q hq t ht
    change (H (1,s.i (atTime c q t))).1 = (H (1,s.i q.val)).1 ∧
      (H (1,s.i (atTime c q t))).2.val = _
    rw [hL,hL,le q hq t ht,lf 1 _ (.inl q.property)]
    exact ⟨rfl,rfl⟩
  · intro q hq t ht
    change (H (1,s.j (atTime d q t))).1 = (H (1,s.j q.val)).1 ∧
      (H (1,s.j (atTime d q t))).2.val = _
    rw [hR,hR,re q hq t ht,rf 1 _ (.inl q.property)]
    exact ⟨rfl,rfl⟩
end Straightening

section Lift
open JointTopology.Bundles JointTopology.Grid Bundle TOP05.Transport TOP05.PlaneBundle
variable {W : Type} [TopologicalSpace W]

/-- Parallel identification of the model fibers, including the behavior
on a constant base path. -/
structure ModelLift {P : Type} [TopologicalSpace P] (D : VBundle ℝ P)
    (o : FrameOrientation D) (F : C(W,P × I)) (H : C(I × W,P × I)) where
  move : ∀ p : I × W, D.E (F p.2).1 ≃ₗ[ℝ] D.E (H p).1
  families : ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,I × W))
      (v : ∀ z, D.E (F (p z).2).1),
    Continuous (fun z => (⟨(F (p z).2).1,v z⟩ : D.Total)) ↔
      Continuous (fun z => (⟨(H (p z)).1,move (p z) (v z)⟩ : D.Total))
  oriented : ∀ p g, Positive o (F p.2).1 g ↔ Positive o (H p).1 (g.trans (move p))
  fixed : ∀ t x, t = 0 ∨ (∀ u, H (u,x) = F x) → ∀ v,
    (⟨(H (t,x)).1,move (t,x) v⟩ : D.Total) = ⟨(F x).1,v⟩

lemma liftModel {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [CompactSpace W] [T2Space W] (D : VBundle ℝ P) (o : FrameOrientation D)
    (F : C(W,P × I)) (H : C(I × W,P × I)) (start : ∀ x, H (0,x) = F x) :
    Nonempty (ModelLift D o F H) := by
  let f : C(W,P × I) := ⟨fun x => H (0,x),H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have ef : F = f := ContinuousMap.ext fun x => (start x).symm
  subst F
  let path : C(W × I,P) := ⟨fun p => (H (p.2,p.1)).1,H.continuous.fst.comp continuous_swap⟩
  let c := trivializationAt D.F D.E
  have num : NumerableBy (fun U => ∃ e : Trivialization D.F D.proj,
      e.IsLinear ℝ ∧ U ⊆ e.baseSet) :=
    ⟨_,fun x => (c x).baseSet,paracompactNumerable _
      (fun x => (c x).open_baseSet) (fun x => ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),
      fun x => ⟨c x,inferInstance,Subset.rfl⟩⟩
  obtain ⟨T⟩ := ((JointTopology.Covering.vector.{0,0} D num).1.1 path).1
  let L (p : I × W) : D.E (f p.2).1 ≃ₗ[ℝ] D.E (H p).1 :=
    { toEquiv := (T.move p.2 0 p.1).toEquiv
      map_add' := fun v w => T.respects p.2 0 p.1 none v w
      map_smul' := fun r v => T.respects p.2 0 p.1 (some ⟨r⟩) v v }
  refine ⟨⟨L,?_,?_,?_⟩⟩
  · intro Z _ p v
    constructor
    · exact T.joint (fun z => (p z).2) (fun _ => 0) (fun z => (p z).1) v
        p.continuous.snd continuous_const p.continuous.fst
    · intro h
      apply (T.joint (fun z => (p z).2) (fun z => (p z).1) (fun _ => 0)
        (fun z => L (p z) (v z)) p.continuous.snd p.continuous.fst continuous_const h).congr
      intro z
      apply congrArg (fun a => (⟨(f (p z).2).1,a⟩ : D.Total))
      rw [← T.reverse]
      exact (T.move (p z).2 0 (p z).1).symm_apply_apply _
  · rintro ⟨t,x⟩ g
    let E := fun s => g.trans (L (s,x))
    have he : E 0 = g := LinearEquiv.ext fun v => T.same x 0 (g v)
    have ce (v) : Continuous (fun s => (⟨path (x,s),E s v⟩ : D.Total)) :=
      T.joint (fun _ => x) (fun _ => 0) id (fun _ => g v)
        continuous_const continuous_const continuous_id continuous_const
    have ht := frame_constant o (fun s => path (x,s))
      (path.continuous.comp (continuous_const.prodMk continuous_id)) E ce t
    rw [he] at ht
    exact ht.symm
  · rintro t x (rfl|hx) v
    · exact congrArg (fun w => (⟨(f x).1,w⟩ : D.Total)) (T.same x 0 v)
    · exact T.stationary x (fun r s => congrArg Prod.fst ((hx r).trans (hx s).symm)) 0 t v
end Lift

section Moved
open Transport Bundle TOP05.PlaneBundle
variable {n m : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}
  [CompactSpace M] {h : Path (baseMap R (faceMap a)) (baseMap S (faceMap b))}
  {s : Stack a b c d}
  {T : TransportData R S (faceMap a) (faceMap b) s.i s.j h}
  {F : C(s.W,P × I)} {o : GEO12.Orientation s.W}

variable (G : Realization T F o) {H : C(I × s.W,P × I)}
  (L : ModelLift (model T) T.right F H)

/-- After the collar adjustment use exactly the former normal vectors,
transporting only their padded target component. -/
def movedIso (x : s.W) : normal s.W G.J.emb x ≃ₗ[ℝ]
    (stabilized G.D.ξ G.D.extra).Fiber (endSlice H x) :=
  ((readNormal G x).trans ((L.move (1,x)).prodCongr (LinearEquiv.refl ℝ _))).trans
    (G.D.eqv (endSlice H x)).symm

lemma movedRead (x : s.W) (v : normal s.W G.J.emb x) :
    G.D.eqv (endSlice H x) (movedIso G L x v) =
      (L.move (1,x) (readNormal G x v).1,(readNormal G x v).2) :=
  (G.D.eqv (endSlice H x)).apply_symm_apply _

lemma movedSize (p : cylinder P) :
    G.J.ambient = s.W.dim + ((G.D.ξ.bundle.part (G.D.ξ.bundle.rank p)).rank + G.D.extra) := by
  rw [G.D.ξ.bundle.dimension,s.dim,R.dim,← G.stage]
  exact G.size p

lemma movedTangentFirst (x : s.W) (b : Frame s.W x) :
    o.sign x b * chartSign G.D.ξ (endSlice H x) =
      polarity (ordered (movedSize G (endSlice H x)) (derivative s.W G.J.emb x) b
        (((blockFrame G.D.ξ G.D.extra (endSlice H x)).map (movedIso G L x).symm).reindex
          finSumFinEquiv)).det := by
  let : CompactSpace s.W := s.compact
  have sz : G.J.ambient = s.W.dim + totalRank T G.m :=
    (movedSize G (F x)).trans (congrArg (s.W.dim + ·) (G.D.size (F x)))
  obtain ⟨sgn,unit,ord,ch,_⟩ :=
    (NormalBundles.induced s.W o _ _ G.J.regular).1 _ sz
  let g := (VectorBundle.continuousLinearEquivAt ℝ (model T).F (model T).E (F x).1).symm.toLinearEquiv
  have old := chartCriterion G.D (sgn x) (unit x) (ch x) (F x) G.stage (G.J.iso x) g
  have pos : Positive T.right (F x).1 g ↔
      sgn x ((fullFrame T G.m).map ((g.prodCongr (LinearEquiv.refl ℝ _)).trans
        (readNormal G x).symm)) = 1 := by
    apply old.mp
    have nz : o.sign x b ≠ 0 := by
      intro hz
      have := o.unit x b
      simp [hz] at this
    apply mul_left_cancel₀ nz
    have eq : o.sign x b * chartSign G.D.ξ (F x) =
        polarity (ordered (G.J.size x) (derivative s.W G.J.emb x) b
          (((blockFrame G.D.ξ G.J.extra (F x)).map (G.J.iso x).symm).reindex
            finSumFinEquiv)).det := G.J.tangentFirst x b
    rw [eq,orderResize _ _ ((congrArg (_ + ·) G.stage).trans (G.D.size (F x)))]
    exact ord x b _
  let k := endSlice H x
  let g' := g.trans (L.move (1,x))
  have frame :
      (g'.prodCongr (LinearEquiv.refl ℝ (V G.m))).trans
        ((((movedIso G L x).trans (stageIso G.D.ξ k rfl)).trans (G.D.eqv k)).symm) =
        (g.prodCongr (LinearEquiv.refl ℝ _)).trans (readNormal G x).symm := by
    apply LinearEquiv.ext
    rintro ⟨v,w⟩
    apply (readNormal G x).injective
    simp [g',movedIso,stageIso,k]
    erw [(G.D.eqv (endSlice H x)).apply_symm_apply,(readNormal G x).apply_symm_apply]
    exact Prod.ext ((L.move (1,x)).symm_apply_apply _) rfl
  have new := chartCriterion G.D (sgn x) (unit x) (ch x) k rfl (movedIso G L x) g'
  rw [frame] at new
  have target := new.mpr ((L.oriented (1,x) g).symm.trans pos)
  rw [orderResize _ _ (G.D.size (endSlice H x)),← target]
  exact ord x b _

lemma extendedFamilies {X : Type} [TopologicalSpace X] (p : X → P)
    (v : ∀ z, (model T).E (p z)) (w : X → V m) :
    Continuous (fun z => (⟨p z,(v z,w z)⟩ : (extended T m).Total)) ↔
      Continuous (fun z => (⟨p z,v z⟩ : (model T).Total)) ∧ Continuous w := by
  let D := model T
  let E := VBundle.trivial ℝ P m
  constructor
  · intro hv
    have c := (FiberBundle.Prod.isInducing_diag D.F D.E E.F E.E).continuous.comp hv
    exact ⟨c.fst,((Trivial.homeomorphProd P E.F).continuous.comp c.snd).snd⟩
  · exact fun h => attachContinuous h.1 h.2

lemma movedFamilies {X : Type} [TopologicalSpace X]
    (x : C(X,s.W)) (v : ∀ z, normal s.W G.J.emb (x z)) :
    Continuous (fun z => (v z).val) ↔ Continuous (fun z =>
      (stabilized G.D.ξ G.D.extra).point (endSlice H (x z)) (movedIso G L (x z) (v z))) := by
  let p : C(X,I × s.W) := ⟨fun z => (1,x z),continuous_const.prodMk x.continuous⟩
  let y := fun z => readNormal G (x z) (v z)
  refine (readFamilies G.D G.J G.stage x v).trans (Iff.trans ?_
    (G.D.families ((endSlice H).comp x) (fun z => movedIso G L (x z) (v z))).symm)
  refine Iff.trans ?_ ((congrArg Continuous (show (fun z =>
      (⟨(H (p z)).1,(L.move (p z) (y z).1,(y z).2)⟩ : (extended T G.m).Total)) =
        (fun z => (⟨(endSlice H (x z)).1, G.D.eqv (endSlice H (x z)) (movedIso G L (x z) (v z))⟩ :
          (extended T G.m).Total)) from funext fun z => congrArg
            (fun a => (⟨(endSlice H (x z)).1,a⟩ : (extended T G.m).Total))
            (movedRead G L (x z) (v z)).symm)).to_iff)
  exact (extendedFamilies (T := T) (m := G.m) (fun z => (F (x z)).1)
    (fun z => (y z).1) (fun z => (y z).2)).trans
      ((and_congr (L.families p (fun z => (y z).1)) Iff.rfl).trans
        (extendedFamilies (T := T) (m := G.m) (fun z => (H (p z)).1)
          (fun z => L.move (p z) (y z).1) (fun z => (y z).2)).symm)

def movedIdentification : Identification s.W o G.D.ξ (endSlice H) where
  ambient := G.J.ambient
  emb := G.J.emb
  regular := G.J.regular
  extra := G.D.extra
  size x := movedSize G (endSlice H x)
  iso := movedIso G L
  forward := by
    let X := {z : s.W × V G.J.ambient // z.2 ∈ normal s.W G.J.emb z.1}
    let x : C(X,s.W) := ⟨fun p => p.val.1,continuous_subtype_val.fst⟩
    exact (movedFamilies G L x (fun p => ⟨p.val.2,p.property⟩)).mp continuous_subtype_val.snd
  inverse := by
    let D := (stabilized G.D.ξ G.D.extra).pullback (endSlice H)
    let x : C(D.Total,s.W) := ⟨D.proj,proj_cont D⟩
    apply (movedFamilies G L x (fun p => (movedIso G L (x p)).symm (D.vector p))).mpr
    have cb : Continuous (fun p : D.Total => D.point (D.proj p) (D.vector p)) :=
      continuous_id.congr fun p => (point_vector D p).symm
    have cp := (pull_cont (stabilized G.D.ξ G.D.extra) (endSlice H) x x.continuous D.vector).mp cb
    exact cp.congr fun p => congrArg ((stabilized G.D.ξ G.D.extra).point (endSlice H (x p)))
      ((movedIso G L (x p)).apply_symm_apply _).symm
  tangentFirst := movedTangentFirst G L

lemma adjustIdentification (G : Realization T F o) (H : C(I × s.W,P × I))
    (start : ∀ x, H (0,x) = F x)
    (relative : ∀ u w, w ∈ bd s.W → H (u,w) = F w ∧ H (u,w) ∈ ends P)
    (fixed : ∀ u w, w ∈ Boundary s.W ∨ w ∈ bd s.W ∨
        w ∉ outerCollar a c s.i ∪ outerCollar b d s.j → H (u,w) = F w)
    [CompactSpace P] : Nonempty (Adjustment T G (endSlice H)) := by
  let : CompactSpace s.W := s.compact
  obtain ⟨L⟩ := liftModel (model T) T.right F H start
  refine ⟨⟨⟨H,start,fun _ => rfl⟩,relative,L.move,L.families,L.oriented,?_,
    movedIdentification G L,rfl,rfl,fun _ => rfl,?_,?_,?_⟩⟩
  · intro t x hx
    have h : t = 0 ∨ (∀ u, H (u,x) = F x) := hx.imp_right fun q u => fixed u x q
    exact ⟨h.elim (fun e => e.symm ▸ start x) (fun f => f t),L.fixed t x h⟩
  · intro p
    exact (G.size p).trans (congrArg (fun j => n + (G.D.ξ.bundle.rank p + j)) G.stage)
  · intro p
    change Even (G.D.ξ.bundle.rank p + G.D.extra)
    rw [← G.stage]
    exact G.evenRank p
  · intro x v
    refine ⟨v,rfl,?_⟩
    change (⟨(H (1,x)).1,G.D.eqv (endSlice H x) (movedIso G L x v)⟩ :
      (extended T G.m).Total) = _
    rw [movedRead]
    simp only [readNormal,readIso,LinearEquiv.trans_apply]
    erw [stage_apply G.D.ξ (F x) G.stage (G.J.iso x v)]
    rfl
end Moved

/-- Starting with just the outer boundary values, transport the specified
oriented comparisons through a homotopy of pairs relative to both ends. -/
theorem realizeRelative : realizeRelativeType := by
  intro P M _ _ _ n A B R S a b c d s h F o hc hl hr hk ua ub oa ob T
  obtain ⟨G⟩ := realizeStack s h F o hc hl hr hk oa ob T
  let := R.compact
  let := S.compact
  have left (y) (hy : y ∈ outer a) : (F (s.i y)).2 = 0 := by
    rw [hl,ua y hy]
    exact Subtype.ext (show (0:ℝ)/3 = 0 by ring)
  have right (z) (hz : z ∈ outer b) : (F (s.j z)).2 = 1 := by
    have eq := hr z
    rw [s.fixedOuter z hz,ub z hz] at eq
    rw [eq]
    exact Subtype.ext (show ((2:ℝ)+1)/3 = 1 by ring)
  obtain ⟨H,h0,rel,fix,le,ri⟩ := straightenStack s F left right
  obtain ⟨L⟩ := adjustIdentification G H h0 rel fix
  exact ⟨G,endSlice H,L,adjustedProduct G.D L.J L.stage a c s.i le,
    adjustedProduct G.D L.J L.stage b d s.j ri,le,ri⟩

end IndexGeometry.TOP08.SeamNormalGlue
