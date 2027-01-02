import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KinkOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.KinkEvaluation
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
open scoped Manifold ContDiff Topology unitInterval
open Set CategoryTheory Matrix Filter
namespace IndexGeometry.TOP08.EvenKinkDegree
open GEO12 NormalMapSpec MiddleSpec EvenNormalTransition EvenIsolatedKink
open Columns P202Specs.SpheresDisks JointTopology JointTopology.Kink Transport Obstruction
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open IndexGeometry.TOP08.EvenKinkDegree.Localization
set_option maxHeartbeats 1600000
namespace Orientation
variable {k : ℕ}

def pack : Y k →ₗ[ℝ] Joined k where
  toFun v := Sum.elim v.1 v.2
  map_add' v w := by ext i; cases i <;> rfl
  map_smul' r v := by ext i; cases i <;> rfl

def unpack : Joined k →ₗ[ℝ] Y k where
  toFun v := (v ∘ Sum.inl, v ∘ Sum.inr)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rejoin (v : Joined k) : pack (unpack v) = v := by ext i; cases i <;> rfl

abbrev J (k : ℕ) := Fin k ⊕ Fin k
abbrev Tang (k : ℕ) := Matrix (J k) (Fin k) ℝ
abbrev NormRows (k : ℕ) := Matrix (Fin k) (J k) ℝ

/-- Read ambient vectors in tangent and normal coordinates, in that order.
The extra Gram determinant makes the factor in the block determinant
calculation a nonzero square. -/
def wt (T : Tang k) (N : NormRows k) := (fromRows Tᵀ N).det * (Tᵀ * T).det

lemma gram_ne {T : Tang k} (hi : Function.Injective (toLin' T)) : (Tᵀ * T).det ≠ 0 := by
  rw [← LinearMap.toMatrix'_toLin' (Tᵀ * T),LinearMap.det_toMatrix',Ne,
    LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,toLin'_apply',ker_mulVecLin_transpose_mul_self]
  exact LinearMap.ker_eq_bot.mpr hi

lemma wt_ne {T : Tang k} {N : NormRows k} (hi : Function.Injective (toLin' T))
    (hn : ∀ v, toLin' N v = 0 ↔ ∃ w, toLin' T w = v) : wt T N ≠ 0 := by
  have hg := gram_ne hi
  refine mul_ne_zero ?_ hg
  suffices LinearMap.ker (toLin' (fromRows Tᵀ N)) = ⊥ by
    intro h
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.mp
      (by rw [← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin',h]) this
  rw [LinearMap.ker_eq_bot']
  intro v hv
  change fromRows Tᵀ N *ᵥ v = 0 at hv
  rw [fromRows_mulVec] at hv
  obtain ⟨w,rfl⟩ := (hn v).mp (funext fun i => congrFun hv (Sum.inr i))
  have h : toLin' (Tᵀ * T) w = 0 := by
    rw [toLin'_mul]
    exact funext fun i => congrFun hv (Sum.inl i)
  have hin : Function.Injective (toLin' (Tᵀ * T)) := by
    rw [← LinearMap.ker_eq_bot]
    exact Classical.byContradiction fun he => hg (by
      simpa only [← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin'] using
        LinearMap.det_eq_zero_iff_ker_ne_bot.mpr he)
  rw [hin (h.trans (map_zero _).symm),map_zero]

lemma wt_change (T : Tang k) (N : NormRows k) (C : Matrix (Fin k) (Fin k) ℝ) :
    wt T (C * N) = C.det * wt T N := by
  have h : fromRows Tᵀ (C*N) = fromBlocks 1 0 0 C * fromRows Tᵀ N := by
    rw [fromBlocks_mul_fromRows]; simp
  unfold wt
  rw [h,det_mul,det_fromBlocks_zero₂₁,det_one,one_mul,mul_assoc]

lemma smul_sign {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.sign (a*b) = Real.sign a * Real.sign b := by
  rcases ha.lt_or_gt with ha|ha <;> rcases hb.lt_or_gt with hb|hb
  · simp [Real.sign_of_neg ha,Real.sign_of_neg hb,Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
  · simp [Real.sign_of_neg ha,Real.sign_of_pos hb,Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
  · simp [Real.sign_of_pos ha,Real.sign_of_neg hb,Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
  · simp [Real.sign_of_pos ha,Real.sign_of_pos hb,Real.sign_of_pos (mul_pos ha hb)]

lemma wt_join {T U : Tang k} {N : NormRows k} (hi : Function.Injective (toLin' T))
    (hn : N * T = 0) (hd : (fromCols T U).det ≠ 0) (hw : wt T N ≠ 0) :
    Real.sign (N * U).det = Real.sign (wt T N) * Real.sign (fromCols T U).det := by
  have h : wt T N * (fromCols T U).det = (Tᵀ * T).det ^ 2 * (N*U).det := by
    unfold wt
    rw [mul_right_comm,← det_mul,fromRows_mul_fromCols,hn,det_fromBlocks_zero₂₁]
    ring
  rw [← smul_sign hw hd,h,smul_sign (pow_ne_zero 2 (gram_ne hi))
    (right_ne_zero_of_mul (h ▸ mul_ne_zero hw hd : (Tᵀ * T).det ^ 2 * (N*U).det ≠ 0)),
    Real.sign_of_pos (sq_pos_of_ne_zero (gram_ne hi)),one_mul]


/-- A continuous nonzero determinant on the space of lifts has constant
sign if the sign agrees on each fiber. Project the two closed sign sets
from the compact incidence space to the connected base. -/
lemma descend {V W U : Type} [TopologicalSpace V] [T2Space V]
    [TopologicalSpace W] [CompactSpace W] [T2Space W] [TopologicalSpace U] [T2Space U]
    (s : Set V) (hs : IsCompact s) (hc : IsPreconnected s)
    (p : W → U) (hp : Continuous p) (ho : Function.Surjective p)
    (q : V → U) (hq : ContinuousOn q s)
    (w : V × W → ℝ) (hw : ContinuousOn w (s ×ˢ univ))
    (hn : ∀ x ∈ s, ∀ t, p t = q x → w (x,t) ≠ 0)
    (he : ∀ x ∈ s, ∀ t u, p t = q x → p u = q x →
      Real.sign (w (x,t)) = Real.sign (w (x,u)))
    (x y : V) (hx : x ∈ s) (hy : y ∈ s) (t u : W) (ht : p t = q x) (hu : p u = q y) :
    Real.sign (w (x,t)) = Real.sign (w (y,u)) := by
  let K := {z : V × W | z ∈ s ×ˢ (univ : Set W) ∧ p z.2 = q z.1}
  have hK : IsCompact K := by
    apply (hs.prod (isCompact_univ (X := W))).of_isClosed_subset
    · exact (hs.isClosed.prod isClosed_univ).isClosed_eq (hp.comp continuous_snd).continuousOn
        (hq.comp continuous_fst.continuousOn (fun _ h => h.1))
    · exact fun _ h => h.1
  have cw : ContinuousOn w K := hw.mono fun _ h => h.1
  let A := Prod.fst '' {z | z ∈ K ∧ w z ≤ 0}
  let B := Prod.fst '' {z | z ∈ K ∧ 0 ≤ w z}
  have ca : IsClosed A := ((hK.of_isClosed_subset
    (hK.isClosed.isClosed_le cw continuousOn_const) (fun _ h => h.1)).image continuous_fst).isClosed
  have cb : IsClosed B := ((hK.of_isClosed_subset
    (hK.isClosed.isClosed_le continuousOn_const cw) (fun _ h => h.1)).image continuous_fst).isClosed
  have cov : s ⊆ A ∪ B := by
    intro r hr
    obtain ⟨a,ha⟩ := ho (q r)
    rcases le_total (w (r,a)) 0 with h|h
    · exact Or.inl ⟨(r,a),⟨⟨⟨hr,trivial⟩,ha⟩,h⟩,rfl⟩
    · exact Or.inr ⟨(r,a),⟨⟨⟨hr,trivial⟩,ha⟩,h⟩,rfl⟩
  have sep (ha : (s ∩ A).Nonempty) (hb : (s ∩ B).Nonempty) : False := by
    obtain ⟨_,hr,⟨⟨r,a⟩,⟨⟨_,ea⟩,na⟩,rfl⟩,⟨⟨r',b⟩,⟨⟨_,eb⟩,nb⟩,eq⟩⟩ :=
      isPreconnected_closed_iff.mp hc A B ca cb cov ha hb
    change r' = r at eq
    subst r'
    have e := he r hr a b ea eb
    rw [Real.sign_of_neg (lt_of_le_of_ne na (hn r hr a ea)),
      Real.sign_of_pos (lt_of_le_of_ne nb (hn r hr b eb).symm)] at e
    norm_num at e
  rcases (hn x hx t ht).lt_or_gt with h|h <;> rcases (hn y hy u hu).lt_or_gt with g|g
  · rw [Real.sign_of_neg h,Real.sign_of_neg g]
  · exact (sep ⟨x,hx,(x,t),⟨⟨⟨hx,trivial⟩,ht⟩,h.le⟩,rfl⟩
      ⟨y,hy,(y,u),⟨⟨⟨hy,trivial⟩,hu⟩,g.le⟩,rfl⟩).elim
  · exact (sep ⟨y,hy,(y,u),⟨⟨⟨hy,trivial⟩,hu⟩,g.le⟩,rfl⟩
      ⟨x,hx,(x,t),⟨⟨⟨hx,trivial⟩,ht⟩,h.le⟩,rfl⟩).elim
  · rw [Real.sign_of_pos h,Real.sign_of_pos g]

def cols (D : X k →L[ℝ] Y k) : Tang k := LinearMap.toMatrix' (pack.comp D.toLinearMap)

lemma join_eq [NeZero k] (g : X k → Y k) (x : X k) :
    (fromCols (cols (fderiv ℝ g x)) (LinearMap.toMatrix' (pack.comp liftLinear))).det =
      basisDet g x := by
  rw [← joined_det,← LinearMap.det_toMatrix']
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  cases j with
  | inl j =>
    have l : (Pi.single (Sum.inl j) 1 : Joined k) ∘ Sum.inl = Pi.single j 1 := by
      ext t; simp [Pi.single_apply]
    have r : (Pi.single (Sum.inl j) 1 : Joined k) ∘ Sum.inr = 0 := by ext t; simp
    simp only [joined,LinearMap.coe_mk,AddHom.coe_mk,l,r,map_zero,add_zero]
    rfl
  | inr j =>
    have l : (Pi.single (Sum.inr j) 1 : Joined k) ∘ Sum.inl = 0 := by ext t; simp
    have r : (Pi.single (Sum.inr j) 1 : Joined k) ∘ Sum.inr = Pi.single j 1 := by
      ext t; simp [Pi.single_apply]
    simp only [joined,LinearMap.coe_mk,AddHom.coe_mk,l,r,map_zero,zero_add]
    rfl

variable {m : ℕ} {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
  {R : Representative (2*(m+1)) A} {S : Sphere (m+1)} {c : Core S.P R.M Z R.f}
  {hk : 3 ≤ m+1} (P : Presentation R S c hk)
  {n : ℕ} {i : Fin n} {a : Fin n → Core S.P R.M Z R.f}
  (L : Patch (m+1) S.P R.M (fun j => (a j).u) i)

def rows (t : Cone m) (Q : Y (m+1) →L[ℝ] E R.b.ambient) : NormRows (m+1) :=
  LinearMap.toMatrix' ((cartesian _).toLinearMap.comp
    ((P.N t).toContinuousLinearMap.adjoint.toLinearMap.comp (Q.toLinearMap.comp unpack)))

lemma read_back (t : Cone m) (Q : Y (m+1) →L[ℝ] E R.b.ambient)
    (hq : ∀ v, (Q v).ofLp ∈ normalSpace R S c (P.charts.point t)) (v : Joined (m+1)) :
    P.N t ((cartesian _).symm (toLin' (rows P t Q) v)) = Q (unpack v) := by
  unfold rows
  rw [toLin'_toMatrix']
  exact Evaluation.coordinates_of_frame P t _ (hq _)

def coord (e : E k ≃L[ℝ] E k) := ((cartesian _).symm.trans e).trans (cartesian _)

lemma coord_sign (e : E k ≃L[ℝ] E k) :
    (LinearSignSpec.sign e : ℝ) = Real.sign (LinearMap.toMatrix' (coord e).toLinearEquiv.toLinearMap).det := by
  rw [LinearMap.det_toMatrix',← LinearEquiv.coe_det]
  change _ = Real.sign (LinearEquiv.det (((cartesian k).toLinearEquiv.symm.trans
    e.toLinearEquiv).trans (cartesian k).toLinearEquiv)).val
  rw [LinearEquiv.det_conj,LinearSignSpec.sign]
  rcases (LinearEquiv.det e.toLinearEquiv).ne_zero.lt_or_gt with h|h
  · rw [ite_eq_right h.not_gt,Real.sign_of_neg h]; norm_num
  · rw [ite_eq_left h,Real.sign_of_pos h]; norm_num


lemma wt_transfer {c' : Core S.P R.M Z R.f} (B : Presentation R S c' hk)
    (t u : Cone m) (Q : Y (m+1) →L[ℝ] E R.b.ambient) (T : Tang (m+1))
    (hq : ∀ v, (Q v).ofLp ∈ normalSpace R S c (P.charts.point t))
    (hr : ∀ v, (Q v).ofLp ∈ normalSpace R S c' (B.charts.point u))
    (e : E (m+1) ≃L[ℝ] E (m+1)) (he : ∀ v, B.N u (e v) = P.N t v)
    (hn : wt T (rows P t Q) ≠ 0) :
    Real.sign (wt T (rows B u Q)) =
      (LinearSignSpec.sign e : ℝ) * Real.sign (wt T (rows P t Q)) := by
  let C := LinearMap.toMatrix' (coord e).toLinearEquiv.toLinearMap
  have hc : C.det ≠ 0 := by
    unfold C
    rw [LinearMap.det_toMatrix',← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have h : rows B u Q = C * rows P t Q := by
    apply toLin'.injective
    rw [toLin'_mul]
    unfold C
    rw [toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    apply (cartesian _).symm.injective
    apply (B.N u).injective
    rw [read_back B u Q hr]
    change _ = B.N u ((cartesian _).symm ((cartesian _) (e ((cartesian _).symm
      (toLin' (rows P t Q) v)))))
    rw [ContinuousLinearEquiv.symm_apply_apply,he,read_back P t Q hq]
  rw [h,wt_change,smul_sign hc hn,coord_sign]

abbrev derivAt (c : Core S.P R.M Z R.f) (d : ℝ) (x : X (m+1)) :=
  fderiv ℝ (written L.e L.c d c.u) x

def weight (d : ℝ) (x : X (m+1)) (t : Cone m) :=
  wt (cols (derivAt L c d x)) (rows P t (quotient L P d x))

variable {d : ℝ} {x : X (m+1)}

lemma regular (hi : Immersion S.P R.M c.u) (hd : 0 < d)
    (hx : d • x ∈ L.e.source) (hp : c.u (source L d x) ∈ L.c.target) :
    ContinuousAt (derivAt L c d) x ∧ Function.Injective (toLin' (cols (derivAt L c d x))) := by
  constructor
  · let A : X (m+1) →L[ℝ] X (m+1) := d • ContinuousLinearMap.id ℝ _
    let B : Y (m+1) →L[ℝ] Y (m+1) := d⁻¹ • ContinuousLinearMap.id ℝ _
    have sm : ContMDiffAt 𝓘(ℝ,X (m+1)) 𝓘(ℝ,Y (m+1)) ∞
        (B ∘ L.c.symm ∘ c.u ∘ L.e ∘ A) x :=
      B.contMDiff.contMDiffAt.comp x ((L.ci _ hp).comp x
        ((hi.1 _).comp x ((L.es _ hx).comp x A.contMDiff.contMDiffAt)))
    exact (contMDiffAt_iff_contDiffAt.mp sm).continuousAt_fderiv (by simp)
  unfold cols
  rw [toLin'_toMatrix']
  intro v w h
  have e : derivAt L c d x v = derivAt L c d x w := congrArg unpack h
  have hL : L.e.MDifferentiable 𝓘(ℝ,X (m+1)) S.P.model :=
    ⟨fun z hz => ((L.es z hz).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
      fun q hq => ((L.ei q hq).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  have eq := (push_rule L hi hd hx hp v).symm.trans
    ((congrArg (push L (c.u (source L d x))) e).trans (push_rule L hi hd hx hp w))
  exact (hL.mfderiv hx).injective (hi.2 _ (R.b.regular.2.2 _ ((cartesian _).symm.injective eq)))

lemma qmem (t : Cone m) (ht : P.charts.point t = source L d x) (v : Y (m+1)) :
    (quotient L P d x v).ofLp ∈ normalSpace R S c (P.charts.point t) := by
  rw [ht]
  exact quotient_mem P L _ _ _

lemma kernel (hi : Immersion S.P R.M c.u) (hd : 0 < d)
    (hx : d • x ∈ L.e.source) (hp : c.u (source L d x) ∈ L.c.target)
    (t : Cone m) (ht : P.charts.point t = source L d x) (v : Joined (m+1)) :
    toLin' (rows P t (quotient L P d x)) v = 0 ↔
      ∃ w, toLin' (cols (derivAt L c d x)) w = v := by
  rw [← (cartesian _).symm.map_eq_zero_iff,← (P.N t).map_eq_zero_iff]
  erw [read_back P t _ (qmem P L t ht),quotient_zero P L hi hd hx hp,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,cols,toLin'_toMatrix']
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,(congrArg pack hw).trans (rejoin v)⟩
  · rintro ⟨w,rfl⟩
    exact ⟨w,rfl⟩
  · exact (P.N t).injective

lemma weight_ne (hi : Immersion S.P R.M c.u) (hd : 0 < d)
    (hx : d • x ∈ L.e.source) (hp : c.u (source L d x) ∈ L.c.target)
    (t : Cone m) (ht : P.charts.point t = source L d x) :
    weight P L d x t ≠ 0 :=
  wt_ne (regular L hi hd hx hp).2 (kernel P L hi hd hx hp t ht)


/-- At the poles the frames coincide. At the equator the transition
has positive determinant, so the sign descends through the two cones. -/
lemma same_point (hi : Immersion S.P R.M c.u) (hd : 0 < d)
    (hx : d • x ∈ L.e.source) (hp : c.u (source L d x) ∈ L.c.target)
    (t u : Cone m) (ht : P.charts.point t = source L d x) (hu : P.charts.point u = source L d x) :
    Real.sign (weight P L d x t) = Real.sign (weight P L d x u) := by
  obtain ⟨b,r,y⟩ := t
  obtain ⟨b',r',y'⟩ := u
  obtain ⟨rfl,h₁,h₂⟩ := (P.charts.fibers _ _ _ _ _ _).mp (ht.trans hu.symm)
  rcases h₁ with h|rfl
  · subst r
    have e := h₂.resolve_left zero_ne_one
    subst b'
    unfold weight rows
    rw [P.pole b y y']
  rcases h₂ with h|rfl
  · subst r
    have aux (h : P.charts.point (false,1,y) = source L d x)
        (g : P.charts.point (true,1,y) = source L d x) :
        Real.sign (weight P L d x (true,1,y)) = Real.sign (weight P L d x (false,1,y)) := by
      let e := (iso (P.a y).val).toContinuousLinearEquiv
      have he : LinearSignSpec.sign e = 1 := by
        unfold LinearSignSpec.sign
        apply ite_eq_left
        rw [LinearEquiv.coe_det]
        exact (P.a y).property rfl
      have eq := wt_transfer P P _ _ _ _ (qmem P L _ h) (qmem P L _ g)
        e (P.change y) (weight_ne P L hi hd hx hp _ h)
      rw [he,Int.cast_one,one_mul] at eq
      exact eq
    cases b <;> cases b'
    · rfl
    · exact (aux ht hu).symm
    · exact aux hu ht
    · rfl
  rfl

lemma cont_wt {V : Type} [TopologicalSpace V] {T : V → Tang k} {N : V → NormRows k}
    (ht : Continuous T) (hn : Continuous N) : Continuous fun v => wt (T v) (N v) := by
  have h : Continuous fun v => fromRows (T v)ᵀ (N v) := by
    apply continuous_matrix
    intro i j
    cases i with
    | inl l => exact ht.matrix_elem j l
    | inr l => exact hn.matrix_elem l j
  exact h.matrix_det.mul (ht.matrix_transpose.matrix_mul ht).matrix_det

lemma cont_weight (hi : Immersion S.P R.M c.u) (hd : 0 < d)
    (hx : ∀ x ∈ Kink.disk (m+1), d • x ∈ L.e.source)
    (hp : ∀ x ∈ Kink.disk (m+1), c.u (source L d x) ∈ L.c.target) :
    ContinuousOn (fun z : X (m+1) × Cone m => weight P L d z.1 z.2)
      (Kink.disk (m+1) ×ˢ univ) := by
  let W := ↥(Kink.disk (m+1) ×ˢ (univ : Set (Cone m)))
  let f (z : W) := z.val.1
  let g (z : W) := z.val.2
  have cf : Continuous f := continuous_fst.comp continuous_subtype_val
  have cg : Continuous g := continuous_snd.comp continuous_subtype_val
  have ct : Continuous (fun z : W => derivAt L c d (f z)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (regular L hi hd (hx _ z.property.1) (hp _ z.property.1)).1.comp (f := f) cf.continuousAt
  have cq : Continuous (fun z : W => quotient L P d (f z)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (quotient_cont P L (hx _ z.property.1) (hp _ z.property.1)).comp (f := f) cf.continuousAt
  have cn : Continuous (fun z : W => (P.N (g z)).toContinuousLinearMap) :=
    continuous_clm_apply.mpr fun v => P.cont.comp (cg.prodMk continuous_const)
  rw [continuousOn_iff_continuous_domRestrict]
  apply cont_wt (T := fun z : W => cols (derivAt L c d (f z)))
    (N := fun z : W => rows P (g z) (quotient L P d (f z)))
  · apply continuous_matrix
    intro i j
    exact (continuous_apply i).comp (pack.toContinuousLinearMap.continuous.comp
      (ct.clm_apply (continuous_const (y := Pi.single j 1))))
  · apply continuous_matrix
    intro i j
    exact (continuous_apply i).comp ((cartesian _).continuous.comp
      ((ContinuousLinearMap.adjoint.continuous.comp cn).clm_apply
        (cq.clm_apply (continuous_const (y := unpack (Pi.single j 1))))))

lemma disk_props (m : ℕ) : IsCompact (Kink.disk (m+1)) ∧ _root_.IsPreconnected (Kink.disk (m+1)) := by
  have e : Kink.disk (m+1) = cartesian (m+1) '' Metric.closedBall 0 60 := by
    ext x
    obtain ⟨v,rfl⟩ := (cartesian _).surjective x
    rw [(cartesian _).injective.mem_set_image,Metric.mem_closedBall,dist_zero_right]
    change radiusSq (cartesian _ v) ≤ 3600 ↔ _
    rw [radius_norm]
    constructor <;> intro h <;> nlinarith [norm_nonneg v]
  rw [e]
  exact ⟨(isCompact_closedBall _ _).image (cartesian _).continuous,
    (convex_closedBall _ _).isPreconnected.image _ (cartesian _).continuous.continuousOn⟩

lemma transport (hi : Immersion S.P R.M c.u) (hd : 0 < d)
    (hx : ∀ x ∈ Kink.disk (m+1), d • x ∈ L.e.source)
    (hp : ∀ x ∈ Kink.disk (m+1), c.u (source L d x) ∈ L.c.target)
    (x y : X (m+1)) (h : x ∈ Kink.disk (m+1)) (g : y ∈ Kink.disk (m+1))
    (t u : Cone m) (ht : P.charts.point t = source L d x) (hu : P.charts.point u = source L d y) :
    Real.sign (weight P L d x t) = Real.sign (weight P L d y u) := by
  let : CompactSpace (sphere m) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have cs : ContinuousOn (source L d) (Kink.disk (m+1)) := fun z hz =>
    ((L.e.continuousAt (hx z hz)).comp (f := fun v => d • v) (by fun_prop)).continuousWithinAt
  exact descend _ (disk_props m).1 (disk_props m).2 _ P.charts.point.continuous P.charts.onto
    _ cs _ (cont_weight P L hi hd hx hp)
    (fun z hz => weight_ne P L hi hd (hx z hz) (hp z hz))
    (fun z hz => same_point P L hi hd (hx z hz) (hp z hz)) x y h g t u ht hu


lemma matrix_equiv (C : Matrix (Fin k) (Fin k) ℝ) (hc : C.det ≠ 0) :
    ∃ e : E k ≃L[ℝ] E k, (LinearSignSpec.sign e : ℝ) = Real.sign C.det ∧
      ∀ v, e v = (cartesian _).symm (toLin' C (cartesian _ v)) := by
  have h : (toLin' C).det ≠ 0 := by rw [← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin']; exact hc
  let f := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr h)
  let e := ((cartesian _).trans f.toContinuousLinearEquiv).trans (cartesian _).symm
  have he (v) : e v = (cartesian _).symm (toLin' C (cartesian _ v)) := by
    change (cartesian _).symm (f.toLinearMap _) = _
    rw [show f.toLinearMap = toLin' C from LinearMap.coe_equivOfIsUnitDet _]
    rfl
  refine ⟨e,?_,he⟩
  have eq : (coord e).toLinearEquiv.toLinearMap = toLin' C := by
    apply LinearMap.ext
    intro v
    change cartesian _ (e ((cartesian _).symm v)) = _
    rw [he,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  rw [coord_sign,eq,LinearMap.toMatrix'_toLin']

variable {L} {s : ℝ} (D : Patch.Result a L s)
    (P₀ : Presentation R S (a i) hk) (B : Presentation R S D.b hk)
    {b : EulerOb.diskH (m+1)} {F : (H (m+1)).obj (normalPair R S (a i)) →+ ℤ}
    {G : (H (m+1)).obj (normalPair R S D.b) →+ ℤ} {δ : ℤ}

/-- Only at the test point do we use the specific complement from the
kink. Its normal coordinate matrix is the lower right block after
multiplication by the tangent-first joined frame. -/
lemma chart_action (hb : DiskDegree.Gen b)
    (hG : ∀ t, G ((H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ fiber B t) b) = δ)
    (hx : x ∈ Kink.disk (m+1)) (hd : basisDet (patchMap D) x ≠ 0)
    (u : Cone m) (hu : B.charts.point u = insertPoint D x) :
    (G ((H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ chartFiber D B x hx hd) b) : ℝ) =
      Real.sign (weight B L D.d x u) * Real.sign (basisDet (patchMap D) x) * δ := by
  let T := cols (derivAt L D.b D.d x)
  let N := rows B u (quotient L B D.d x)
  let U := LinearMap.toMatrix' (pack.comp (liftLinear (k := m+1)))
  have hi := (regular L (new_immersion D) D.pos (D.chart x hx).1 (new_target D hx)).2
  have hn : N * T = 0 := by
    apply toLin'.injective
    rw [toLin'_mul,map_zero]
    apply LinearMap.ext
    intro v
    exact (kernel B L (new_immersion D) D.pos (D.chart x hx).1 (new_target D hx) u hu _).mpr ⟨v,rfl⟩
  have hj : (fromCols T U).det = basisDet (patchMap D) x := join_eq _ _
  have hw := weight_ne B L (new_immersion D) D.pos (D.chart x hx).1 (new_target D hx) u hu
  have hs : Real.sign (N*U).det =
      Real.sign (weight B L D.d x u) * Real.sign (basisDet (patchMap D) x) := by
    rw [← hj]
    exact wt_join hi hn (hj ▸ hd) hw
  have hc : (N*U).det ≠ 0 := by
    intro h
    exact mul_ne_zero (mt Real.sign_eq_zero_iff.mp hw) (mt Real.sign_eq_zero_iff.mp hd)
      (hs.symm.trans (Real.sign_eq_zero_iff.mpr h))
  obtain ⟨e,he,ev⟩ := matrix_equiv _ hc
  have eq (v : E (m+1)) : (chartFiber D B x hx hd).map v = (fiber B u).map (e v) := by
    apply Subtype.ext
    apply Prod.ext hu.symm
    change quotient L B D.d x (liftLinear (cartesian _ v)) = B.N u (e v)
    rw [ev,toLin'_mul,LinearMap.comp_apply]
    unfold U N
    rw [toLin'_toMatrix',read_back B u _ (qmem B L u hu)]
    rfl
  rw [fiber_change (by omega) _ _ e eq b hb,map_zsmul,hG,smul_eq_mul,Int.cast_mul,he,hs]

lemma collar_sign (hb : DiskDegree.Gen b) (hc : Compatible P₀ D B b F G δ)
    (q : S.P) (hq : q ∈ collar D) (t u : Cone m)
    (ht : P₀.charts.point t = q) (hu : B.charts.point u = q)
    (e : E (m+1) ≃L[ℝ] E (m+1)) (he : ∀ v, B.N u (e v) = P₀.N t v) :
    (LinearSignSpec.sign e : ℝ) * δ = 1 := by
  let j : DiskSpec.punctured (m+1) ⟶ commonPair D :=
    ⟨TopCat.ofHom ⟨fun v => ⟨inFrame P₀ t v,show P₀.charts.point t ∈ collar D from ht.symm ▸ hq⟩,
      (inFrame_cont P₀ continuous_const continuous_id).subtype_mk _⟩,fun _ h => inFrame_ne P₀ t h⟩
  have eq (v : E (m+1)) : (j ≫ newInclusion D).map v = (fiber B u).map (e v) :=
    Subtype.ext (Prod.ext (ht.trans hu.symm) (he v).symm)
  have ch := fiber_change (by omega) _ _ e eq b hb
  have h := hc.2.2.2 ((H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ j) b)
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← Functor.map_comp,← Functor.map_comp] at h
  change F ((H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ fiber P₀ t) b) =
    G ((H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ j ≫ newInclusion D) b) at h
  rw [hc.2.1,ch,map_zsmul,hc.2.2.1,smul_eq_mul] at h
  exact_mod_cast h.symm


/-- The unscaled horizontal sheet fixes the comparison before the new immersion is chosen. -/
def reference (P : Presentation R S (a i) hk)
    (L : Patch (m+1) S.P R.M (fun j => (a j).u) i) (t : Cone m) :=
  wt (cols (fderiv ℝ (fun y : X (m+1) => (y,(0 : X (m+1)))) 0))
    (rows P t (quotient L P 1 0))

lemma center_weight (t : Cone m) :
    weight P₀ L D.d 0 t = reference P₀ L t := by
  have h : (0 : X (m+1)) ∈ Kink.disk (m+1) := by
    change radiusSq (0 : X (m+1)) ≤ 3600
    simp [radiusSq]
  unfold weight derivAt reference
  rw [(D.chart 0 h).2.2.2.1.fderiv_eq]
  simp only [quotient,source,smul_zero]

/-- Compare at radius 55, inside both charts and outside the support of
the change. Transport back separately on the old and new disks. -/
lemma compare_weight (hi : Immersion S.P R.M (a i).u) (hb : DiskDegree.Gen b)
    (hc : Compatible P₀ D B b F G δ) (t₀ : Cone m) (ht₀ : P₀.charts.point t₀ = L.e 0)
    (hx : x ∈ Kink.disk (m+1)) (u : Cone m) (hu : B.charts.point u = insertPoint D x) :
    reference P₀ L t₀ ≠ 0 ∧
      Real.sign (weight B L D.d x u) * δ = Real.sign (reference P₀ L t₀) := by
  have h0 : (0 : X (m+1)) ∈ Kink.disk (m+1) := by
    change radiusSq (0 : X (m+1)) ≤ 3600
    simp [radiusSq]
  have h₀ : P₀.charts.point t₀ = source L D.d 0 := by simpa [source] using ht₀
  rw [← center_weight D P₀]
  refine ⟨weight_ne P₀ L hi D.pos (D.chart _ h0).1 (old_target D h0) _ h₀,?_⟩
  let y := axis (m+1) 55
  have hy : radiusSq y = 3025 := by
    simp [y,radiusSq,axis,ite_pow]
    norm_num
  have h : y ∈ Kink.disk (m+1) := by
    change radiusSq y ≤ 3600
    rw [hy]; norm_num
  let q := insertPoint D y
  have co : q ∈ collar D := by
    rintro ⟨w,hw,ew⟩
    have hw' : radiusSq w ≤ 2601 := hw
    have eq : w = y := insert_inj D (le_trans hw' (by norm_num : (2601:ℝ) ≤ 3600)) h ew
    rw [eq,hy] at hw'
    norm_num at hw'
  have out : q ∈ Evaluation.outside D := by
    rintro ⟨w,hw,ew⟩
    exact co ⟨w,le_of_lt (show radiusSq w < 2601 from hw),ew⟩
  obtain ⟨t,ht⟩ := P₀.charts.onto q
  obtain ⟨v,hv⟩ := B.charts.onto q
  obtain ⟨e,he⟩ := Evaluation.transition D P₀ B ⟨q,out⟩ t v ht hv
  have ec := collar_sign D P₀ B hb hc q co t v ht hv e he
  have dom := fun z hz => (D.chart z hz).1
  rw [transport B L (new_immersion D) D.pos dom (fun _ => new_target D) x y hx h u v hu hv,
    transport P₀ L hi D.pos dom (fun _ => old_target D) 0 y h0 h t₀ t h₀ ht]
  have same := (D.chart y h).2.2.2.2 (by rw [hy]; norm_num)
  have eq : derivAt L D.b D.d y = derivAt L (a i) D.d y := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(insert_cont D h).eventually same] with z hz
    exact congrArg (fun p => D.d⁻¹ • L.c.symm p) hz
  have eqQ := quotient_congr P₀ L B same
  have hn := weight_ne P₀ L hi D.pos (D.chart y h).1 (old_target D h) t ht
  have hm := qmem B L (d := D.d) (x := y) v hv
  rw [eqQ] at hm
  have tr := wt_transfer P₀ B t v _ _ (qmem P₀ L (d := D.d) (x := y) t ht) hm e he hn
  unfold weight
  rw [eq,eqQ,tr,mul_right_comm,ec,one_mul]

end Orientation
open IndexGeometry.TOP08.EvenKinkDegree.Orientation

theorem orientation : Spec.orientation := by
  intro m hk _ Z A R S n a pos i P _ L b hb
  obtain ⟨t,ht⟩ := P.charts.onto (L.e 0)
  let τ : ℤ := if 0 < reference P L t then 1 else -1
  refine ⟨τ,by unfold τ; split <;> simp,?_⟩
  intro s _ D B F G δ hc x _ hx hd
  obtain ⟨u,hu⟩ := B.charts.onto (insertPoint D x)
  obtain ⟨hn,he⟩ := compare_weight D P B (pos.1 i).1 hb.1 hc t ht hx u hu
  have hτ : (τ : ℝ) = Real.sign (reference P L t) := by
    unfold τ
    rcases hn.lt_or_gt with h|h
    · simp [h.not_gt,Real.sign_of_neg h]
    · simp [h,Real.sign_of_pos h]
  rw [chart_action D B hb.1 hc.2.2.1 hx hd u hu,mul_right_comm,he,hτ]

end IndexGeometry.TOP08.EvenKinkDegree

