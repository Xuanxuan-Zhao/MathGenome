import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorStages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomRankPoint
import Batteries.Tactic.OpenPrivate
noncomputable section
open JointGeometry.Spectra.Specs JointTopology.Bundles JointTopology.Bundles.Grass
open JointTopology.Bundles.Frames Topology Set
open scoped unitInterval OnePoint Topology
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
namespace Radial
open BottSpaceSpec ThomLevels ThomFunctorSpec Block Charts
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
variable {B : BU} {P : Base B} {A : Utower} {r N : ℕ}

/-- A vector in the closed unit ball, together with the remaining radius.
At radius one the vector represents the point at infinity. -/
def ballSet (r : ℕ) : Set (Std ℂ r × ℝ) :=
  {z | ‖eu z.1‖ + z.2 = 1 ∧ 0 ≤ z.2}

abbrev Ball (r : ℕ) := ↥(ballSet r)

instance ballCompact : CompactSpace (Ball r) := by
  have cl : IsClosed (ballSet r) :=
    (isClosed_eq ((eu.continuous.comp continuous_fst).norm.add continuous_snd)
      continuous_const).inter (isClosed_le continuous_const continuous_snd)
  apply isCompact_iff_compactSpace.mp
  apply (((isCompact_closedBall (0 : Euc ℂ r) 1).image eu.symm.continuous).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset cl
  rintro ⟨v,s⟩ ⟨h,k⟩
  change ‖eu v‖ + s = 1 at h
  change 0 ≤ s at k
  exact ⟨⟨eu v,by rw [Metric.mem_closedBall,dist_zero_right]; linarith,eu.symm_apply_apply _⟩,
    k,by change s ≤ 1; linarith [norm_nonneg (eu v)]⟩

def den (z : I × Ball r) := z.2.val.2 - (z.1 : ℝ)/2
def expand (z : I × Ball r) : OnePoint (Std ℂ r) :=
  if 0 < den z then OnePoint.some (((den z : ℂ)⁻¹) • z.2.val.1) else ∞

theorem den_cont : Continuous (den (r := r)) :=
  (continuous_subtype_val.comp continuous_snd).snd.sub
    ((continuous_subtype_val.comp continuous_fst).div_const 2)

theorem vanishes (z : I × Ball r) (h : den z = 0) : z.2.val.1 ≠ 0 := by
  intro e
  have b := z.2.property.1
  rw [e,map_zero,norm_zero] at b
  unfold den at h
  linarith [z.1.property.2]

theorem closedFinite (C : Set (OnePoint (Std ℂ r))) (hc : IsClosed C) (hi : ∞ ∉ C) :
    IsClosed (expand ⁻¹' C) := by
  let K := (OnePoint.some ⁻¹' C : Set (Std ℂ r))
  have ck : IsCompact K := ((OnePoint.isClosed_iff_of_notMem hi).mp hc).2
  let D : Set ((I × Ball r) × Std ℂ r) :=
    {p | 0 ≤ den p.1 ∧ p.1.2.val.1 = (den p.1 : ℂ) • p.2}
  have hd : IsClosed D := (isClosed_le continuous_const (den_cont.comp continuous_fst)).inter
    (isClosed_eq (continuous_subtype_val.comp continuous_fst.snd).fst
      ((Complex.continuous_ofReal.comp (den_cont.comp continuous_fst)).smul continuous_snd))
  have e : expand ⁻¹' C = Prod.fst '' ((univ ×ˢ K) ∩ D) := by
    ext z
    constructor
    · intro hz
      change expand z ∈ C at hz
      unfold expand at hz
      split at hz
      next hp =>
        exact ⟨(z,_),⟨⟨trivial,hz⟩,hp.le,(smul_inv_smul₀
          (Complex.ofReal_ne_zero.mpr hp.ne') _).symm⟩,rfl⟩
      next => exact (hi hz).elim
    · rintro ⟨⟨z,w⟩,⟨⟨_,hw⟩,h,e⟩,rfl⟩
      change z.2.val.1 = (den z : ℂ) • w at e
      have hp : 0 < den z := lt_of_le_of_ne h fun k =>
        vanishes z k.symm (by rw [e,← k]; simp)
      change expand z ∈ C
      rw [expand,ite_eq_left hp,e,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
      exact hw
  rw [e]
  exact (((isCompact_univ.prod ck).inter_right hd).image continuous_fst).isClosed

theorem expand_cont : Continuous (expand (r := r)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : 0 < den z
  · have cont : ContinuousAt (fun p : I × Ball r =>
        OnePoint.some ((den p : ℂ)⁻¹ • p.2.val.1)) z :=
      OnePoint.continuous_coe.continuousAt.comp
        (((Complex.continuous_ofReal.comp den_cont).continuousAt.inv₀
          (Complex.ofReal_ne_zero.mpr h.ne')).smul
          (continuous_subtype_val.comp continuous_snd).fst.continuousAt)
    exact cont.congr (Filter.EventuallyEq.symm (Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const den_cont).mem_nhds h) fun p hp => ite_eq_left hp))
  · rw [ContinuousAt,show expand z = ∞ from ite_eq_right h]
    apply Filter.tendsto_def.mpr
    intro s hs
    obtain ⟨u,hu,ho,hm⟩ := mem_nhds_iff.mp hs
    have c := closedFinite uᶜ ho.isClosed_compl (not_not.mpr hm)
    exact Filter.mem_of_superset (c.isOpen_compl.mem_nhds (x := z) (by
      change ¬ expand z ∈ uᶜ
      rw [show expand z = ∞ from ite_eq_right h]
      exact not_not.mpr hm)) (fun _ hy => hu (not_not.mp hy))


theorem hasCoordinates (w : Std ℂ r) :
    ∃ d : Ball r, expand (0,d) = OnePoint.some w := by
  let s := (1 + ‖eu w‖)⁻¹
  have hs : 0 < s := by unfold s; positivity
  let d : Ball r := ⟨((s : ℂ) • w,s),by
    refine ⟨?_,hs.le⟩
    change ‖eu ((s : ℂ) • w)‖ + s = 1
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le]
    rw [show s * ‖eu w‖ + s = s * (1 + ‖eu w‖) by ring]
    exact inv_mul_cancel₀ (show 1 + ‖eu w‖ ≠ 0 by positivity)⟩
  have e : den (0,d) = s := by simp [den,d]
  exact ⟨d,by rw [expand,e,ite_eq_left hs]; exact congrArg OnePoint.some (inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hs.ne') w)⟩

def coord (d : Ball r) : Std ℂ r := (d.val.2 : ℂ)⁻¹ • d.val.1

theorem resolve (d : Ball r) (h : 0 < d.val.2) :
    d.val.2 * (1 + ‖eu (coord d)‖) = 1 ∧ d.val.1 = (d.val.2 : ℂ) • coord d := by
  have e : d.val.1 = (d.val.2 : ℂ) • coord d :=
    (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h.ne') _).symm
  have k := d.property.1
  rw [e,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg h.le] at k
  exact ⟨by rw [mul_add,mul_one,add_comm]; exact k,e⟩

def pointAt (A : Utower) {x : P.X} {a : Frame ℂ r N} (ha : At P x a) :
    OnePoint (Std ℂ r) → level P A r :=
  OnePoint.rec (level P A r).point (entry A ha)

def move (A : Utower) {x : P.X} {a : Frame ℂ r N} (ha : At P x a)
    (d : Ball r) (t : I) := pointAt A ha (expand (t,d))

theorem move_zero {x : P.X} {a : Frame ℂ r N} (ha : At P x a)
    (d : Ball r) (h : 0 < d.val.2) :
    move A ha d 0 = entry A ha (coord d) := by
  rw [move,expand,show den (0,d) = d.val.2 by simp [den],ite_eq_left h]
  rfl

theorem move_end {x : P.X} {a : Frame ℂ r N} (ha : At P x a)
    (d : Ball r) (t : I) (h : den (t,d) ≤ 0) :
    move A ha d t = (level P A r).point := by
  rw [move,expand,ite_eq_right (not_lt.mpr h)]
  rfl

theorem norm_frame (a : Frame ℂ r N) (v : Std ℂ r) :
    ‖eu (fun i : Fin N => a.eval v i.val)‖ = ‖eu v‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ) (x := eu v),
    eu_pair,eu_pair,finitePair]



theorem haus (P : Base B) (A : Utower) (r : ℕ) : T2Space (level P A r) := by
  let := (A.U r).cw
  have ht : T2Space (A.level r) := inferInstanceAs (T2Space (A.U r).space)
  let v := vector P A r
  let S : Set (level P A r) := {x | v x ≠ A.pt r}
  have ho : IsOpen S := isOpen_ne_fun v.hom.continuous continuous_const
  obtain ⟨f,hf⟩ := recoverParameter (P := P) (A := A) (r := r)
    (⟨Subtype.val,continuous_subtype_val⟩ : C(S,level P A r))
    (fun x e => x.property (congrArg v e))
  have ts : T2Space S := by
    apply T2Space.of_injective_continuous (f := fun x : S => (f x,v x.val)) _
      (f.continuous.prodMk (v.hom.continuous.comp continuous_subtype_val))
    intro x y e
    obtain ⟨a,ha,ea⟩ := hf x
    obtain ⟨b,hb,eb⟩ := hf y
    have u : f x = f y := congrArg Prod.fst e
    have w : a = b := (congrArg v ea).symm.trans
      ((congrArg Prod.snd e).trans (congrArg v eb))
    apply Subtype.ext
    exact ea.trans ((by congr 1 : mk P A r (f x) a ha = mk P A r (f y) b hb).trans eb.symm)
  have zero (x : level P A r) (h : v x = A.pt r) : x = (level P A r).point := by
    rcases levelCases x with e|⟨a,b,c,rfl⟩
    · exact e
    exact q_pt (z := .inl ⟨(a,b),c⟩) h
  apply t2Space_iff_nhds.mpr
  intro x y h
  by_cases e : v x = v y
  · have hx : x ∈ S := fun k => h ((zero x k).trans (zero y (e.symm.trans k)).symm)
    have hy : y ∈ S := fun k => hx (e.trans k)
    obtain ⟨u,w,hu,hw,ux,wy,d⟩ := t2_separation
      (show (⟨x,hx⟩ : S) ≠ ⟨y,hy⟩ from fun k => h (congrArg Subtype.val k))
    exact ⟨_,(ho.isOpenMap_subtype_val _ hu).mem_nhds ⟨_,ux,rfl⟩,
      _,(ho.isOpenMap_subtype_val _ hw).mem_nhds ⟨_,wy,rfl⟩,
      disjoint_image_of_injective Subtype.val_injective d⟩
  obtain ⟨u,w,hu,hw,ux,wy,d⟩ := t2_separation e
  exact ⟨_,(hu.preimage v.hom.continuous).mem_nhds ux,
    _,(hw.preimage v.hom.continuous).mem_nhds wy,d.preimage v⟩

open private eq_collapse compactlyGenerated_prod_compact from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem entry_ne {x : P.X} {a : Frame ℂ r N} (ha : At P x a) (v : Std ℂ r) :
    entry A ha v ≠ (level P A r).point :=
  fun e => ThomRing.rep_ne A a v (congrArg (vector P A r) e)

theorem move_eq {x y : P.X} {a b : Frame ℂ r N}
    (ha : At P x a) (hb : At P y b) (d e : Ball r)
    (hd : 0 < d.val.2) (he : 0 < e.val.2)
    (h : entry A ha (coord d) = entry A hb (coord e)) (t : I) :
    d.val.2 = e.val.2 ∧ move A ha d t = move A hb e t := by
  have xy : x = y := by
    let u : Raw P A r := .inl ⟨(x,A.rep a (coord d)),.inr ⟨_,a,_,ha,rfl⟩⟩
    let v : Raw P A r := .inl ⟨(y,A.rep b (coord e)),.inr ⟨_,b,_,hb,rfl⟩⟩
    rcases (eq_collapse (infinity P A r) u v).mp h with k|k
    · exact congrArg (fun z => (fillBase P A r x z).val.1) k
    exact (ThomRing.rep_ne A a (coord d) k.1).elim
  subst y
  have hv : A.rep a (coord d) = A.rep b (coord e) := congrArg (vector P A r) h
  have ev : a.eval (coord d) = b.eval (coord e) :=
    congrArg (fun z : Utotal r N => z.vector.val)
      (OnePoint.coe_injective (((A.U r).emb N).injective hv))
  have hn : ‖eu (coord d)‖ = ‖eu (coord e)‖ := by
    rw [← norm_frame a,← norm_frame b (coord e),ev]
  obtain ⟨h₁,h₂⟩ := resolve d hd
  obtain ⟨h₃,h₄⟩ := resolve e he
  rw [hn] at h₁
  have hs := mul_right_cancel₀ (show 1 + ‖eu (coord e)‖ ≠ 0 by positivity) (h₁.trans h₃.symm)
  refine ⟨hs,?_⟩
  have eq : LinearMap.range a.eval = LinearMap.range b.eval :=
    congrArg Plane.space ((B.tower.emb r).injective (Eq.trans (Eq.symm ha) hb))
  unfold move expand
  rw [show den (t,d) = den (t,e) by simp [den,hs]]
  split
  · have k : ∀ (v w : Std ℂ r), a.eval v = b.eval w → entry A ha v = entry A hb w := by
      intro v w h
      have l : A.rep a v = A.rep b w := ThomRing.equalComplex eq h
      unfold entry
      congr 1
    apply k
    rw [h₂,h₄,hs,map_smul,map_smul,map_smul,map_smul,ev]
  · rfl

def delay (t : I) (d : Ball r) : I :=
  ⟨max 0 (t.val - 2*d.val.2),le_max_left _ _,max_le zero_le_one
    (by linarith [t.property.2,d.property.2])⟩

variable {Z : BasedSpace.{0}} (g : C(level P A r,Z)) (p : C(I,Z))

def formula {x : P.X} {a : Frame ℂ r N} (ha : At P x a) (d : Ball r) (t : I) : Z :=
  if den (t,d) ≤ 0 then p (delay t d) else g (move A ha d t)

theorem formula_boundary {x : P.X} {a : Frame ℂ r N} (ha : At P x a)
    (d : Ball r) (t : I) (h : ¬ 0 < d.val.2) : formula g p ha d t = p t := by
  have e : delay t d = t := by
    apply Subtype.ext
    change max 0 (t.val - 2*d.val.2) = t.val
    rw [show d.val.2 = 0 from le_antisymm (not_lt.mp h) d.property.2]
    simp [max_eq_right t.property.1]
  rw [formula,ite_eq_left (show den (t,d) ≤ 0 by unfold den; linarith [t.property.1]),e]

theorem choosePath (f : C(P.X,Plane ℂ r ↑N))
    (hf : ∀ x, P.f x = B.tower.inc r (extendPlane le_top (f x)))
    (hp : p 0 = g (level P A r).point) (z : level P A r) :
    ∃ w : I → Z, w 0 = g z ∧ (z = (level P A r).point → w = p) ∧
      ∀ (x : P.X) (a : Frame ℂ r N) (ha : At P x a) (d : Ball r),
        z = move A ha d 0 → ∀ t, w t = formula g p ha d t := by
  by_cases hz : z = (level P A r).point
  · subst z
    refine ⟨p,hp,fun _ => rfl,?_⟩
    intro x a ha d h t
    apply (formula_boundary g p ha d t _).symm
    intro hd
    exact entry_ne ha _ ((move_zero ha d hd).symm.trans h.symm)
  obtain ⟨x,y,k,rfl⟩ := (levelCases z).resolve_left hz
  obtain ⟨a,ha⟩ := Charts.span_surjective (f x)
  have e : At P x a := by unfold At; rw [ha,hf]
  obtain ⟨v,rfl⟩ := coords e k (fun h => hz (q_pt (z := .inl ⟨(x,y),k⟩) h))
  obtain ⟨d,hd⟩ := hasCoordinates v
  have ds : 0 < d.val.2 := by
    by_contra hn
    rw [expand,ite_eq_right (show ¬ 0 < den (0,d) by simpa [den] using hn)] at hd
    exact OnePoint.coe_ne_infty v hd.symm
  have start : move A e d 0 = entry A e v := by rw [move,hd]; rfl
  refine ⟨formula g p e d,?_,fun h => (hz h).elim,?_⟩
  · rw [formula,ite_eq_right (show ¬ den (0,d) ≤ 0 by simpa [den] using ds),start]
    rfl
  intro x' b hb d' he t
  have ds' : 0 < d'.val.2 := by
    by_contra hn
    exact hz (he.trans (move_end hb d' 0 (by simpa [den] using not_lt.mp hn)))
  have h : entry A e (coord d) = entry A hb (coord d') :=
    (move_zero e d ds).symm.trans (start.trans (he.trans (move_zero hb d' ds')))
  obtain ⟨hs,hm⟩ := move_eq e hb d d' ds ds' h t
  have ht : delay t d = delay t d' := Subtype.ext (by simp [delay,hs])
  rw [formula,formula,hm,ht,show den (t,d) = den (t,d') by simp [den,hs]]

section Families
variable {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    {x : D → P.X} {a : D → Frame ℂ r N} {d : D → Ball r} {t : D → I}

theorem move_cont (A : Utower) (ha : ∀ u, At P (x u) (a u))
    (cx : Continuous x) (ca : Continuous a) (cd : Continuous d) (ct : Continuous t) :
    Continuous (fun u => move A (ha u) (d u) (t u)) := by
  let : CompactSpace (Frame ℂ r N) := frameCompact
  let : T2Space (Frame ℂ r N) := frameHausdorff
  let := A.haus r N
  let : T2Space (Utotal r N) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (Utotal r N) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let v (u : D) (w : OnePoint (Std ℂ r)) : A.level r :=
    (A.U r).inc N (OnePoint.map (fun b => evaluate (a u,b)) w)
  have supp (u : D) (w : OnePoint (Std ℂ r)) : Supports P A r (x u) (v u w) := by
    induction w using OnePoint.rec with
    | infty => exact .inl (A.basedInc r N)
    | coe b => exact .inr ⟨N,a u,b,ha u,rfl⟩
  have eq (u : D) (w : OnePoint (Std ℂ r)) :
      mk P A r (x u) (v u w) (supp u w) = pointAt A (ha u) w := by
    induction w using OnePoint.rec with
    | infty => exact q_pt (z := .inl ⟨(x u,v u ∞),supp u ∞⟩) (A.basedInc r N)
    | coe b => rfl
  let w := fun u => expand (t u,d u)
  have cv : Continuous (fun u => v u (w u)) := ((A.U r).emb N).continuous.comp
    ((properFamily _ (properEvaluation (Models.standard ℂ r N) inferInstance)).comp
      (ca.prodMk (expand_cont.comp (ct.prodMk cd))))
  let b : D → Raw P A r := fun u => .inl ⟨(x u,v u (w u)),supp u (w u)⟩
  have cb : Continuous b := continuous_inl.comp ((cx.prodMk cv).subtype_mk _)
  exact ((show Continuous (q P A r) from continuous_quot_mk).comp (intoK cb)).congr
    (fun u => eq u (w u))

theorem formula_cont (hp : p 0 = g (level P A r).point)
    (ha : ∀ u, At P (x u) (a u))
    (cx : Continuous x) (ca : Continuous a) (cd : Continuous d) (ct : Continuous t) :
    Continuous (fun u => formula g p (ha u) (d u) (t u)) := by
  have cl : Continuous (fun u => delay (t u) (d u)) :=
    (continuous_const.max ((continuous_subtype_val.comp ct).sub
      (continuous_const.mul (continuous_subtype_val.comp cd).snd))).subtype_mk _
  apply continuous_if_le (den_cont.comp (ct.prodMk cd)) continuous_const
    (p.continuous.comp cl).continuousOn
    (g.continuous.comp (move_cont A ha cx ca cd ct)).continuousOn
  intro u e
  change den (t u,d u) = 0 at e
  have h : delay (t u) (d u) = 0 := by
    apply Subtype.ext
    change max 0 ((t u).val - 2*(d u).val.2) = 0
    unfold den at e
    exact max_eq_left (by linarith)
  change p (delay (t u) (d u)) = g (move A (ha u) (d u) (t u))
  rw [h,hp,move_end _ _ _ e.le]

end Families

theorem probe (f : C(P.X,Plane ℂ r ↑N))
    (hf : ∀ x, P.f x = B.tower.inc r (extendPlane le_top (f x)))
    (hp : p 0 = g (level P A r).point)
    (w : level P A r → I → Z) (wp : w (level P A r).point = p)
    (hw : ∀ (x : P.X) (a : Frame ℂ r N) (ha : At P x a) (d : Ball r) (t : I),
      w (move A ha d 0) t = formula g p ha d t)
    (K : CompHaus.{0}) (t : C(K,I)) (b : C(K,KSpace (Raw P A r))) :
    Continuous (fun k => w (q P A r (b k)) (t k)) := by
  let := haus P A r
  let z : C(K,level P A r) :=
    ⟨_,(show Continuous (q P A r) from continuous_quot_mk).comp b.continuous⟩
  rcases isEmpty_or_nonempty P.X with h|hne
  · apply (p.continuous.comp t.continuous).congr
    intro k
    have h : q P A r (b k) = (level P A r).point := by
      rcases levelCases (q P A r (b k)) with e|⟨x,_⟩
      · exact e
      exact isEmptyElim x
    rw [h,wp]; rfl
  let x₀ := Classical.choice hne
  let x : C(K,P.X) :=
    ⟨fun k => (fillBase P A r x₀ (outK (b k))).val.1,
      (continuous_subtype_val.comp ((fillCont x₀).comp (forget.comp b.continuous))).fst⟩
  let := planeHaus r N
  let : CompactSpace (Frame ℂ r N) := frameCompact
  let : T2Space (Frame ℂ r N) := frameHausdorff
  let S : Set (K × Frame ℂ r N) := {u | spanMap u.2 = f (x u.1)}
  have hs : IsClosed S := isClosed_eq
    ((show Continuous (@spanMap ℂ _ r ↑N) from continuous_coinduced_rng).comp continuous_snd)
    (f.continuous.comp (x.continuous.comp continuous_fst))
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
  let D := S × Ball r
  let i : D → K := fun u => u.1.val.1
  let a : D → Frame ℂ r N := fun u => u.1.val.2
  have ci : Continuous i := (continuous_subtype_val.comp continuous_fst).fst
  have ca : Continuous a := (continuous_subtype_val.comp continuous_fst).snd
  have ha (u : D) : At P (x (i u)) (a u) := by
    unfold At
    rw [show spanMap (a u) = f (x (i u)) from u.1.property,hf]
  have cm := move_cont A ha (x.continuous.comp ci) ca
    (continuous_snd : Continuous (Prod.snd : D → Ball r)) (continuous_const (y := (0 : I)))
  have cf := formula_cont g p hp ha (x.continuous.comp ci) ca
    (continuous_snd : Continuous (Prod.snd : D → Ball r)) (t.continuous.comp ci)
  apply continuous_iff_isClosed.mpr
  intro U hU
  let L : Set K := {k | z k = (level P A r).point ∧ p (t k) ∈ U}
  let R : Set D := {u | z (i u) = move A (ha u) u.2 0 ∧
    formula g p (ha u) u.2 (t (i u)) ∈ U}
  have cl : IsClosed L := (isClosed_eq z.continuous continuous_const).inter
    (hU.preimage (p.continuous.comp t.continuous))
  have cr : IsClosed R := (isClosed_eq (z.continuous.comp ci) cm).inter (hU.preimage cf)
  have eq : (fun k => w (z k) (t k)) ⁻¹' U = L ∪ i '' R := by
    ext k
    change w (z k) (t k) ∈ U ↔ _
    constructor
    · intro hk
      by_cases ez : z k = (level P A r).point
      · rw [ez,wp] at hk
        exact .inl ⟨ez,hk⟩
      right
      obtain ⟨c,hc⟩ := Charts.span_surjective (f (x k))
      have e : At P (x k) c := by unfold At; rw [hc,hf]
      have rep : ∃ v, z k = entry A e v := by
        let l := fillBase P A r x₀ (outK (b k))
        have fill (j : Raw P A r) :
            q P A r (inK j) = q P A r (inK (.inl (fillBase P A r x₀ j) : Raw P A r)) := by
          rcases j with j|⟨⟩
          · rfl
          · exact (q_pt (P := P) (A := A) (r := r)
              (z := .inl ⟨(x₀,A.pt r),.inl rfl⟩) rfl).symm
        have hl : z k = mk P A r (x k) l.val.2 l.property := fill (outK (b k))
        obtain ⟨v,hv⟩ := coords e l.property (fun h =>
          ez (hl.trans (q_pt (z := .inl l) h)))
        refine ⟨v,hl.trans ?_⟩
        unfold entry
        congr 1
      obtain ⟨v,hv⟩ := rep
      obtain ⟨d,hd⟩ := hasCoordinates v
      have em : z k = move A e d 0 := by rw [hv,move,hd]; rfl
      rw [em,hw] at hk
      exact ⟨(⟨(k,c),hc⟩,d),⟨em,hk⟩,rfl⟩
    · rintro (⟨e,h⟩|⟨u,⟨e,h⟩,rfl⟩)
      · rw [e,wp]; exact h
      · rw [e,hw]; exact h
  change IsClosed ((fun k => w (z k) (t k)) ⁻¹' U)
  rw [eq]
  exact cl.union (cr.isCompact.image ci).isClosed

theorem extend (h : Presented P r) : Augmentation.ExtendsAtPoint (level P A r) := by
  intro Z _ g p hp
  obtain ⟨N,f,hf⟩ := h
  choose w h0 hpt hw using choosePath g p f hf hp
  refine ⟨⟨fun u => w u.2 u.1,?_⟩,h0,fun t => congrFun (hpt _ rfl) t⟩
  have hq : IsQuotientMap (q P A r) := isQuotientMap_quot_mk
  apply hq.continuous_lift_prod_right
  let e := Homeomorph.prodComm (KSpace (Raw P A r)) I
  let : UCompactlyGeneratedSpace.{0} (KSpace (Raw P A r) × I) :=
    compactlyGenerated_prod_compact I
  let : UCompactlyGeneratedSpace.{0} (I × KSpace (Raw P A r)) :=
    uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced
  refine continuous_from_uCompactlyGeneratedSpace _ fun K u => ?_
  exact probe g p f hf hp w (hpt _ rfl) (fun x a ha d => hw _ x a ha d rfl)
    K (ContinuousMap.fst.comp u) (ContinuousMap.snd.comp u)

end Radial

open BottSpaceSpec ThomLevels ThomFunctorSpec

theorem Augmentation.rankPoint {B : BU} {A : Utower} {P : Base B} {r : ℕ}
    (hp : Block.Presented P r) :
    T2Space (level P A r) ∧ Augmentation.ExtendsAtPoint (level P A r) :=
  ⟨Radial.haus P A r,Radial.extend hp⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior
