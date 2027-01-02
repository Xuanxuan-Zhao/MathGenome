import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideMorse
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestUpperInjection
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

noncomputable section
namespace IndexGeometry.TOP08.TestSphere.Upper
open JointTopology HandleData MorseData SideMorse Set Filter Topology
universe u
variable {d k j r n m : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}

abbrev Square := unitInterval × unitInterval

/-- Smooth a clamped extension on the plane. Its image has Hausdorff dimension
 at most two, so an arbitrarily small translation misses the origin. -/
theorem closeAvoid (f : Square → V k) (hf : Continuous f) (hk : 3 ≤ k) :
    ∃ g : Square → V k, Continuous g ∧ ∀ x, g x ≠ 0 ∧ ‖g x - f x‖ < 1/2 := by
  let p := projIcc (0:ℝ) 1 zero_le_one
  let e (x : Square) : ℝ × ℝ := (x.1.val,x.2.val)
  have hp := (LipschitzWith.projIcc (show (0:ℝ) ≤ 1 from zero_le_one)).uniformContinuous
  have hu : UniformContinuous (fun x : ℝ × ℝ => f (p x.1,p x.2)) :=
    (CompactSpace.uniformContinuous_of_continuous hf).comp
      ((hp.comp uniformContinuous_fst).prodMk (hp.comp uniformContinuous_snd))
  obtain ⟨g,hg,hclose⟩ := hu.exists_contDiff_dist_le (show (0:ℝ) < 1/4 by norm_num)
  have hd : Dense (range g)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    apply (hg.differentiable (by simp)).dimH_range_le.trans_lt
    simp [V, Module.finrank_prod]
    omega
  obtain ⟨y,hy,hn⟩ := hd.exists_dist_lt 0 (show (0:ℝ) < 1/4 by norm_num)
  rw [dist_comm,dist_zero_right] at hn
  refine ⟨fun x => g (e x) - y, (hg.continuous.comp (show Continuous e by unfold e; fun_prop)).sub
    continuous_const, fun x => ⟨fun h => hy ⟨_,sub_eq_zero.mp h⟩,?_⟩⟩
  have h := hclose (e x)
  simp only [p,e,projIcc_val,dist_eq_norm] at h
  rw [sub_right_comm]
  linarith [norm_sub_le (g (e x) - f x) y]

/-- Interpolate with the nonvanishing approximation only where the Tietze
 extension has norm below one. Normalization thus leaves the given data fixed. -/
theorem extendSphere {s : Set Square} (hs : IsClosed s) (hk : 3 ≤ k)
    (f : s → HandleData.Sphere k) (hf : Continuous f) :
    ∃ g : Square → HandleData.Sphere k, Continuous g ∧ ∀ x : s, g x = f x := by
  let _ : TietzeExtension.{0,0} (V k) :=
    .of_homeo (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).toHomeomorph
  obtain ⟨F,hF⟩ := ContinuousMap.exists_restrict_eq hs
    (⟨fun x => (f x).val, hf.subtype_val⟩ : C(s,V k))
  obtain ⟨g,cg,hg⟩ := closeAvoid F F.continuous hk
  let t (x : Square) := min 1 (max 0 (2-2*‖F x‖))
  have ct : Continuous t := by unfold t; fun_prop
  let v (x : Square) := F x + t x • (g x - F x)
  have cv : Continuous v := F.continuous.add (ct.smul (cg.sub F.continuous))
  have nz (x) : v x ≠ 0 := by
    by_cases h : ‖F x‖ ≤ 1/2
    · have ht : t x = 1 := min_eq_left (le_max_of_le_right (by linarith))
      simpa [v,ht] using (hg x).1
    intro he
    have he' := eq_neg_of_add_eq_zero_left he
    have l : 0 ≤ t x := le_min zero_le_one (le_max_left _ _)
    have hh := congrArg norm he'
    rw [norm_neg,norm_smul,Real.norm_of_nonneg l] at hh
    nlinarith [(hg x).2,show t x ≤ 1 from min_le_left _ _,norm_nonneg (g x - F x)]
  refine ⟨fun x => ⟨‖v x‖⁻¹ • v x, by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz x))]⟩,
    continuous_induced_rng.mpr ((cv.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x))).smul cv),?_⟩
  intro x
  have e : F x = (f x).val := DFunLike.congr_fun hF x
  apply Subtype.ext
  simp [v,t,e,(f x).property]

theorem extendWall {s : Set Square} (hs : IsClosed s) (hk : 3 ≤ k)
    (f : s → Wall k j) (hf : Continuous f) :
    ∃ g : Square → Wall k j, Continuous g ∧ ∀ x : s, g x = f x := by
  obtain ⟨g,cg,eg⟩ := extendSphere hs hk _ hf.fst
  let _ : TietzeExtension.{0,0} (V j) :=
    .of_homeo (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j => ℝ)).toHomeomorph
  obtain ⟨F,hF⟩ := ContinuousMap.exists_restrict_eq hs
    (⟨fun x => (f x).2.val, hf.snd.subtype_val⟩ : C(s,V j))
  have pos (x) : 0 < max 1 ‖F x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  let h (x : Square) : Disk j := ⟨(max 1 ‖F x‖)⁻¹ • F x, by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos x).le),inv_mul_le_iff₀ (pos x),mul_one]
    exact le_max_right _ _⟩
  have ch : Continuous h :=
    continuous_induced_rng.mpr (((continuous_const.max F.continuous.norm).inv₀ (fun x => (pos x).ne')).smul
      F.continuous)
  refine ⟨fun x => (g x,h x),cg.prodMk ch,fun x => Prod.ext (eg x) (Subtype.ext ?_)⟩
  have e : F x = (f x).2.val := DFunLike.congr_fun hF x
  simp [h,e,max_eq_left (f x).2.property]

/-- Replace a square by one in the smaller sublevel, pointwise fixed there. -/
def Push (H : Height C) (a b : ℝ) : Prop :=
  a ≤ b ∧ ∀ f : Square → C.W.X, Continuous f → (∀ x, H.h (f x) ≤ b) →
    ∃ g : Square → C.W.X, Continuous g ∧
      (∀ x, H.h (g x) = min a (H.h (f x))) ∧ ∀ x, H.h (f x) ≤ a → g x = f x

theorem Push.refl (H : Height C) (a : ℝ) : Push H a a :=
  ⟨le_rfl,fun f hf h => ⟨f,hf,fun x => (min_eq_right (h x)).symm,fun _ _ => rfl⟩⟩

theorem Push.trans (l : Push H a b) (r : Push H b c) : Push H a c := by
  refine ⟨l.1.trans r.1,fun f hf h => ?_⟩
  obtain ⟨g,cg,eg,fg⟩ := r.2 f hf h
  obtain ⟨z,cz,ez,fz⟩ := l.2 g cg (fun x => (eg x).trans_le (min_le_left _ _))
  refine ⟨z,cz,fun x => ?_,fun x hx => ?_⟩
  · rw [ez,eg,← min_assoc,min_eq_left l.1]
  have e := fg x (hx.trans l.1)
  exact (fz x (by rw [e]; exact hx)).trans e

def Replace (H : Height C) (a : ℝ) : Prop :=
  ∀ f : Square → C.W.X, Continuous f →
    ∃ g : Square → C.W.X, Continuous g ∧ (∀ x, H.h (g x) = a) ∧
      ∀ x, H.h (f x) = a → g x = f x

theorem inject (h : Replace H a) (x : level H.h a) :
    Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(level H.h a, C.W.X)) x) := by
  let i : C(level H.h a, C.W.X) := ⟨Subtype.val,continuous_subtype_val⟩
  suffices aux : ∀ p q : Path.Homotopic.Quotient x x,
      FundamentalGroup.map i x (FundamentalGroup.fromPath p) =
      FundamentalGroup.map i x (FundamentalGroup.fromPath q) → p = q from
    fun p q e => congrArg FundamentalGroup.fromPath (aux p.toPath q.toPath e)
  intro p q
  induction p,q using Path.Homotopic.Quotient.ind₂ with
  | mk p q =>
    intro e
    have he : (p.map i.continuous).Homotopic (q.map i.continuous) :=
      Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath e)
    obtain ⟨F⟩ := he
    obtain ⟨g,cg,eg,fg⟩ := h F F.continuous
    have fix (z : Square) (y : level H.h a) (hy : F z = y.val) : g z = y.val :=
      (fg z (hy.symm ▸ (show H.h y.val = a from y.property))).trans hy
    apply Path.Homotopic.Quotient.eq.mpr
    refine ⟨{ toFun := fun z => ⟨g z,eg z⟩
              continuous_toFun := continuous_induced_rng.mpr cg
              map_zero_left := fun t => Subtype.ext (fix _ (p t) (F.apply_zero t))
              map_one_left := fun t => Subtype.ext (fix _ (q t) (F.apply_one t))
              prop' := fun t y hy => Subtype.ext (fix _ (p y) (F.eq_fst t hy)) }⟩

-- Adapted from the parent draft. Closedness uses the marked side control.
open SideMorse.Exchange SideMorse.Simultaneous.Avoidance
open private IndexGeometry.TOP08.SideMorse.Piece.extendFree from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideMorse

theorem levelClosed (H : Height C) (a : ℝ) : IsClosed (level H.h a) :=
  isClosed_eq (heightContinuous H) continuous_const

theorem freeBaseClosed (P : Piece H a b k j) :
    IsClosed (level H.h b \ P.free '' {p | ‖p.2.val‖ < 1}) := by
  obtain ⟨D⟩ := P.extendFree
  let U : Set (Tube j k D.radius) := {p | ‖p.2.val‖ < 1}
  have op : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have o := D.product.1.isOpenMap _ op
  have e : level H.h b \ P.free '' {p | ‖p.2.val‖ < 1} =
      Subtype.val '' (D.chart '' U)ᶜ := by
    ext x
    constructor
    · rintro ⟨hx,hn⟩
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      rintro ⟨p,hp,ep⟩
      let w : Wall j k := (p.1,⟨p.2.val,le_of_lt hp⟩)
      exact hn ⟨w,hp,(D.onWall w).symm.trans (congrArg Subtype.val ep)⟩
    rintro ⟨x,hx,rfl⟩
    refine ⟨x.property,?_⟩
    rintro ⟨p,hp,ep⟩
    exact hx ⟨includeWall D.large p,hp,Subtype.ext ((D.onWall p).trans ep)⟩
  rw [e]
  exact (levelClosed H b).isClosedEmbedding_subtypeVal.isClosedMap _ o.isClosed_compl

theorem footBaseClosed (P : Piece H a b k j) :
    IsClosed (level H.h a \ P.foot '' {p | ‖p.2.val‖ < 1}) := by
  have e : level H.reverse.h (1-a) = level H.h a := by
    change level H.down (1-a) = _
    rw [H.downLevel,sub_sub_cancel]
  have h := freeBaseClosed P.reverse
  rw [e] at h
  exact h

/-- Away from a thin side collar the outer cylinder has compact base.
A point escaping down that collar stays there under all cylinder times. -/
theorem outerClosed (P : Piece H a b k j) : IsClosed (range P.outer) := by
  let := C.W.smooth.topologicalManifold.hausdorff
  let := SmoothManifolds.TopologicalManifold.locallyCompactSpace C.W.smooth.topologicalManifold
  obtain ⟨r,fixed⟩ := P.fixed
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨K,comp,hK⟩ := exists_compact_mem_nhds x
  obtain ⟨s,esc⟩ := C.escape K comp
  let δ : Radius := min (min r s) H.width
  let U := C.side '' {p | p.1.2.val < δ.val}
  let T : Set (Base P) := Subtype.val ⁻¹' Uᶜ
  have ct : IsCompact T :=
    (footBaseClosed P).isClosedEmbedding_subtypeVal.isCompact_preimage (C.compact δ)
  have closed := ((ct.prod (isCompact_univ (X := Icc a b))).image P.exterior.1.continuous).isClosed
  have miss : x ∉ P.outer '' (T ×ˢ univ) := fun h => hx (image_subset_range _ _ h)
  filter_upwards [hK,closed.isOpen_compl.mem_nhds miss] with y hy hout
  rintro ⟨z,rfl⟩
  have inside : z.1.val ∈ U := by
    by_contra h
    exact hout ⟨z,⟨h,mem_univ _⟩,rfl⟩
  obtain ⟨⟨p,t⟩,hp,he⟩ := inside
  change p.2.val < min (min r.val s.val) H.width.val at hp
  obtain ⟨rs,w⟩ := lt_min_iff.mp hp
  obtain ⟨hr,hs⟩ := lt_min_iff.mp rs
  have ta : t.val = a := (H.side p w t).1.symm.trans
    ((congrArg H.h he).trans z.1.property.1)
  let v : unitInterval := ⟨z.2.val,P.interval.1.trans z.2.property.1,
    z.2.property.2.trans P.interval.2.2⟩
  obtain ⟨l,el,base⟩ := (fixed p hr v z.2.property).2
  have eq : l = z := Prod.ext (Subtype.ext ((base t ta).trans he))
    (Subtype.ext ((P.height l).symm.trans ((congrArg H.h el).trans (H.side p w v).1)))
  exact esc (p,v) hs (el ▸ eq.symm ▸ hy)

/-- Collapse the exterior cylinder vertically. Its common part with the
quadratic block goes to the attaching wall, also at the bottom corners. -/
theorem exteriorProjection (P : Piece H a b k j) :
    ∃ z : C.W.X → C.W.X, ContinuousOn z (sublevel H.h a ∪ range P.outer) ∧
      (∀ x, H.h x ≤ a → z x = x) ∧
      (∀ x ∈ sublevel H.h a ∪ range P.outer, H.h (z x) = min a (H.h x)) ∧
      ∀ x ∈ (sublevel H.h a ∪ range P.outer) ∩ range P.inner, z x ∈ range P.foot := by
  classical
  let z (x : C.W.X) := if h : x ∈ range P.outer then h.choose.1.val else x
  have out (p) : z (P.outer p) = p.1.val := by
    have h : P.outer p ∈ range P.outer := mem_range_self p
    unfold z
    rw [dite_eq_left h,P.exterior.1.injective h.choose_spec]
  have low (x) (hx : H.h x ≤ a) : z x = x := by
    by_cases h : x ∈ range P.outer
    · obtain ⟨p,rfl⟩ := h
      rw [out]
      exact (P.start p (le_antisymm ((P.height p).symm.trans_le hx) p.2.property.1)).symm
    exact dite_eq_right h
  have co : ContinuousOn z (range P.outer) := by
    rw [← image_univ,P.exterior.1.isInducing.continuousOn_image_iff,continuousOn_univ]
    rw [show z ∘ P.outer = fun p => p.1.val from funext out]
    exact continuous_subtype_val.comp continuous_fst
  have cl : ContinuousOn z (sublevel H.h a) :=
    continuousOn_id.congr (fun x hx => low x hx)
  refine ⟨z,cl.union_of_isClosed co (isClosed_le (heightContinuous H) continuous_const)
    (outerClosed P),low,?_,?_⟩
  · rintro x (hx|⟨p,rfl⟩)
    · rw [low x hx,min_eq_right (show H.h x ≤ a from hx)]
    rw [out,P.height,min_eq_left p.2.property.1]
    exact p.1.property.1
  rintro x ⟨hx,hi⟩
  rcases hx with hx|⟨p,rfl⟩
  · rw [low x hx]
    exact bottomFace P (le_antisymm hx (innerSlab P hi).1) hi
  obtain ⟨w,hw⟩ := hi
  obtain ⟨u,_,hu⟩ := (P.meet w p).mp hw
  exact ⟨_,hu.symm.trans (out p).symm⟩

/-- On the closed overlap pull the exterior projection back by the footprint
 embedding. Extend those wall coordinates across the square and use them on
 the inverse image of the entire inner block. -/
theorem piecePush (P : Piece H a b k j) (hk : 3 ≤ k) : Push H a b := by
  classical
  let := C.W.smooth.topologicalManifold.hausdorff
  refine ⟨P.interval.2.1.le,fun f hf bound => ?_⟩
  obtain ⟨z,cz,low,time,wall⟩ := exteriorProjection P
  let A := f ⁻¹' (sublevel H.h a ∪ range P.outer)
  let B := f ⁻¹' range P.inner
  have ca : IsClosed A :=
    ((isClosed_le (heightContinuous H) (continuous_const (y := a))).union (outerClosed P)).preimage hf
  have cb : IsClosed B := (innerCompact P).isClosed.preimage hf
  have cover (x) : x ∈ A ∪ B := by
    rcases le_total (H.h (f x)) a with h|h
    · exact Or.inl (Or.inl h)
    have m : f x ∈ range P.inner ∪ range P.outer := by
      rw [P.cover]
      exact ⟨h,bound x⟩
    exact m.elim Or.inr (fun e => Or.inl (Or.inr e))
  have czf : ContinuousOn (z ∘ f) A := cz.comp hf.continuousOn (fun _ h => h)
  have exist (x : ↥(A ∩ B)) : ∃ w, P.foot w = z (f x) :=
    wall _ ⟨x.property.1,x.property.2⟩
  choose w ew using exist
  have cw : Continuous w := by
    rw [P.left.1.continuous_iff]
    rw [show P.foot ∘ w = fun x : ↥(A ∩ B) => z (f x.val) from funext ew]
    exact czf.comp_continuous continuous_subtype_val (fun x => x.property.1)
  obtain ⟨u,cu,eu⟩ := extendWall (ca.inter cb) hk w cw
  let g (x : Square) := if x ∈ A then z (f x) else P.foot (u x)
  have ga (x) (h : x ∈ A) : g x = z (f x) := ite_eq_left h
  have gb (x) (h : x ∈ B) : g x = P.foot (u x) := by
    by_cases ha : x ∈ A
    · let y : ↥(A ∩ B) := ⟨x,ha,h⟩
      exact (ga x ha).trans ((ew y).symm.trans (congrArg P.foot (eu y).symm))
    exact ite_eq_right ha
  refine ⟨g,?_,fun x => ?_,fun x hx => (ga x (Or.inl hx)).trans (low _ hx)⟩
  · apply continuousOn_univ.mp
    exact ((czf.congr ga).union_of_isClosed
      ((P.left.1.continuous.comp cu).continuousOn.congr gb) ca cb).mono (fun x _ => cover x)
  rcases cover x with hx|hx
  · rw [ga x hx]
    exact time _ hx
  rw [gb x hx,min_eq_left (innerSlab P hx).1]
  exact P.left.2.1 (mem_range_self _)

theorem batchPush {g} (L : Batch H k a b n g) (hk : 3 ≤ k) : Push H a b := by
  induction L with
  | single P => exact piecePush P hk
  | join _ _ _ l r => exact l.trans r

theorem laterPush {xs} (R : Runs H a b xs) (large : ∀ i ∈ xs, 2 < i.1) : Push H a b := by
  induction R with
  | nil => exact Push.refl _ _
  | cons L _ ih =>
    exact (batchPush L (large _ List.mem_cons_self)).trans
      (ih fun i hi => large i (List.mem_cons_of_mem _ hi))

theorem reversePush {g A B} (L : Layer H k j a b n g A B) (hk : k + 3 ≤ d+1) :
    Push H.reverse (1-b) (1-a) := by
  induction L with
  | empty => exact Push.refl _ _
  | one P =>
    have := P.dim
    exact piecePush P.reverse (by omega)
  | join _ _ _ l r => exact r.trans l

theorem replaceOfPush (up : Push H c 1) (down : Push H.reverse (1-c) (1-0)) :
    Replace H c := by
  intro f hf
  obtain ⟨g,cg,eg,fg⟩ := up.2 f hf (fun x => (H.bounds _).2)
  have bound (x) : H.reverse.h (g x) ≤ 1-0 := sub_le_sub_left (H.bounds _).1 _
  obtain ⟨z,cz,ez,fz⟩ := down.2 g cg bound
  refine ⟨z,cz,fun x => ?_,fun x hx => ?_⟩
  · have h : H.h (g x) ≤ c := (eg x).trans_le (min_le_left _ _)
    have e : 1 - H.h (z x) = min (1-c) (1-H.h (g x)) := ez x
    rw [min_eq_left (sub_le_sub_left h 1)] at e
    exact sub_right_inj.mp e
  have e := fg x hx.le
  exact (fz x (show 1 - H.h (g x) ≤ 1 - c by rw [e,hx])).trans e

end IndexGeometry.TOP08.TestSphere.Upper

namespace IndexGeometry.TOP08.TestSphere
open Upper
universe u

theorem upperInjection : upperInjectionType.{u} := by
  intro d r C H W hd _ _ _ _ x
  have up := laterPush W.later W.large
  have down := (reversePush W.high (by omega)).trans (reversePush W.low (by omega))
  exact inject (replaceOfPush up down) x

end IndexGeometry.TOP08.TestSphere
