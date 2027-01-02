import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Rounding
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.SmoothApprox
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Isotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open scoped Manifold ContDiff Topology
open JointTopology.HandleData Set
namespace IndexGeometry.TOP08.Surgery.Framed
open Geometry
variable {M : Space} {p q : ℕ} {A B : Datum M p q}

def clock (t : unitInterval) : unitInterval :=
  ⟨Real.smoothTransition (3*t.val-1), Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩

@[simp] lemma clock_zero : clock 0 = 0 := by
  apply Subtype.ext
  exact Real.smoothTransition.zero_of_nonpos (by norm_num)

@[simp] lemma clock_one : clock 1 = 1 := by
  apply Subtype.ext
  exact Real.smoothTransition.one_of_one_le (by norm_num)

structure Motion (A B : Datum M p q) where
  e : unitInterval → M ≃ₜ M
  start : ∀ x, e 0 x = x
  finish : ∀ z, e 1 (A.a z) = B.a z
  smooth : JointTopology.IsSmoothPathFamily M.presentation M.presentation
    (fun z => e z.1 z.2)
  inverse : JointTopology.IsSmoothPathFamily M.presentation M.presentation
    (fun z => (e z.1).symm z.2)
  support : ∃ K : Set M, IsCompact K ∧ K ⊆ M.model.interior M ∧
    ∀ t x, x ∉ K → e t x = x

lemma motion_of_track {H : unitInterval × Foot p q → M} (h : Track A B H) :
    Nonempty (Motion A B) := by
  obtain ⟨h₀,h₁,hi,L,_,hL⟩ := h
  have : CompactSpace (D q) := by
    apply isCompact_iff_compactSpace.mp
    simpa only [Metric.closedBall,dist_zero_right] using!
      isCompact_closedBall (0 : V (q+1)) 1
  obtain ⟨f,g,hf,hg,inv,act,supp⟩ := Isotopy.extension L M.presentation H
    inferInstance hL (M.model.interior M) (M.model.isOpen_interior (n := ∞) (by simp)) hi (by
      rw [← Atlas.boundary]
      exact fun x hx => (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mp hx)
  let e : unitInterval → M ≃ₜ M := fun t =>
    { toFun := fun x => f (t,x)
      invFun := fun x => g (t,x)
      left_inv := (inv t).1
      right_inv := (inv t).2
      continuous_toFun := hf.1.1.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hg.1.comp (continuous_const.prodMk continuous_id) }
  refine ⟨⟨e,hf.2.2,?_,hf.1,hg,supp⟩⟩
  intro z
  rw [← h₀, ← h₁]
  exact act 1 z

namespace Motion
variable (u : Motion A B)

def reverse : Motion B A where
  e t := (u.e t).symm
  start x := (u.e 0).symm_apply_eq.mpr (u.start x).symm
  finish z := (u.e 1).symm_apply_eq.mpr (u.finish z).symm
  smooth := u.inverse
  inverse := u.smooth
  support := by
    obtain ⟨K,hK,hi,he⟩ := u.support
    exact ⟨K,hK,hi,fun t x h => (u.e t).symm_apply_eq.mpr (he t x h).symm⟩

def onBody : Trace A → Trace B :=
  Quot.lift (Sum.elim (fun z => cylinder B (u.e (clock z.2) z.1,z.2)) (block B)) (by
    rintro _ _ ⟨z,rfl,rfl⟩
    change cylinder B (u.e (clock 1) (A.a z),1) = block B (edge z.1,z.2)
    rw [clock_one,u.finish]
    exact Quot.sound ⟨z,rfl,rfl⟩)

def outside (x : ↥(exterior A)) : ↥(exterior B) :=
  ⟨u.e 1 x.val, by
    rintro ⟨z,hz,he⟩
    exact x.property ⟨z,hz,(u.e 1).injective ((u.finish z).trans he)⟩⟩

def onLevel : Outgoing A → Outgoing B :=
  Quot.lift (Sum.elim (keep B ∘ u.outside) (insertFace B)) (by
    rintro _ _ ⟨z,rfl,rfl⟩
    change keep B (u.outside (lip A z)) = insertFace B (edge z.1,z.2)
    rw [show u.outside (lip A z) = lip B z from Subtype.ext (u.finish _)]
    exact Quot.sound ⟨z,rfl,rfl⟩)

lemma incoming_eq (x : M) : u.onBody (incoming A x) = incoming B x := by
  change cylinder B (u.e (clock 0) x,0) = cylinder B (x,0)
  rw [clock_zero,u.start]

lemma outgoing_eq (x : Outgoing A) :
    u.onBody (outgoingMap A x) = outgoingMap B (u.onLevel x) := by
  refine Quot.inductionOn x ?_
  rintro (y|y)
  · change cylinder B (u.e (clock 1) y.val,1) = cylinder B (u.e 1 y.val,1)
    rw [clock_one]
  · rfl

lemma body_left : Function.LeftInverse u.reverse.onBody u.onBody := by
  intro x
  refine Quot.inductionOn x ?_
  rintro (⟨y,t⟩|y)
  · exact congrArg (fun z => cylinder A (z,t)) ((u.e (clock t)).symm_apply_apply y)
  · rfl

lemma level_left : Function.LeftInverse u.reverse.onLevel u.onLevel := by
  intro x
  refine Quot.inductionOn x ?_
  rintro (y|y)
  · exact congrArg (keep A) (show u.reverse.outside (u.outside y) = y from
      Subtype.ext ((u.e 1).symm_apply_apply y.val))
  · rfl

lemma clock_continuous : Continuous clock :=
  (Real.smoothTransition.continuous.comp (by fun_prop :
    Continuous (fun t : unitInterval => 3*t.val-1))).subtype_mk _

lemma body_continuous : Continuous u.onBody := by
  apply continuous_quot_lift
  apply Continuous.sumElim
  · have hc : Continuous (fun z : M × unitInterval => u.e (clock z.2) z.1) :=
      u.smooth.1.comp ((clock_continuous.comp continuous_snd).prodMk continuous_fst)
    exact continuous_quot_mk.comp (continuous_inl.comp (hc.prodMk continuous_snd))
  · exact continuous_quot_mk.comp continuous_inr

lemma level_continuous : Continuous u.onLevel := by
  have hc : Continuous u.outside :=
    ((u.e 1).continuous.comp continuous_subtype_val).subtype_mk _
  apply continuous_quot_lift
  exact (continuous_quot_mk.comp (continuous_inl.comp hc)).sumElim
    (continuous_quot_mk.comp continuous_inr)

def body : Trace A ≃ₜ Trace B where
  toFun := u.onBody
  invFun := u.reverse.onBody
  left_inv := u.body_left
  right_inv := u.reverse.body_left
  continuous_toFun := u.body_continuous
  continuous_invFun := u.reverse.body_continuous

def level : Outgoing A ≃ₜ Outgoing B where
  toFun := u.onLevel
  invFun := u.reverse.onLevel
  left_inv := u.level_left
  right_inv := u.reverse.level_left
  continuous_toFun := u.level_continuous
  continuous_invFun := u.reverse.level_continuous

open Atlas Filter SmoothManifolds.ModelData
variable {d : ℕ} {s : Set (Euclidean d)} {x : s}

lemma act_plot {t : s → unitInterval} {g : s → M}
    (ht : Plot (fun y => (t y).val) x) (hg : charts M.presentation s g x) :
    charts M.presentation s (fun y => u.e (t y) (g y)) x := by
  have ct : ContinuousAt t x := ht.cont.codRestrict (fun y => (t y).property)
  have cp := ct.prodMk_nhds hg.1
  refine ⟨u.smooth.1.continuousAt.comp cp,?_⟩
  intro c hc hy
  obtain ⟨a,ha,hx⟩ := M.presentation.smoothStructure.property.1.1 (g x)
  obtain ⟨U,ho,hu,F,hd,he⟩ := u.smooth.2 (t x,g x) a ha c hc hx hy
  have hp : Plot (fun y => (a (g y)).val) x := hg.2 a ha hx
  exact (ht.pair hp).comp ho hu hd (he.comp_tendsto cp)

lemma final_plot {g : s → M} (hg : charts M.presentation s g x) :
    charts M.presentation s (u.e 1 ∘ g) x :=
  u.act_plot (t := fun _ => 1) ⟨univ,isOpen_univ,mem_univ _,fun _ => 1,
    contDiffOn_const,EventuallyEq.rfl⟩ hg

def carry (G : Germs A) : Germs B where
  width := G.width
  small := G.small
  radial := u.e 1 ∘ G.radial
  patch := by
    refine ⟨(u.e 1).isOpenEmbedding.comp G.patch.1,?_⟩
    intro z d s f x hx
    rw [G.patch.2 z d s f x hx]
    refine ⟨fun h => u.final_plot h, fun h => ?_⟩
    have a := u.reverse.final_plot h
    simpa only [reverse, Function.comp_def,Homeomorph.symm_apply_apply] using a
  agrees z y h := by
    simp only [Function.comp_apply,G.agrees z y h,u.finish]
  B := G.B
  side := G.side
  full := G.full
  product := G.product

lemma old_plot {f : s → Trace A} (h : oldSmooth A s f x) :
    oldSmooth B s (u.onBody ∘ f) x := by
  obtain ⟨g,hg,hb,⟨ha,ht⟩,he⟩ := h
  have pt : Plot (fun y => (g y).2.val) x := ht
  have pc : Plot (fun y => (clock (g y).2).val) x :=
    pt.comp isOpen_univ (mem_univ _)
      (H := fun r => Real.smoothTransition (3*r-1))
      (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffOn EventuallyEq.rfl
  refine ⟨fun y => (u.e (clock (g y).2) (g y).1,(g y).2),?_,?_,
    ⟨u.act_plot pc ha,ht⟩,he.fun_comp u.onBody⟩
  · intro h1
    change u.e (clock (g x).2) (g x).1 ∉ range B.a
    rw [show (g x).2 = 1 from h1, clock_one]
    rintro ⟨z,hz⟩
    exact hg h1 ⟨z,(u.e 1).injective ((u.finish z).trans hz)⟩
  · intro h1
    obtain ⟨K,_,hi,hK⟩ := u.reverse.support
    have eq := hK (clock (g x).2) _ (fun h => (M.model.isInteriorPoint_iff_not_isBoundaryPoint
      _).mp (hi h) h1)
    change (u.e _).symm (u.e _ _) = _ at eq
    rw [Homeomorph.symm_apply_apply] at eq
    exact hb (eq.symm ▸ h1)

lemma clock_top {t : unitInterval} (h : 2/3 ≤ t.val) : clock t = 1 :=
  Subtype.ext (Real.smoothTransition.one_of_one_le (by linarith))

lemma ray_limit {r t : s → ℝ} (h : Plot (fun y => ray (r y) (t y)) x)
    (h0 : r x = 0) (a : s → ℝ) :
    Tendsto (fun y => (ray (r y) (a y)).1) (𝓝 x) (𝓝 0) ∧
    Tendsto (fun y => (ray (r y) (a y)).2) (𝓝 x) (𝓝 0) := by
  have hr : Tendsto (fun y => |r y|) (𝓝 x) (𝓝 0) := by
    have hsq := ((h.cont.fst.pow 2).add (h.cont.snd.pow 2)).sqrt.tendsto
    simpa only [Pi.add_apply,Pi.pow_apply,ray,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,
      Real.sqrt_sq_eq_abs,h0,abs_zero] using hsq
  constructor
  · refine squeeze_zero_norm (fun y => ?_) hr
    rw [Real.norm_eq_abs,ray,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · refine squeeze_zero_norm (fun y => ?_) hr
    rw [Real.norm_eq_abs,ray,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

lemma fixed {z : M} (hz : z ∈ M.model.boundary M) :
    ∀ᶠ w in 𝓝 z, ∀ t, u.e t w = w := by
  obtain ⟨K,hK,hi,h⟩ := u.support
  have hn : z ∈ Kᶜ := fun a => (M.model.isInteriorPoint_iff_not_isBoundaryPoint z).mp (hi a) hz
  exact (hK.isClosed.isOpen_compl.eventually_mem hn).mono fun w hw t => h t w hw

set_option maxHeartbeats 1200000 in
lemma plots (G : Germs A) {f : s → Trace A} (h : tracePlots A G s f x) :
    tracePlots B (u.carry G) s (u.onBody ∘ f) x := by
  rcases h with old | ⟨g,hg,hp,he⟩ | ⟨z,v,hz,hv,hp,he⟩ |
    ⟨g,r,t,hg,h0,hp,he⟩ | ⟨top,g,r,t,hg,h0,hp,he⟩
  · exact .inl (u.old_plot old)
  · exact .inr (.inl ⟨g,hg,hp,he.fun_comp u.onBody⟩)
  · refine .inr (.inr (.inl ⟨z,v,hz,hv,hp,?_⟩))
    have hp' : Plot (fun y => ((z y).1.val,(z y).2.val,v y)) x := hp
    have hv' : ∀ᶠ y in 𝓝 x, -(1/3) < v y :=
      hp'.cont.snd.snd.eventually (lt_mem_nhds (by change -(1/3) < v x; rw [hv]; norm_num))
    filter_upwards [he,hv'] with y hy hsmall
    rw [Function.comp_apply]
    rcases hy with ⟨b,hb,eq⟩ | ⟨a,ha,eq⟩
    · refine .inl ⟨b,hb,?_⟩
      rw [eq]
      change cylinder B (u.e (clock b) (A.a (z y)),b) = _
      rw [clock_top (by linarith : 2/3 ≤ b.val),u.finish]
    · exact .inr ⟨a,ha,congrArg u.onBody eq⟩
  · refine .inr (.inr (.inr (.inl ⟨g,r,t,hg,h0,hp,?_⟩)))
    have lim := (ray_limit hp h0 (fun y => 3/2*t y)).2
    filter_upwards [he,lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))]
      with y hy hsmall
    refine ⟨hy.1,hy.2.1,?_⟩
    rw [Function.comp_apply]
    rcases hy.2.2 with ⟨v,b,hv,hb,eq⟩ | ⟨a,ha,ha',eq⟩
    · refine .inl ⟨v,b,hv,hb,?_⟩
      rw [eq]
      change cylinder B (u.e (clock b) (G.radial (g y,v)),b) = _
      change (ray (r y) (3/2*t y)).2 < 1/3 at hsmall
      rw [clock_top (by linarith : 2/3 ≤ b.val)]
      rfl
    · exact .inr ⟨a,ha,ha',congrArg u.onBody eq⟩
  · refine .inr (.inr (.inr (.inr ⟨top,g,r,t,hg,h0,hp,?_⟩)))
    let v := fun y => (ray (r y) (1/2*t y)).1
    have lim : Tendsto v (𝓝 x) (𝓝 0) := (ray_limit hp h0 _).1
    have ci := G.product.smooth.continuousOn (x := (g x,0))
      (show (0:ℝ) ∈ Ico 0 G.product.width from ⟨le_rfl,G.product.positive⟩)
    have ct : Tendsto (fun y => (g y,v y)) (𝓝 x)
        (𝓝[{w : G.B × ℝ | w.2 ∈ Ico 0 G.product.width}] (g x,0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hg.1.tendsto.prodMk_nhds lim,?_⟩
      filter_upwards [he,lim.eventually (gt_mem_nhds G.product.positive)] with y hy hsmall
      refine ⟨mul_nonneg hy.1.1 (Real.cos_nonneg_of_mem_Icc ?_),hsmall⟩
      obtain ⟨ht,ht'⟩ := hy.2.1
      constructor <;> linarith [Real.pi_pos]
    have hz : G.product.enter (g x,0) ∈ M.model.boundary M := by
      rw [G.product.zero,← G.full]
      exact mem_range_self _
    filter_upwards [he,(ci.tendsto.comp ct).eventually (u.fixed hz)] with y hy fix
    obtain ⟨b,hb,eq⟩ := hy.2.2
    refine ⟨hy.1,hy.2.1,b,hb,?_⟩
    rw [Function.comp_apply,eq]
    exact congrArg (fun w => cylinder B (w,b)) (fix (clock b))

lemma carry_cancel (G : Germs A) : u.reverse.carry (u.carry G) = G := by
  cases G
  simp only [carry,reverse,Function.comp_def,Homeomorph.symm_apply_apply]

lemma plots_iff (G : Germs A) (f : s → Trace B) :
    tracePlots B (u.carry G) s f x ↔ tracePlots A G s (u.reverse.onBody ∘ f) x := by
  constructor
  · intro h
    have a := u.reverse.plots _ h
    rwa [u.carry_cancel] at a
  · intro h
    have a := u.plots _ h
    rwa [show u.onBody ∘ u.reverse.onBody ∘ f = f from funext (fun y =>
      u.reverse.body_left (f y))] at a

variable (G : Germs A) (P : Presentation A G)

def presentation : Presentation B (u.carry G) where
  N := P.N
  W := P.W
  levelDim := P.levelDim
  traceDim := P.traceDim
  level := u.level.symm.trans P.level
  body := u.body.symm.trans P.body
  traceAtlas := by
    intro z d s f x hx
    exact (u.plots_iff G f).trans (P.traceAtlas _ d s _ x rfl)
  levelAtlas := by
    intro z d s f x hx
    dsimp only [outgoingPlots]
    rw [u.plots_iff,show u.reverse.onBody ∘ outgoingMap B ∘ f =
      outgoingMap A ∘ u.reverse.onLevel ∘ f from funext (fun y => u.reverse.outgoing_eq (f y))]
    exact P.levelAtlas _ d s (u.reverse.onLevel ∘ f) x rfl
  boundary := by
    let D := u.body.symm.trans P.body
    have hi : D ∘ incoming B = P.body ∘ incoming A :=
      funext fun y => congrArg P.body (u.reverse.incoming_eq y)
    have ho : D ∘ outgoingMap B = (P.body ∘ outgoingMap A) ∘ u.level.symm :=
      funext fun y => congrArg P.body (u.reverse.outgoing_eq y)
    have hs : EqOn (D ∘ cylinder B) (P.body ∘ cylinder A)
        {z | z.1 ∈ M.model.boundary M} := by
      intro z hz
      exact congrArg (fun w => P.body (cylinder A (w,z.2)))
        ((u.reverse.fixed hz).self_of_nhds (clock z.2))
    rw [P.boundary,hi,ho,u.level.symm.surjective.range_comp,hs.image_eq]
  face := P.face
  marking := P.marking
  covers := P.covers
  collar := P.collar

end Motion

theorem transport : transportType := by
  intro M p q A B H h G P
  obtain ⟨u⟩ := motion_of_track h
  refine ⟨u.carry G,u.presentation G P,Diffeomorph.refl P.W.model P.W ∞,Diffeomorph.refl P.N.model P.N ∞,?_,?_,?_⟩
  · intro x
    exact congrArg P.body (u.reverse.incoming_eq x).symm
  · intro y
    exact congrArg P.body ((congrArg (outgoingMap A) (u.level_left (P.level.symm y))).symm.trans
      (u.reverse.outgoing_eq (u.onLevel (P.level.symm y))).symm)
  · intro z
    rfl

abbrev EndSpace (q : ℕ) := E q →L[ℝ] E q
def matrix (U : Orth q) : EndSpace q := U.toLinearIsometry.toContinuousLinearMap

def assemble (q : ℕ) : (Fin (q+1) → E q) ≃L[ℝ] EndSpace q :=
  (((EuclideanSpace.basisFun (Fin (q+1)) ℝ).toBasis.constr ℝ).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

lemma assemble_matrix (U : Orth q) :
    assemble q (fun j => U (EuclideanSpace.basisFun (Fin (q+1)) ℝ j)) = matrix U := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin (q+1)) ℝ).toBasis.ext
  intro i
  exact Module.Basis.constr_basis _ ℝ _ _

def time (t : ℝ) : unitInterval :=
  ⟨Real.smoothTransition (3*t-1), Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩

abbrev pathModel (p : ℕ) := (𝓘(ℝ,ℝ)).prod 𝓘(ℝ,V p)

set_option maxHeartbeats 1600000 in
lemma smooth_matrices (R : S p → Orth q)
    (hR : ∀ v, ContMDiff 𝓘(ℝ,V p) 𝓘(ℝ,E q) ∞ (fun x => R x v))
    (U : unitInterval × S p → Orth q) (hU : ∀ v, Continuous (fun z => U z v))
    (h0 : ∀ x v, U (0,x) v = v) (h1 : ∀ x, U (1,x) = R x) :
    ∃ L : ℝ × S p → EndSpace q, ContMDiff (pathModel p) 𝓘(ℝ,EndSpace q) ∞ L ∧
      (∀ x v, L (0,x) v = v) ∧ (∀ x v, L (1,x) v = R x v) ∧
      ∀ z v, ‖v‖ ≤ 2 * ‖L z v‖ ∧ ‖L z v‖ ≤ 2 * ‖v‖ := by
  let F := fun z : ℝ × S p => matrix (U (time z.1,z.2))
  have ct : Continuous time := (Real.smoothTransition.continuous.comp
    (by fun_prop : Continuous (fun t : ℝ => 3*t-1))).subtype_mk _
  have cf : Continuous F := by
    simp_rw [F,← assemble_matrix]
    exact (assemble q).continuous.comp (continuous_pi fun j =>
      (hU _).comp ((ct.comp continuous_fst).prodMk continuous_snd))
  have sr : ContMDiff 𝓘(ℝ,V p) 𝓘(ℝ,EndSpace q) ∞ (fun x => matrix (R x)) := by
    simp_rw [← assemble_matrix]
    exact (assemble q).contDiff.contMDiff.comp (contMDiff_pi_module_iff.mpr fun i => hR _)
  have left (z : ℝ × S p) (hz : z.1 < 1/3) : F z = ContinuousLinearMap.id ℝ (E q) := by
    have ht : time z.1 = 0 := Subtype.ext (Real.smoothTransition.zero_of_nonpos (by linarith))
    unfold F
    rw [ht]
    exact ContinuousLinearMap.ext (h0 z.2)
  have right (z : ℝ × S p) (hz : 2/3 < z.1) : F z = matrix (R z.2) := by
    have ht : time z.1 = 1 := Subtype.ext (Real.smoothTransition.one_of_one_le (by linarith))
    unfold F
    rw [ht,h1]
  let K := {z : ℝ × S p | z.1 ≤ 0} ∪ {z | 1 ≤ z.1}
  let W := {z : ℝ × S p | z.1 < 1/3} ∪ {z | 2/3 < z.1}
  have hk : IsClosed K := (isClosed_le continuous_fst continuous_const).union
    (isClosed_le continuous_const continuous_fst)
  have hw : W ∈ 𝓝ˢ K := ((isOpen_lt continuous_fst continuous_const).union
    (isOpen_lt continuous_const continuous_fst)).mem_nhdsSet.mpr (by
      rintro z (hz|hz)
      · exact Or.inl (lt_of_le_of_lt hz (by norm_num : (0:ℝ) < 1/3))
      · exact Or.inr (lt_of_lt_of_le (by norm_num : (2:ℝ)/3 < 1) hz))
  have sf : ContMDiffOn (pathModel p) 𝓘(ℝ,EndSpace q) ∞ F W := by
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    rcases hz with hz|hz
    · exact contMDiffAt_const.congr_of_eventuallyEq
        ((continuous_fst.continuousAt.eventually (gt_mem_nhds hz)).mono left)
    · exact (sr.comp (contMDiff_snd (I := 𝓘(ℝ,ℝ)))).contMDiffAt.congr_of_eventuallyEq
        ((continuous_fst.continuousAt.eventually (lt_mem_nhds hz)).mono right)
  obtain ⟨L,hl,he,_⟩ := cf.exists_contMDiff_approx_and_eqOn (pathModel p) (⊤ : ℕ∞)
    (continuous_const (y := (1/2:ℝ))) (fun _ => by norm_num) hk hw sf
  refine ⟨L,L.contMDiff,?_,?_,?_⟩
  · intro x v
    rw [he (show ((0:ℝ),x) ∈ K from Or.inl (show (0:ℝ) ≤ 0 from le_rfl)),left _ (by norm_num)]
    rfl
  · intro x v
    rw [he (show ((1:ℝ),x) ∈ K from Or.inr (show (1:ℝ) ≤ 1 from le_rfl)),right _ (by norm_num)]
    rfl
  · intro z v
    have h := hl z
    rw [dist_eq_norm] at h
    have hb := ((L z - F z).le_opNorm v).trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg v))
    rw [sub_apply] at hb
    have hn : ‖F z v‖ = ‖v‖ := LinearIsometryEquiv.norm_map _ _
    have hn' := abs_le.mp ((abs_norm_sub_norm_le (L z v) (F z v)).trans hb)
    constructor <;> linarith [norm_nonneg v]

/-- Intermediate matrices can be general linear. Their uniform bound
lets us work in a tube of twice the requested radius. -/
structure MatrixPath (R : S p → Orth q) where
  L : ℝ × S p → EndSpace q
  smooth : ContMDiff (pathModel p) 𝓘(ℝ,EndSpace q) ∞ L
  start : ∀ x v, L (0,x) v = v
  finish : ∀ x v, L (1,x) v = R x v
  bounds : ∀ z v, ‖v‖ ≤ 2 * ‖L z v‖ ∧ ‖L z v‖ ≤ 2 * ‖v‖

namespace MatrixPath
variable {R : S p → Orth q} (P : MatrixPath R)

lemma invertible (z : ℝ × S p) : (P.L z).IsInvertible := by
  have hi : Function.Injective (P.L z).toLinearMap := by
    intro v w h
    change P.L z v = P.L z w at h
    have b := (P.bounds z (v-w)).1
    rw [map_sub,h,sub_self,norm_zero,mul_zero] at b
    exact sub_eq_zero.mp (norm_le_zero_iff.mp b)
  exact ⟨(LinearEquiv.ofBijective (P.L z).toLinearMap
    ⟨hi,(LinearMap.injective_iff_surjective.mp hi)⟩).toContinuousLinearEquiv,rfl⟩

lemma inverse_smooth :
    ContMDiff (pathModel p) 𝓘(ℝ,EndSpace q) ∞ (fun z => (P.L z).inverse) :=
  fun z => ((P.invertible z).contDiffAt_map_inverse.contMDiffAt).comp z (P.smooth z)

def push (t r : ℝ) (z : S p × E q) := (z.1,r • P.L (t,z.1) z.2)

lemma push_smooth (r : ℝ) :
    ContMDiff ((𝓘(ℝ,ℝ)).prod (model p q)) (model p q) ∞
      (fun z : ℝ × S p × E q => P.push z.1 r z.2) :=
  (contMDiff_fst.comp contMDiff_snd).prodMk ((contMDiff_const (I' := 𝓘(ℝ,ℝ)) (c := r)).smul
    ((P.smooth.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).clm_apply
      (contMDiff_snd.comp contMDiff_snd)))

def changeFiber (t r : ℝ) (hr : 0 < r) :
    Diffeomorph (model p q) (model p q) (S p × E q) (S p × E q) ∞ where
  toFun := P.push t r
  invFun z := (z.1,(P.L (t,z.1)).inverse (r⁻¹ • z.2))
  left_inv := by
    rintro ⟨x,v⟩
    exact Prod.ext rfl ((P.invertible (t,x)).inverse_apply_eq.mpr
      (inv_smul_smul₀ hr.ne' (P.L (t,x) v)))
  right_inv := by
    rintro ⟨x,v⟩
    have h := (P.invertible (t,x)).inverse_apply_eq.mp
      (rfl : (P.L (t,x)).inverse (r⁻¹ • v) = _)
    exact Prod.ext rfl ((congrArg (fun y => r • y) h.symm).trans (smul_inv_smul₀ hr.ne' v))
  contMDiff_toFun := (P.push_smooth r).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := contMDiff_fst.prodMk
    ((P.inverse_smooth.comp (contMDiff_const.prodMk contMDiff_fst)).clm_apply
      ((contMDiff_const (I' := 𝓘(ℝ,ℝ)) (c := r⁻¹)).smul contMDiff_snd))

lemma small {r b : ℝ} (hr : 0 < r) (hb : r < b/2) (t : ℝ) (z : S p × E q)
    (hz : z ∈ cut p q) : ‖(P.push t r z).2‖ < b := by
  change ‖r • P.L (t,z.1) z.2‖ < b
  rw [norm_smul,Real.norm_of_nonneg hr.le]
  have h : ‖z.2‖ ≤ 1 := hz
  nlinarith [(P.bounds (t,z.1) z.2).2]

end MatrixPath

open _root_.IndexGeometry.TOP08.Rounding
abbrev baseDisk (p q : ℕ) := S p × E q
def incDisk (z : Foot p q) : baseDisk p q := (z.1,z.2.val)

structure Tube (C : BasedFrame M p q) where
  T : baseDisk p q → M
  b : ℝ
  pos : 0 < b
  zero : ∀ x, T (x,0) = C.i x
  vertical : ∀ x v, @id (Fin M.dim → ℝ) (mfderiv (model p q) M.model T (x,0) (0,v)) =
    C.lift x v
  inj : InjOn T {z | ‖z.2‖ < b}
  inside : ∀ z, ‖z.2‖ < b → T z ∈ M.model.interior M
  smooth : ∀ z, ‖z.2‖ < b → ContMDiffAt (model p q) M.model ∞ T z
  rank : ∀ z, ‖z.2‖ < b → Function.Bijective (mfderiv (model p q) M.model T z)

namespace Tube
variable {C : BasedFrame M p q} {R : S p → Orth q} (D : Tube C) (P : MatrixPath R)
  {r : ℝ} (hr : 0 < r) (hb : r < D.b/2)

lemma inc_mem (z : Foot p q) : incDisk z ∈ cut p q := z.2.property

include hr hb in
lemma family_smooth (t : ℝ) (z : baseDisk p q) (hz : z ∈ cut p q) :
    ContMDiffAt (model p q) M.model ∞ (D.T ∘ P.push t r) z :=
  (D.smooth _ (P.small hr hb t z hz)).comp z ((P.changeFiber t r hr).contMDiff z)

lemma restrict_eq (f : baseDisk p q → M) :
    EqOn (Surgery.extend (M := M) (f ∘ incDisk)) f (cut p q) := by
  rintro ⟨x,v⟩ (hv : ‖v‖ ≤ 1)
  simp [Surgery.extend,hv,incDisk]

set_option maxHeartbeats 1000000 in
def datum (hr : 0 < r) (hb : r < D.b/2) (t : ℝ) : Datum M p q where
  dim := C.dim
  a := (D.T ∘ P.push t r) ∘ incDisk
  inside := by
    rintro _ ⟨z,rfl⟩
    exact D.inside _ (P.small hr hb t _ (inc_mem z))
  embedding := by
    have : CompactSpace (Surgery.D q) := by
      apply isCompact_iff_compactSpace.mp
      simpa only [Metric.closedBall,dist_zero_right] using!
        isCompact_closedBall (0 : V (q+1)) 1
    have hc : Continuous (@incDisk p q) := continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact continuous_iff_continuousAt.mpr fun z =>
        (D.family_smooth P hr hb t _ (inc_mem z)).continuousAt.comp hc.continuousAt
    · intro z w h
      have e := (P.changeFiber t r hr).injective (D.inj
        (P.small hr hb t _ (inc_mem z)) (P.small hr hb t _ (inc_mem w)) h)
      exact Prod.ext (congrArg (fun a : baseDisk p q => a.1) e) (Subtype.ext (congrArg (fun a : baseDisk p q => a.2) e))
  smooth := by
    apply ContMDiffOn.congr _ (restrict_eq _)
    exact fun z hz => (D.family_smooth P hr hb t z hz).contMDiffWithinAt
  rank := by
    intro z hz
    let e := P.changeFiber t r hr
    have ht := (D.smooth _ (P.small hr hb t z hz)).mdifferentiableAt (by simp)
    have he := (e.contMDiff z).mdifferentiableAt (by simp)
    have hf : Function.Bijective (mfderiv (model p q) M.model (D.T ∘ P.push t r) z) := by
      rw [mfderiv_comp z ht he]
      exact (D.rank _ (P.small hr hb t z hz)).comp
        (e.mfderivToContinuousLinearEquiv (by simp) z).bijective
    unfold differential
    rw [mfderivWithin_congr_of_mem (restrict_eq (M := M) (D.T ∘ P.push t r)) hz,
      mfderivWithin_eq_mfderiv (cut_unique p q z hz) (ht.comp z he)]
    exact (tangentSpaceCast M.model _ _).bijective.comp hf

include hr hb in
lemma core_eq (t : ℝ) (x : S p) : core (D.datum P hr hb t) x = C.i x := by
  change D.T (x,r • P.L (t,x) 0) = _
  rw [map_zero,smul_zero,D.zero]

lemma cast_lift {f g : S p → M} (h : f = g) (x : S p) (v : GEO12.Tangent M (f x)) :
    @id (Fin M.dim → ℝ)
      (show GEO12.Tangent M (g x) from congrArg (fun k : S p → M => GEO12.Tangent M (k x)) h ▸ v) = v := by
  cases h
  rfl

include hr hb in
set_option maxHeartbeats 1200000 in
lemma first_frame : realizes C (D.datum P hr hb 0) r := by
  let A := D.datum P hr hb 0
  have h : core A = C.i := funext (D.core_eq P hr hb 0)
  refine ⟨h,?_⟩
  intro x v
  apply congrArg (corePlane A x).mkQ
  change @id (Fin M.dim → ℝ) (differential (M := M) A.a (x,0) (0,v)) =
    r • @id (Fin M.dim → ℝ) (show GEO12.Tangent M (core A x) from congrArg (fun k : S p → M => GEO12.Tangent M (k x)) h.symm ▸ C.lift x v)
  rw [cast_lift h.symm x]
  let F := D.T ∘ P.push 0 r
  have hz : (x,(0:E q)) ∈ cut p q := by simp [cut]
  have hd : MDifferentiableAt (model p q) M.model F (x,0) :=
    (D.family_smooth P hr hb 0 _ hz).mdifferentiableAt (by simp)
  change @id (Fin M.dim → ℝ)
    (mfderivWithin (model p q) M.model (Surgery.extend (M := M) (F ∘ incDisk)) (cut p q)
      (x,0) (0,v)) = _
  rw [mfderivWithin_congr_of_mem (restrict_eq (M := M) F) hz,
    mfderivWithin_eq_mfderiv (cut_unique p q _ hz) hd]
  let j := fun w : E q => (x,w)
  have hj : MDifferentiableAt 𝓘(ℝ,E q) (model p q) j 0 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have aj := mfderiv_comp_apply (0 : E q) hd hj v
  have dj : mfderiv 𝓘(ℝ,E q) (model p q) j 0 =
      ContinuousLinearMap.inr ℝ (TangentSpace 𝓘(ℝ,V p) x) (TangentSpace 𝓘(ℝ,E q) (0:E q)) :=
    mfderiv_prod_right
  rw [dj] at aj
  have a := congrArg (@id (Fin M.dim → ℝ)) aj
  refine Eq.trans a.symm ?_
  let m : EndSpace q := r • ContinuousLinearMap.id ℝ (E q)
  have eq : F ∘ j = (D.T ∘ j) ∘ m := by
    ext1 w
    change D.T (x,r • P.L (0,x) w) = _
    rw [P.start]
    rfl
  rw [eq]
  have dt : MDifferentiableAt (model p q) M.model D.T (x,0) :=
    (D.smooth _ (by simpa using D.pos)).mdifferentiableAt (by simp)
  have dg : MDifferentiableAt 𝓘(ℝ,E q) M.model (D.T ∘ j) (m 0) := by
    rw [map_zero]
    exact dt.comp _ hj
  rw [mfderiv_comp _ dg (m.differentiableAt.mdifferentiableAt),
    mfderiv_eq_fderiv,m.fderiv]
  have az := mfderiv_comp_apply (0:E q) dt hj (r • v)
  rw [dj] at az
  have b := congrArg (@id (Fin M.dim → ℝ)) az
  have zz : m 0 = 0 := map_zero _
  change @id (Fin M.dim → ℝ) (mfderiv 𝓘(ℝ,E q) M.model (D.T ∘ j) (m 0) (r • v)) = _
  rw [zz,b]
  exact (D.vertical x (r • v)).trans (map_smul _ _ _)

end Tube
namespace FootAtlas
open TraceCharts Atlas SmoothManifolds.ModelData SmoothManifolds.BoundaryData
open Filter Topology IndexGeometry.TOP05.Collars

def tests (p q : ℕ) : Plots (Foot p q) := ambient (fun z => (z.1.val,z.2.val))
def rim (p q : ℕ) := {z : Foot p q | ‖z.2.val‖ = 1}

lemma test_cont {d : ℕ} {s : Set (Euclidean d)} {f : s → Foot p q} {x : s}
    (h : tests p q s f x) : ContinuousAt f x := by
  have hp : Plot (fun y => ((f y).1.val,(f y).2.val)) x := h
  exact (hp.cont.fst.codRestrict (fun y => (f y).1.property)).prodMk_nhds
    (hp.cont.snd.codRestrict (fun y => (f y).2.property))

lemma patch {X : Type} [TopologicalSpace X] {j : X → Foot p q}
    (hj : IsOpenEmbedding j) (a : X) (c : ModelChart (p+q+1) .halfSpace X)
    (ha : a ∈ c.source)
    (face : ∀ z ∈ c.source, j z ∈ rim p q ↔
      (c z).val ∈ modelFace (p+q+1) .halfSpace)
    (test : ∀ {d : ℕ} (s : Set (Euclidean d)) (g : s → X) (x : s), g x ∈ c.source →
      ContinuousAt g x → (tests p q s (j ∘ g) x ↔ Plot (fun y => (c (g y)).val) x)) :
    atPoint (p+q) (tests p q) (rim p q) (j a) := by
  letI : Nonempty X := ⟨a⟩
  let e := hj.toOpenPartialHomeomorph j
  let b := e.symm.trans c
  refine ⟨b,⟨?_,?_⟩,e.map_source (show a ∈ e.source from trivial),?_⟩
  · intro z hz
    have h := face (e.symm z) hz.2
    rw [show j (e.symm z) = z from e.right_inv hz.1] at h
    exact h
  · intro d s f x hx
    have iff (hf : ContinuousAt f x) : tests p q s f x ↔ Plot (fun y => (b (f y)).val) x := by
      have eq := test s (e.symm ∘ f) x hx.2 ((e.symm.continuousAt hx.1).comp hf)
      refine Iff.trans ?_ eq
      have ev : (fun y => ((f y).1.val,(f y).2.val)) =ᶠ[𝓝 x]
          (fun y => ((e (e.symm (f y))).1.val,(e (e.symm (f y))).2.val)) := by
        filter_upwards [hf.eventually (e.open_target.eventually_mem hx.1)] with y hy
        rw [e.right_inv hy]
      exact ⟨fun h => plot_congr h ev,fun h => plot_congr h ev.symm⟩
    exact ⟨fun h => ⟨test_cont h,(iff (test_cont h)).mp h⟩,fun h => (iff h.1).mpr h.2⟩
  · change e.symm (e a) ∈ c.source
    rwa [e.left_inv (show a ∈ e.source from trivial)]

set_option maxHeartbeats 1000000 in
lemma boundary (v : S p) (w : S q) :
    atPoint (p+q) (tests p q) (rim p q) (v,edge w) := by
  let t : Tick := ⟨0,le_rfl,zero_lt_one⟩
  let j := Prod.map (id : S p → S p) (@collarDisk q) ∘ Homeomorph.prodAssoc (S p) (S q) Tick
  have hj : IsOpenEmbedding j := (IsOpenEmbedding.id.prodMap (collar_open q)).comp
    (Homeomorph.prodAssoc _ _ _).isOpenEmbedding
  have eq : j ((v,w),t) = (v,edge w) := Prod.ext rfl (Subtype.ext (by change ((1:ℝ)-0) • w.val = w.val; simp))
  rw [← eq]
  obtain ⟨c,hc,tc⟩ := (flat_sphere v).prod (flat_sphere w)
  have hd : Module.finrank ℝ (V p × V q) = p+q := by simp [V,Module.finrank_prod]
  let e := (c.prod ((nonneg_open 1).toOpenPartialHomeomorph (@nonneg 1))).trans
    (halfE hd).toOpenPartialHomeomorph
  refine patch hj ((v,w),t) e ⟨⟨hc,trivial⟩,trivial⟩ ?_ ?_
  · intro z _
    change ‖(collarDisk (z.1.2,z.2)).val‖ = 1 ↔
      (halfE hd (c z.1,nonneg z.2)).val ∈ _
    rw [collar_norm,halfE_face]
    change 1-z.2.val = 1 ↔ z.2.val = 0
    simp
  · intro d s g x hx cg
    refine Iff.trans ?_ (halfE_plot (x := x) hd (fun y => (c (g y).1,nonneg (g y).2))).symm
    refine Iff.trans ?_ (and_congr_left' (tc s (Prod.fst ∘ g) x hx.1.1 cg.fst))
    change Plot (fun y => ((g y).1.1.val,(1-(g y).2.val) • (g y).1.2.val)) x ↔
      (Plot (fun y => (g y).1.1.val) x ∧ Plot (fun y => (g y).1.2.val) x) ∧
        Plot (fun y => (g y).2.val) x
    rw [plot_pair,plot_polar (fun y => (g y).1.2) (fun y => 1-(g y).2.val)
      (Eventually.of_forall fun y => sub_pos.mpr (g y).2.property.2),
      show Plot (fun y => 1-(g y).2.val) x ↔ _ from plot_affine true (fun y => (g y).2.val)]
    tauto

set_option maxHeartbeats 1200000 in
lemma inner (v : S p) (w : Ball q) :
    atPoint (p+q) (tests p q) (rim p q) (v,ballDisk w) := by
  have hw : Flat (ambient Subtype.val) w (V (q+1)) :=
    (flat_id w.val).pull (ball_val q) (fun _ _ _ _ => Iff.rfl)
  obtain ⟨c,hc,tc⟩ := (flat_sphere v).prod hw
  let l : (V p × V (q+1)) ≃L[ℝ] Euclidean (p+q) × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,V,Euclidean];omega)
  let i := Prod.map (id : Euclidean (p+q) → Euclidean (p+q)) positiveHeight
  have hi : IsOpenEmbedding i := IsOpenEmbedding.id.prodMap positive_open
  have hd : Module.finrank ℝ (Euclidean (p+q)) = p+q := by simp [Euclidean]
  let e := ((c.trans l.toHomeomorph.toOpenPartialHomeomorph).trans
    (hi.toOpenPartialHomeomorph i)).trans (halfE hd).toOpenPartialHomeomorph
  refine patch ((IsOpenEmbedding.id (X := S p)).prodMap (ball_open q)) (v,w) e
    ⟨⟨⟨hc,trivial⟩,trivial⟩,trivial⟩ ?_ ?_
  · intro z _
    change ‖z.2.val‖ = 1 ↔ (halfE hd (i (l (c z)))).val ∈ _
    rw [halfE_face]
    exact iff_of_false z.2.property.ne (Real.exp_pos _).ne'
  · intro d s g x hx cg
    refine Iff.trans ?_ (halfE_plot (x := x) hd (i ∘ l ∘ c ∘ g)).symm
    refine (plot_pair (x := x) (fun y => ((g y).1.val,(g y).2.val))).trans ?_
    exact (tc s g x hx.1.1.1 cg).trans (((linear_plot (x := x) l (c ∘ g)).symm.trans
      (plot_pair (l ∘ c ∘ g))).trans (and_congr_right fun _ =>
        (exp_plot (fun y => (l (c (g y))).2)).symm))

theorem exists_atlas (p q : ℕ) :
    ∃ L : SmoothManifolds.SmoothManifold (p+(q+1)) .halfSpace (Foot p q),
      ∀ z, matchesAt (tests p q) (charts L) id z := by
  let K : Set (ModelChart (p+q+1) .halfSpace (Foot p q)) := {c | adapted (tests p q) (rim p q) c}
  have h : LocalModels (p+q) (tests p q) (rim p q) := by
    rintro ⟨v,w⟩
    rcases w.property.eq_or_lt with he|hi
    · exact boundary v (⟨w.val,mem_sphere_zero_iff_norm.mpr he⟩ : S q)
    · exact inner v (⟨w.val,hi⟩ : Ball q)
  have hs := atlas_of_extends K h (fun _ he _ ha _ hx hy => adapted_transition he ha hx hy)
  let W := fromAtlas (lastModel (p+q)) (lastModel_val _) K hs
  refine ⟨W.presentation,?_⟩
  intro z d s f x _
  let e := (gluedCharts K hs).chartAt (f x)
  have he : adapted (tests p q) (rim p q) e := (gluedCharts K hs).chart_mem_atlas (f x)
  have hx : f x ∈ e.source := (gluedCharts K hs).mem_chart_source (f x)
  rw [he.2 s f x hx]
  exact ⟨fun h => Atlas.chartPlot (M := W) (g := f) h.1 h.2,
    fun h => ⟨h.1,Atlas.plotChart (M := W) (g := f) h⟩⟩

open GEO12.Atlas GEO12.Support.AtlasComparison

abbrev Locus (p q : ℕ) := SmoothManifolds.SmoothManifold (p+(q+1)) .halfSpace (Foot p q)

variable {L : Locus p q} (hL : ∀ z, matchesAt (tests p q) (charts L) id z)
include hL in
lemma extension {c : ModelChart (p+(q+1)) .halfSpace (Foot p q)}
    (hc : c ∈ L.smoothStructure.val) {z : Foot p q} (hz : z ∈ c.source) :
    ∃ g : Euclidean (p+(q+1)) → baseDisk p q,
      (∀ᶠ w in 𝓝 (c z).val, ContMDiffAt 𝓘(ℝ,Euclidean (p+(q+1))) (model p q) ∞ g w) ∧
      ∀ᶠ y in 𝓝 z, g (c y).val = incDisk y := by
  have h := (hL _ _ _ c.symm (c z) rfl).mpr
  have a : charts L _ c.symm (c z) := by
    apply (JointTopology.DGlue.testChart L hc _ _ _ (c.map_target (c.map_source hz))).mpr
    exact ⟨c.symm.continuousAt (c.map_source hz),univ,isOpen_univ,mem_univ _,id,
      contDiff_id.contDiffOn,(c.open_target.eventually_mem (c.map_source hz)).mono
        fun _ hy => congrArg Subtype.val (c.right_inv hy).symm⟩
  obtain ⟨U,ho,hu,G,hd,he⟩ := h a
  have eq : ∀ᶠ y in 𝓝 z, G (c y).val = inc (incDisk y) := by
    filter_upwards [(c.continuousAt hz).eventually he,c.open_source.mem_nhds hz] with y hy hcy
    change G (c y).val = inc (incDisk (c.symm (c y))) at hy
    rwa [c.left_inv hcy] at hy
  have hn : (G (c z).val).1 ≠ 0 := by rw [eq.self_of_nhds]; exact inc_ne _
  refine ⟨normalizeFirst z.1 ∘ G,?_,?_⟩
  · filter_upwards [ho.mem_nhds hu,(hd.continuousOn.continuousAt
      (ho.mem_nhds hu)).fst.eventually_ne hn] with w hw hnw
    exact (smooth_normalize z.1 hnw).comp w (hd.contDiffAt (ho.mem_nhds hw)).contMDiffAt
  · filter_upwards [eq] with y hy
    rw [Function.comp_apply,hy,normalize_inc]

abbrev jointModel (p q : ℕ) := (𝓘(ℝ,ℝ)).prod (model p q)
def param (z : unitInterval × Foot p q) : ℝ × baseDisk p q := (z.1.val,incDisk z.2)
def Regular (M : Space) (F : ℝ × baseDisk p q → M) :=
  ∀ z : unitInterval × Foot p q, ∀ᶠ w in 𝓝 (param z),
    ContMDiffAt (jointModel p q) M.model ∞ F w

include hL in
set_option maxHeartbeats 1500000 in
lemma joint {F : ℝ × baseDisk p q → M} (hf : Regular M F) :
    JointTopology.IsSmoothPathFamily L M.presentation (F ∘ param) := by
  have cp : Continuous (@param p q) := by unfold param incDisk; fun_prop
  have ch : Continuous (F ∘ param) := continuous_iff_continuousAt.mpr fun z =>
    (hf z).self_of_nhds.continuousAt.comp cp.continuousAt
  refine ⟨ch,?_⟩
  intro z c hc d hd hx hy
  obtain ⟨g,hg,he⟩ := extension hL hc hx
  let i := fun y : unitInterval × Foot p q => (y.1.val,(c y.2).val)
  let J := fun w : ℝ × Euclidean (p+(q+1)) => (w.1,g w.2)
  have sj : ∀ᶠ w in 𝓝 (i z), ContMDiffAt 𝓘(ℝ,ℝ × Euclidean (p+(q+1)))
      (jointModel p q) ∞ J w := by
    filter_upwards [continuous_snd.continuousAt.eventually hg] with w hw
    exact contDiffAt_fst.contMDiffAt.prodMk (hw.comp w contDiffAt_snd.contMDiffAt)
  have eq : ∀ᶠ y in 𝓝 z, J (i y) = param y :=
    (continuous_snd.continuousAt.eventually he).mono fun _ h => Prod.ext rfl h
  have tj := sj.self_of_nhds.continuousAt.tendsto
  rw [eq.self_of_nhds] at tj
  let k := extChartAt M.model (F (param z))
  have hm := (maps M M id).mp contMDiff_id
  obtain ⟨U,ho,hu,H,hs,ha⟩ := (hm (F (param z))).2 (chart M (F (param z)))
    (M.compatible (chart_mem_atlas _ _)) d hd (mem_chart_source _ _) hy
  have hu' : k (F (param z)) ∈ U := by unfold k; rw [extValue]; exact hu
  have tf := (hf z).self_of_nhds.continuousAt.tendsto.comp tj
  have tk : ContinuousAt k (F (param z)) := (contMDiffAt_extChartAt (n := ∞)).continuousAt
  have sH : ∀ᶠ w in 𝓝 (i z), ContDiffAt ℝ ∞ (H ∘ k ∘ F ∘ J) w := by
    filter_upwards [sj,tj.eventually (hf z),tf (extChartAt_source_mem_nhds
      (I := M.model) (F (param z))),(tk.tendsto.comp tf) (ho.mem_nhds hu')] with w sw fw kw uw
    rw [extChartAt_source] at kw
    exact (hs.contDiffAt (ho.mem_nhds uw)).comp w
      ((contMDiffAt_extChartAt' (I := M.model) kw).comp w (fw.comp w sw)).contDiffAt
  obtain ⟨W,hW,ow,hw⟩ := mem_nhds_iff.mp sH
  refine ⟨W,ow,hw,H ∘ k ∘ F ∘ J,fun w h => (show ContDiffAt ℝ ∞ _ w from
    hW h).contDiffWithinAt,?_⟩
  filter_upwards [eq,ch.continuousAt.eventually ha] with y e a
  change H (k (F (J (i y)))) = _
  rw [e]
  simpa only [k,extValue,Function.comp_apply,id_eq] using a

end FootAtlas
open FootAtlas

namespace Tube
variable {C : BasedFrame M p q} {R : S p → Orth q} (D : Tube C) (P : MatrixPath R)
  {r : ℝ} (hr : 0 < r) (hb : r < D.b/2)

def family (r : ℝ) (z : ℝ × baseDisk p q) := D.T (P.push z.1 r z.2)

set_option maxHeartbeats 1500000
lemma near (r : ℝ) (z : ℝ × baseDisk p q) (h : ‖(P.push z.1 r z.2).2‖ < D.b) :
    ∀ᶠ w in 𝓝 z, ContMDiffAt (jointModel p q) M.model ∞ (D.family P r) w := by
  let f := fun y : ℝ × baseDisk p q => P.push y.1 r y.2
  have hf : ContMDiff (jointModel p q) (model p q) ∞ f := P.push_smooth r
  have hn : ∀ᶠ w in 𝓝 z, ‖(f w).2‖ < D.b :=
    (hf.continuous.continuousAt.snd.norm).eventually (gt_mem_nhds h)
  filter_upwards [hn] with w hw
  exact (D.smooth (f w) hw).comp w (hf w)

include hr hb in
lemma regular : Regular M (D.family P r) :=
  fun z => D.near P r (param z) (P.small hr hb z.1.val _ (inc_mem z.2))

include hr hb in
lemma track : Track (D.datum P hr hb 0) (D.datum P hr hb 1) (D.family P r ∘ param) := by
  obtain ⟨L,hL⟩ := exists_atlas p q
  refine ⟨fun _ => rfl,fun _ => rfl,?_,L,hL,joint hL (D.regular P hr hb),?_⟩
  · rintro _ ⟨z,rfl⟩
    exact D.inside _ (P.small hr hb z.1.val _ (inc_mem z.2))
  · intro t
    let A := D.datum P hr hb t.val
    exact JointTopology.Decomposition.plotEmbedding
      (X := (⟨Foot p q,.halfSpace,L⟩ : Body (p+(q+1)))) (Y := asBody M)
      (u := A.a) A.embedding (fun z d s g x e =>
        (hL z d s g x e).symm.trans (attaching_plots A z d s g x e))

end Tube

lemma framing_of_tubes
    (tubes : ∀ {M : Space} {p q : ℕ} (C : BasedFrame M p q), Nonempty (Tube C)) :
    framingType := by
  intro M p q C R hR h
  obtain ⟨U,hU,h0,h1⟩ := h
  obtain ⟨L,hs,ha,he,hb⟩ := smooth_matrices R hR U hU h0 h1
  let P : MatrixPath R := ⟨L,hs,ha,he,hb⟩
  obtain ⟨D⟩ := tubes C
  refine ⟨D.T,D.b/2,half_pos D.pos,?_⟩
  rintro r ⟨hr,hu⟩
  refine ⟨D.datum P hr hu 0,D.datum P hr hu 1,D.family P r ∘ param,
    D.first_frame P hr hu,?_,?_,D.track P hr hu,?_⟩
  · intro z
    change D.T (z.1,r • P.L (0,z.1) z.2.val) = _
    rw [P.start]
  · intro z
    change D.T (z.1,r • P.L (1,z.1) z.2.val) =
      D.T (z.1,r • P.L (0,z.1) (R z.1 z.2.val))
    rw [P.finish,P.start]
  · exact fun t x => D.core_eq P hr hu t.val x

namespace Construction
open Filter SmoothManifolds.ModelData
variable (C : BasedFrame M p q)
abbrev Coord (M : Space) := Fin M.dim → ℝ
abbrev loc (M : Space) (m : M) := extChartAt M.model m

def columns (m : M) (x : S p) : E q →L[ℝ] Coord M :=
  LinearMap.toContinuousLinearMap
    ((mfderiv M.model 𝓘(ℝ,Coord M) (loc M m) (C.i x)).toLinearMap.comp (C.lift x))

lemma column_smooth (m : M) (x : S p) (hx : C.i x ∈ (loc M m).source) (v : E q) :
    ContMDiffAt 𝓘(ℝ,V p) 𝓘(ℝ,Coord M) ∞ (fun y => columns C m y v) x := by
  let a : S p → TangentBundle M.model M := fun y => ⟨C.i y,C.lift y v⟩
  have hc : ContMDiffAt M.model 𝓘(ℝ,Coord M) ∞ (loc M m) (a x).1 := by
    rw [loc,extChartAt_source] at hx
    exact contMDiffAt_extChartAt' hx
  have ht := hc.contMDiffAt_tangentMap (X := a x) (m := ∞) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace (Coord M) 𝓘(ℝ,Coord M)).contMDiffAt.comp x
    (ht.comp x (C.regular v x))

lemma columns_smooth (m : M) (x : S p) (hx : C.i x ∈ (loc M m).source) :
    ContMDiffAt 𝓘(ℝ,V p) 𝓘(ℝ,E q →L[ℝ] Coord M) ∞ (columns C m) x := by
  let b := (EuclideanSpace.basisFun (Fin (q+1)) ℝ).toBasis
  let L : (Fin (q+1) → Coord M) ≃L[ℝ] (E q →L[ℝ] Coord M) :=
    ((b.constr ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have eq : columns C m = L ∘ (fun y i => columns C m y (b i)) := by
    ext1 y
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    exact (Module.Basis.constr_basis b ℝ (fun j => columns C m y (b j)) i).symm
  rw [eq]
  exact L.contDiff.contMDiff.contMDiffAt.comp x
    (contMDiffAt_pi_module_iff.mpr fun i => column_smooth C m x hx _)

def Vertical (u : baseDisk p q → M) (x : S p) :=
  ∀ v : E q, @id (Coord M) (mfderiv 𝓘(ℝ,E q) M.model (fun w => u (x,w)) 0 v) = C.lift x v

lemma vertical_iff (m : M) (x : S p) (hx : C.i x ∈ (loc M m).source)
    (u : baseDisk p q → M) (hu : u (x,0) = C.i x)
    (hs : SmoothNear (M := M) u (x,0)) :
    Vertical C u x ↔
      HasFDerivAt (fun w => loc M m (u (x,w))) (columns C m x) 0 := by
  let f := fun w : E q => u (x,w)
  let c := loc M m
  have hf : MDifferentiableAt 𝓘(ℝ,E q) M.model f 0 :=
    (hs.self_of_nhds.mdifferentiableAt (by simp)).comp _
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hx' : f 0 ∈ c.source := by change u (x,0) ∈ _; rw [hu]; exact hx
  have hc : MDifferentiableAt M.model 𝓘(ℝ,Coord M) c (f 0) := by
    rw [show c = extChartAt M.model m from rfl,extChartAt_source] at hx'
    exact (contMDiffAt_extChartAt' (I := M.model) (n := ∞) hx').mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (c ∘ f) 0 := (hc.comp _ hf).differentiableAt
  have e (v : E q) : fderiv ℝ (c ∘ f) 0 v =
      mfderiv M.model 𝓘(ℝ,Coord M) c (C.i x) (mfderiv 𝓘(ℝ,E q) M.model f 0 v) := by
    have a := mfderiv_comp_apply (0:E q) hc hf v
    rw [mfderiv_eq_fderiv] at a
    have b := congrArg (@id (Coord M)) a
    change fderiv ℝ (c ∘ f) 0 v = @id (Coord M)
      (mfderiv M.model 𝓘(ℝ,Coord M) c (f 0) (mfderiv 𝓘(ℝ,E q) M.model f 0 v)) at b
    rw [show f 0 = C.i x from hu] at b
    exact b
  obtain ⟨l,hl⟩ := isInvertible_mfderiv_extChartAt hx
  constructor
  · intro h
    suffices fderiv ℝ (c ∘ f) 0 = columns C m x by
      exact this ▸ hd.hasFDerivAt
    ext1 v
    exact (e v).trans (congrArg (fun w : Coord M =>
      @id (Coord M) (mfderiv M.model 𝓘(ℝ,Coord M) c (C.i x) w)) (h v))
  · intro h v
    have eq := (e v).symm.trans (congrArg (fun a : E q →L[ℝ] Coord M => a v) h.fderiv)
    apply l.injective
    change l.toContinuousLinearMap _ = l.toContinuousLinearMap _
    rw [hl]
    exact eq

def Good (u : baseDisk p q → M) : Prop :=
  ∀ x, u (x,0) = C.i x ∧ SmoothNear (M := M) u (x,0)

def Upgrade (s : Set (S p)) : Prop :=
  ∀ u, Good C u → ∃ v, Good C v ∧ ∀ x, x ∈ s ∨ Vertical C u x → Vertical C v x

lemma local_upgrade (a : S p) : ∃ s ∈ 𝓝 a, Upgrade C s := by
  classical
  let m := C.i a
  let c := loc M m
  have ht : c.target ∈ 𝓝 (c m) := by
    have h := extChartAt_target_mem_nhdsWithin (I := M.model) m
    rw [nhdsWithin_eq_nhds.mpr (range_mem_nhds_isInteriorPoint
      (show M.model.IsInteriorPoint m from C.inside (mem_range_self a)))] at h
    exact h
  have hc : ContinuousAt c m := (contMDiffAt_extChartAt (n := ∞)).continuousAt
  have hn : ∀ᶠ x in 𝓝 a, C.i x ∈ c.source ∧ c.target ∈ 𝓝 (c (C.i x)) :=
    C.smooth.continuous.continuousAt.eventually
      ((show ∀ᶠ y in 𝓝 m, y ∈ c.source from extChartAt_source_mem_nhds m).and
        (hc.eventually (eventually_eventually_nhds.mpr ht)))
  obtain ⟨W,hW,ow,ha⟩ := mem_nhds_iff.mp hn
  obtain ⟨φ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,V p)
    ow.isClosed_compl (isClosed_singleton (x := a)) (by simpa using ha) (n := ⊤)
  have hone : ∀ᶠ x in 𝓝 a, φ x = 1 := by simpa using h1
  refine ⟨{x | φ x = 1},hone,?_⟩
  intro u hu
  let b := fun z : baseDisk p q =>
    φ z.1 • ((columns C m z.1 z.2 + c (C.i z.1)) - c (u z)) + c (u z)
  let v := fun z : baseDisk p q => if φ z.1 = 0 then u z else c.symm (b z)
  have zero (x) (hx : x ∉ W) : ∀ᶠ y in 𝓝 x, φ y = 0 :=
    (eventually_nhdsSet_iff_forall.mp h0) x hx
  have b0 (x) : b (x,0) = c (C.i x) := by simp [b,(hu x).1]
  have src (x) (hx : x ∈ W) : ∀ᶠ z in 𝓝 (x,(0:E q)), u z ∈ c.source :=
    (hu x).2.self_of_nhds.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' (I := M.model) (x := m) (by rw [(hu x).1]; exact (hW hx).1))
  have bs (x) (hx : x ∈ W) : ∀ᶠ z in 𝓝 (x,(0:E q)),
      ContMDiffAt (model p q) 𝓘(ℝ,Coord M) ∞ b z := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (ow.mem_nhds hx),
      src x hx,(hu x).2] with z hz hz' hs
    have hi := (hW hz).1
    have hl := columns_smooth C m z.1 hi
    unfold c loc at hz' hi
    rw [extChartAt_source] at hz' hi
    have hd := (contMDiffAt_extChartAt' (I := M.model) (n := ∞) hz').comp z hs
    have hg := (contMDiffAt_extChartAt' (I := M.model) (n := ∞) hi).comp z.1 (C.smooth z.1)
    exact (((φ.contMDiff z.1).comp z contMDiffAt_fst).smul
      ((((hl.comp z contMDiffAt_fst).clm_apply contMDiffAt_snd).add
        (hg.comp z contMDiffAt_fst)).sub hd)).add hd
  have gv : Good C v := by
    intro x
    by_cases hx : x ∈ W
    · have hv : c.target ∈ 𝓝 (b (x,0)) := by rw [b0]; exact (hW hx).2
      refine ⟨?_,smoothNear_congr (smoothNear_inverse_chart m (bs x hx) hv) ?_⟩
      · simp [v,b0,(hu x).1,c.left_inv (hW hx).1]
      · filter_upwards [src x hx] with z hz
        change v z = c.symm (b z)
        by_cases h : φ z.1 = 0
        · simp [v,b,h,c.left_inv hz]
        · simp [v,h]
    · refine ⟨by simp [v,(zero x hx).self_of_nhds,(hu x).1],smoothNear_congr (hu x).2 ?_⟩
      filter_upwards [continuous_fst.continuousAt.eventually (zero x hx)] with z hz
      simp [v,hz]
  refine ⟨v,gv,?_⟩
  intro x hh
  have he (w) (h : φ x = 0) : v (x,w) = u (x,w) := by simp [v,h]
  by_cases hp : φ x = 0
  · have ho := hh.resolve_left (show x ∉ {y | φ y = 1} from hp.trans_ne zero_ne_one)
    unfold Vertical
    rw [show (fun w => v (x,w)) = (fun w => u (x,w)) from funext (fun w => he w hp)]
    exact ho
  have hx : x ∈ W := by_contra fun k => hp (zero x k).self_of_nhds
  apply (vertical_iff C m x (hW hx).1 v (gv x).1 (gv x).2).mpr
  have eq : (fun w => c (v (x,w))) =ᶠ[𝓝 (0:E q)] (fun w => b (x,w)) := by
    have hv : c.target ∈ 𝓝 (b (x,0)) := by rw [b0]; exact (hW hx).2
    have ct : ContinuousAt (fun w : E q => b (x,w)) 0 :=
      (bs x hx).self_of_nhds.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
    filter_upwards [ct.preimage_mem_nhds hv] with w hw
    simp [v,hp,c.right_inv (show b (x,w) ∈ c.target from hw)]
  refine HasFDerivAt.congr_of_eventuallyEq ?_ eq
  have hL := (columns C m x).hasFDerivAt (x := 0) |>.add_const (c (C.i x))
  rcases hh with h|h
  · change φ x = 1 at h
    simpa [b,h] using hL
  · have d := (vertical_iff C m x (hW hx).1 u (hu x).1 (hu x).2).mp h
    simpa only [sub_self,smul_zero,zero_add] using! (((hL.sub d).const_smul (φ x)).add d)

lemma build : ∃ u, Good C u ∧ ∀ x, Vertical C u x := by
  have hi : Upgrade C univ := by
    refine (isCompact_univ (X := S p)).induction_on ?_ ?_ ?_ ?_
    · exact fun u h => ⟨u,h,fun _ hh => hh.resolve_left id⟩
    · intro s t hst ht u h
      obtain ⟨v,hv,e⟩ := ht u h
      exact ⟨v,hv,fun x hx => e x (hx.imp_left (@hst x))⟩
    · intro s t hs ht u h
      obtain ⟨v,hv,e⟩ := hs u h
      obtain ⟨w,hw,f⟩ := ht v hv
      refine ⟨w,hw,fun x hx => f x ?_⟩
      rcases hx with (h|h)|h
      · exact .inr (e x (.inl h))
      · exact .inl h
      · exact .inr (e x (.inr h))
    · intro a _
      rw [nhdsWithin_univ]
      exact local_upgrade C a
  obtain ⟨v,hv,e⟩ := hi (fun z => C.i z.1)
    (fun x => ⟨rfl,Eventually.of_forall fun y => C.smooth.comp contMDiff_fst y⟩)
  exact ⟨v,hv,fun x => e x (.inl trivial)⟩

variable {C} {u : baseDisk p q → M}

lemma vertical_at (g : Good C u) (h : ∀ x, Vertical C u x) (x : S p) (v : E q) :
    @id (Coord M) (mfderiv (model p q) M.model u (x,0) (0,v)) = C.lift x v := by
  have hd := (g x).2.self_of_nhds.mdifferentiableAt (by simp)
  have e := mfderiv_comp_apply (0:E q) hd
    (show MDifferentiableAt 𝓘(ℝ,E q) (model p q) (fun w => (x,w)) 0 from
      mdifferentiableAt_const.prodMk mdifferentiableAt_id) v
  unfold model at e
  rw [mfderiv_prod_right] at e
  exact (congrArg (@id (Coord M)) e.symm).trans (h x v)

lemma rank_zero (g : Good C u) (h : ∀ x, Vertical C u x) (x : S p) :
    Function.Bijective (mfderiv (model p q) M.model u (x,0)) := by
  have hd := (g x).2.self_of_nhds.mdifferentiableAt (by simp)
  let L := mfderiv (model p q) M.model u (x,0)
  have left (v : V p) : @id (Coord M) (L (v,0)) = mfderiv 𝓘(ℝ,V p) M.model C.i x v := by
    have e := mfderiv_comp_apply x hd
      (show MDifferentiableAt 𝓘(ℝ,V p) (model p q) (fun y => (y,(0:E q))) x from
        mdifferentiableAt_id.prodMk mdifferentiableAt_const) v
    unfold model at e
    rw [mfderiv_prod_left] at e
    have t := congrArg (@id (Coord M)) e.symm
    rw [show u ∘ (fun y => (y,0)) = C.i from funext fun y => (g y).1] at t
    exact t
  have eq : (fun z : V p × E q => @id (Coord M) (L z)) =
      (fun z => mfderiv 𝓘(ℝ,V p) M.model C.i x z.1 + C.lift x z.2) := by
    funext z
    have a := congrArg (@id (Coord M)) (L.map_add (z.1,0) (0,z.2))
    have hsum : (z.1,0) + (0,z.2) = (z : TangentSpace (model p q) (x,(0:E q))) := by
      change ((z.1,0) : V p × E q) + (0,z.2) = z
      simp
    have a' := (congrArg (fun w => @id (Coord M) (L w)) hsum.symm).trans a
    exact a'.trans (congrArg₂ (· + ·) (left z.1) (vertical_at g h x z.2))
  change Function.Bijective (fun z : V p × E q => @id (Coord M) (L z))
  rw [eq]
  exact C.full x

/-- A left inverse into source coordinates suffices both for local
injectivity and for persistence of full rank. -/
lemma local_coordinates {x : baseDisk p q} (hs : SmoothNear (M := M) u x)
    (hr : Function.Bijective (mfderiv (model p q) M.model u x)) :
    ∃ v : M → V p × E q,
      (∀ᶠ y in 𝓝 (u x), ContMDiffAt M.model 𝓘(ℝ,V p × E q) ∞ v y) ∧
      (v ∘ u =ᶠ[𝓝 x] extChartAt (model p q) x) := by
  let e := extChartAt (model p q) x
  let c := extChartAt M.model (u x)
  have hx : x ∈ e.source := mem_extChartAt_source _
  have he : ContMDiffAt 𝓘(ℝ,V p × E q) (model p q) ∞ e.symm (e x) :=
    (contMDiffOn_extChartAt_symm (I := model p q) x).contMDiffAt (extChartAt_target_mem_nhds x)
  have ht := he.continuousAt.tendsto
  rw [e.left_inv hx] at ht
  have hc : ContinuousAt c (u x) := (contMDiffAt_extChartAt (n := ∞)).continuousAt
  have hd : ∀ᶠ z in 𝓝 (e x), ContDiffAt ℝ ∞ (c ∘ u ∘ e.symm) z := by
    filter_upwards [ht.eventually hs,extChartAt_target_mem_nhds (I := model p q) x,
      (hs.self_of_nhds.continuousAt.tendsto.comp ht)
        (extChartAt_source_mem_nhds (I := M.model) (u x))] with z hz hze hzc
    rw [extChartAt_source] at hzc
    have de := (contMDiffOn_extChartAt_symm (I := model p q) (n := ∞) x).contMDiffAt
      (extChartAt_target_mem_nhds' hze)
    exact ((contMDiffAt_extChartAt' (I := M.model) hzc).comp z (hz.comp z de)).contDiffAt
  rw [mfderiv,ite_eq_left (hs.self_of_nhds.mdifferentiableAt (by simp)),
    fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)] at hr
  obtain ⟨g,hg,hl,_⟩ := inverse_euclidean hd hr
  rw [show (c ∘ u ∘ e.symm) (e x) = c (u x) by simp only [Function.comp_apply,e.left_inv hx]] at hg
  refine ⟨g ∘ c,?_,?_⟩
  · filter_upwards [hc.eventually hg,extChartAt_source_mem_nhds (I := M.model) (u x)] with y hy hy'
    rw [extChartAt_source] at hy'
    exact hy.contMDiffAt.comp y (contMDiffAt_extChartAt' hy')
  · have et : ContinuousAt e x := (contMDiffAt_extChartAt (n := ∞)).continuousAt
    filter_upwards [et.eventually hl,extChartAt_source_mem_nhds (I := model p q) x] with y hy hy'
    change g (c (u (e.symm (e y)))) = e y at hy
    rwa [e.left_inv hy'] at hy

def Safe (M : Space) (u : baseDisk p q → M) (z : baseDisk p q) : Prop :=
  u z ∈ M.model.interior M ∧ ContMDiffAt (model p q) M.model ∞ u z ∧
  Function.Bijective (mfderiv (model p q) M.model u z)

lemma near_zero (g : Good C u) (h : ∀ x, Vertical C u x) (a : S p) :
    (∃ s ∈ 𝓝 (a,(0:E q)), InjOn u s) ∧ ∀ᶠ z in 𝓝 (a,(0:E q)), Safe M u z := by
  let x := (a,(0:E q))
  let e := extChartAt (model p q) x
  have hs : SmoothNear (M := M) u x := (g a).2
  obtain ⟨v,hv,he⟩ := local_coordinates hs (rank_zero g h a)
  have src : e.source ∈ 𝓝 x := extChartAt_source_mem_nhds x
  constructor
  · refine ⟨{z | (v ∘ u) z = e z} ∩ e.source,inter_mem he src,?_⟩
    intro y hy z hz eq
    exact e.injOn hy.2 hz.2 (hy.1.symm.trans ((congrArg v eq).trans hz.1))
  have hi : u x ∈ M.model.interior M := by
    rw [show u x = C.i a from (g a).1]
    exact C.inside (mem_range_self _)
  have ct := hs.self_of_nhds.continuousAt
  filter_upwards [hs,src,ct.eventually hv,he.eventuallyEq_nhds,
    ct.eventually ((M.model.isOpen_interior (n := ∞) (by simp)).eventually_mem hi)]
    with z dz ez vz eq iz
  refine ⟨iz,dz,?_⟩
  have inj : Function.Injective (mfderiv (model p q) M.model u z) := by
    have hp : Function.Injective
        (mfderiv (model p q) 𝓘(ℝ,V p × E q) (v ∘ u) z) := by
      rw [eq.mfderiv_eq]
      obtain ⟨l,hl⟩ := isInvertible_mfderiv_extChartAt (I := model p q) ez
      exact (tangentSpaceCast _ _ _).injective.comp
        (show Function.Injective (mfderiv (model p q) 𝓘(ℝ,V p × E q) e z) by
          rw [← hl]; exact l.injective)
    rw [mfderiv_comp z (vz.mdifferentiableAt (by simp)) (dz.mdifferentiableAt (by simp))] at hp
    exact fun _ _ eq' => hp (congrArg (mfderiv M.model 𝓘(ℝ,V p × E q) v (u z)) eq')
  refine ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (model p q) M.model u z).toLinearMap) ?_).mp inj⟩
  change Module.finrank ℝ (V p × E q) = Module.finrank ℝ (Coord M)
  simp [Coord,E,V,Module.finrank_prod,C.dim]

theorem tube (C : BasedFrame M p q) : Nonempty (Tube C) := by
  obtain ⟨u,g,h⟩ := build C
  let K : Set (baseDisk p q) := univ ×ˢ {0}
  have hi : InjOn u K := by
    rintro ⟨x,v⟩ ⟨_,(hv : v = 0)⟩ ⟨y,w⟩ ⟨_,(hw : w = 0)⟩ eq
    subst v w
    rw [(g x).1,(g y).1] at eq
    exact Prod.ext (C.emb.injective eq) rfl
  have hc : IsCompact K := isCompact_univ.prod isCompact_singleton
  obtain ⟨U,ho,hk,hu⟩ := hi.exists_isOpen_superset hc (by
    rintro ⟨x,v⟩ ⟨_,(hv : v = 0)⟩
    subst v
    exact (g x).2.self_of_nhds.continuousAt) (by
    rintro ⟨x,v⟩ ⟨_,(hv : v = 0)⟩
    subst v
    exact (near_zero g h x).1)
  have sub : K ⊆ U ∩ interior {z | Safe M u z} := by
    intro z hz
    refine ⟨hk hz,mem_interior_iff_mem_nhds.mpr ?_⟩
    rcases z with ⟨x,v⟩
    have hv : v = 0 := hz.2
    subst v
    exact (near_zero g h x).2
  obtain ⟨V,W,_,hw,hv,hw0,hs⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (ho.inter isOpen_interior) sub
  obtain ⟨b,hb,hball⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hw0 rfl))
  have ok (z : baseDisk p q) (hz : ‖z.2‖ < b) : z ∈ U ∧ Safe M u z := by
    have hm := hs (show z ∈ V ×ˢ W from ⟨hv trivial,hball (by simpa [Metric.mem_ball] using hz)⟩)
    exact ⟨hm.1,interior_subset (s := {z | Safe M u z}) hm.2⟩
  exact ⟨⟨u,b,hb,fun x => (g x).1,vertical_at g h,
    hu.mono (fun z hz => (ok z hz).1),fun z hz => (ok z hz).2.1,
    fun z hz => (ok z hz).2.2.1,fun z hz => (ok z hz).2.2.2⟩⟩

end Construction

theorem framing : framingType := framing_of_tubes Construction.tube

end IndexGeometry.TOP08.Surgery.Framed
