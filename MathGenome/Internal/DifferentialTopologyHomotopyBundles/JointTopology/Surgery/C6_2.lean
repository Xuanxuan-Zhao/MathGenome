import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualMarkings
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualModelTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRelativeComparison

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualMarkings
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualModelTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRelativeComparison
/-! Reverse surgery and dual handles (TOP02-6.2).

The inverse replacement and the change of orientation are independent of
the trace presentation. Reflecting a quadratic gluing also reverses both
of its collars. To pass from this model to a given rounded trace, we use
the three marked comparison and realization statements as explicit premises.
-/

noncomputable section
namespace JointTopology.Surgery
open HandleData SurgeryData DualData QuadraticTransport SmoothManifolds OrientationData
  BoundaryOrientationData Topology Set
universe u

private def opposite {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {S : Manifold n a X} (o : Orientation S) : Orientation S :=
  ⟨fun x => -o.val x, by
    intro K c hc
    simpa only [Function.comp_def, Module.Ray.map_neg] using
      (o.property K c hc).comp (fun r => -r)⟩

private theorem oppPos {V : Type u} [AddCommGroup V] [Module ℝ V]
    {r : Module.Ray ℝ V} {x : V} (h : IsPositive r x) : IsPositive (-r) (-x) := by
  obtain ⟨hx,hr⟩ := h
  exact ⟨neg_ne_zero.mpr hx,(neg_rayOfNeZero ℝ x hx).symm.trans (congrArg Neg.neg hr)⟩

private theorem oppIff {V : Type u} [AddCommGroup V] [Module ℝ V]
    (r : Module.Ray ℝ V) (x : V) : IsPositive (-r) x ↔ IsPositive r (-x) :=
  ⟨fun h => by simpa only [neg_neg] using oppPos h,
   fun h => by simpa only [neg_neg] using oppPos h⟩

private theorem cast_neg {V : Type u} [AddCommGroup V] [Module ℝ V]
    {i j : ℕ} (h : i = j) (x : ⋀[ℝ]^i V) : castExterior h (-x) = -castExterior h x := by
  cases h
  rfl

private theorem wedge_neg {V W : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {n : ℕ}
    (L : W →ₗ[ℝ] V) (v : V) (η : ⋀[ℝ]^n W) :
    normalWedge L v (-η) = -normalWedge L v η := by
  simp only [normalWedge, map_neg, cast_neg]

private theorem oppWedge {V W : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {n : ℕ}
    (L : W →ₗ[ℝ] V) (v : V) (η : ⋀[ℝ]^n W)
    (r : Module.Ray ℝ (⋀[ℝ]^(n+1) V)) :
    IsPositive r (normalWedge L v (-η)) ↔ IsPositive (-r) (normalWedge L v η) := by
  rw [wedge_neg]
  exact (oppIff _ _).symm

private theorem oppFace {V W : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {n : ℕ}
    (L : W →ₗ[ℝ] V) (v : V) (s : Module.Ray ℝ (⋀[ℝ]^n W))
    (r : Module.Ray ℝ (⋀[ℝ]^(n+1) V))
    (h : ∀ η, IsPositive s η ↔ IsPositive r (normalWedge L v η)) :
    ∀ s' r', s' = -s → r' = -r →
      ∀ η, IsPositive s' η ↔ IsPositive r' (normalWedge L v η) := by
  rintro _ _ rfl rfl η
  exact (oppIff s η).trans ((h (-η)).trans (oppWedge L v η r))

private theorem oppEval {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {S : Manifold n a X} (o : Orientation S) (p : X) :
    (opposite o).val p = -o.val p := rfl

open SmoothManifolds.BoundaryData SmoothManifolds.AtlasData
open scoped SmoothManifolds.BoundaryConeData

private theorem oppBoundary {d : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {S : AtlasData.SmoothManifold (d+1) a X} {B : AtlasData.SmoothManifold d .euclidean (BoundaryData.intrinsicBoundary S)}
    {w : Orientation S} {i : Orientation B}
    (h : IsInducedOrientation w i) :
    IsInducedOrientation (opposite w) (opposite i) :=
  fun p D hd v hv => oppFace (n := d) D v (i.val p) (w.val p.val) (h p D hd v hv)
    _ _ (oppEval i p) (oppEval w p.val)

theorem reverseOrientation_conditional : orientationType.{u} := by
  intro d A B C w h
  obtain ⟨⟨i,hi,si⟩,j,hj,sj⟩ := h
  refine ⟨opposite w, fun _ => rfl, ⟨opposite j,⟨hj.1,oppBoundary hj.2⟩,?_⟩,
    opposite i,⟨hi.1,oppBoundary hi.2⟩,?_⟩
  · intro x
    exact (sj x).elim fun E hE => ⟨E,hE.1,hE.2.trans (neg_neg (j.val _)).symm⟩
  · exact si

variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}

theorem keep_mem (R : Replacement a M) (x : complement a) :
    R.keep x ∈ complement (exchanged R) := by
  rintro ⟨y,hy,e⟩
  obtain ⟨z,_,rfl⟩ := (R.meet x y).mp e.symm
  exact (not_lt_of_ge z.1.property.ge) hy

theorem keep_surj (R : Replacement a M) (y : complement (exchanged R)) :
    ∃ x, R.keep x = y.val := by
  obtain ⟨x|p,e⟩ := R.quotientMap.surjective y.val
  · exact ⟨x,e⟩
  change R.insert p = y.val at e
  have hp := p.2.property.eq_or_lt.resolve_right (fun h => y.property ⟨p,h,e⟩)
  let z : Rim k q := (⟨_,hp⟩,p.1)
  have hm : a.a (rim z) ∈ complement a := by
    rintro ⟨v,hv,ev⟩
    obtain rfl := a.emb.injective ev
    exact (not_lt_of_ge p.1.property.ge) hv
  exact ⟨⟨_,hm⟩, ((R.meet _ p).mpr ⟨z,rfl,rfl⟩).trans e⟩

private theorem restorePieces (R : Replacement a M) :
    ∃ j : complement (exchanged R) → L.X, IsEmbedding j ∧
      (∀ y, matchesAt (fun s f t => charts M.smooth s (Subtype.val ∘ f) t)
        (charts L.smooth) j y) ∧
      (∀ x, j ⟨R.keep x,keep_mem R x⟩ = x.val) ∧ range j = complement a ∧
      (∀ x y, j x = a.a y ↔ ∃ z : Rim q k,
        x.val = R.insert (rim z) ∧ y = rim z.swap) := by
  choose g hg using keep_surj R
  have he : R.keep ∘ g = Subtype.val := funext hg
  have hi : IsEmbedding g := R.kept.of_comp_iff.mp (by rw [he]; exact
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : complement (exchanged R) → M.X)))
  have hl (x : complement a) : g ⟨_,keep_mem R x⟩ = x := R.kept.injective (hg _)
  refine ⟨Subtype.val ∘ g,IsEmbedding.subtypeVal.comp hi,?_,fun x => congrArg Subtype.val (hl x),
    Subset.antisymm (range_subset_iff.mpr fun x => (g x).property) ?_,?_⟩
  · intro y n s f t _
    have h := R.keepSmooth _ n s (g ∘ f) t rfl
    rw [← Function.comp_assoc,he] at h
    exact h.symm
  · intro x hx
    exact ⟨_,congrArg Subtype.val (hl ⟨x,hx⟩)⟩
  · intro x y
    constructor
    · intro e
      have h : ‖y.2.val‖ = 1 := y.2.property.eq_or_lt.resolve_right
        (fun h => (g x).property ⟨y,h,e.symm⟩)
      let z : Rim q k := (⟨_,h⟩,y.1)
      exact ⟨z,(hg x).symm.trans ((R.meet _ _).mpr ⟨z.swap,e,rfl⟩),rfl⟩
    · rintro ⟨z,e,rfl⟩
      obtain ⟨w,hw,heq⟩ := (R.meet _ _).mp ((hg x).trans e)
      have eq : z = w.swap := Prod.ext (congrArg (fun v : Wall q k => v.1) heq)
        (Subtype.ext (congrArg (fun v => v.2.val) heq))
      rw [eq]
      exact hw

open Quadratic

set_option maxHeartbeats 600000 in
private theorem reverseSeam (a : Framing L k q) :
    ∃ w : ℝ, 0 < w ∧ ∃ j : Rim q k × Ioo (-w) w → L.X,
      openProduct (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))) (charts L.smooth) j ∧
      (∀ p, p.2.val = 0 → j p = a.a (rim p.1.swap)) ∧
      ∀ p, (j p ∈ complement a ↔ 0 ≤ p.2.val) ∧ (j p ∈ range a.a ↔ p.2.val ≤ 0) := by
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · have : IsEmpty (HandleData.Sphere 0) := ⟨fun x => by
      have e := x.property
      rw [Subsingleton.elim x.val 0,norm_zero] at e
      exact zero_ne_one e⟩
    exact ⟨1,zero_lt_one,isEmptyElim,⟨.of_isEmpty _,fun p => isEmptyElim p⟩,
      fun p => isEmptyElim p, fun p => isEmptyElim p⟩
  obtain ⟨B⟩ := band_exists a (show (0:ℝ) < 1 from zero_lt_one) hq
  let e : (Rim q k × Ioo (-B.width) B.width) ≃ₜ B.Strip :=
    (Homeomorph.prodComm _ _).prodCongr (Homeomorph.refl _)
  refine ⟨B.width,B.hw,B.signed ∘ e,⟨B.signed_open.comp e.isOpenEmbedding,?_⟩,
    fun p h => B.center (e p) h,fun p => ⟨B.signed_side (e p),?_⟩⟩
  · intro p n s g x hx
    refine Iff.trans ?_ (B.signed_matches (e p) n s (e ∘ g) x (congrArg e hx))
    change ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)) s g x ↔
      ambient (fun p => ((p.1.2.val,p.1.1.val),p.2.val)) s g x
    simp only [ambientPair]
    exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1,h.2⟩⟩
  · constructor
    · rintro ⟨v,hv⟩
      rw [← B.agree] at hv
      have h := B.full.1.injective hv
      have hn : ‖(B.wide (e p)).2.val‖ ≤ 1 := by rw [← h]; exact v.2.property
      rw [show ‖(B.wide (e p)).2.val‖ = _ from B.norm_expand (e p)] at hn
      by_contra! hp
      have lt := scale_strict B.hb (by simp : 0 < (1:ℝ) + 0) hp
      rw [scale_zero B.hb] at lt
      exact lt.not_ge hn
    · intro h
      rcases h.eq_or_lt with h|h
      · exact ⟨_,(B.center (e p) h).symm⟩
      · have hn := mt (B.signed_side (e p)).mp h.not_ge
        have hm : B.signed (e p) ∈ a.a '' {v | ‖v.2.val‖ < 1} := by simpa [complement] using hn
        obtain ⟨v,_,hv⟩ := hm
        exact ⟨v,hv⟩

theorem reverseReplacement_conditional : replacementType.{u} := by
  intro d k q L M a R
  obtain ⟨j,hj,hs,hl,hr,hm⟩ := restorePieces R
  obtain ⟨w,hw,i,hi,hc,hside⟩ := reverseSeam a
  have ht : IsQuotientMap (Sum.elim j a.a) := by
    have := L.smooth.topologicalManifold.hausdorff
    have := sphereCompact k
    have := diskCompact q
    have hc := hj.continuous.sumElim a.emb.continuous
    apply hc.isClosedMap.isQuotientMap hc
    intro x
    by_cases h : x ∈ a.a '' {p | ‖p.2.val‖ < 1}
    · obtain ⟨v,_,rfl⟩ := h
      exact ⟨.inr v,rfl⟩
    have hx : x ∈ range j := hr.symm ▸ (show x ∈ complement a from h)
    obtain ⟨y,rfl⟩ := hx
    exact ⟨.inl y,rfl⟩
  refine ⟨⟨j,a.a,hj,a.emb,hs,a.smooth,hm,ht,w,hw,i,hi,hc,?_⟩,rfl,
    fun x => ⟨keep_mem R x,hl x⟩⟩
  intro p
  rw [hr]
  exact hside p


open QuadraticData
variable {b : ℝ} {C : Cobordism L M}

private def flipBlock (z : block k q b) : block q k b :=
  ⟨z.val.swap,by
    obtain ⟨⟨hl,hr⟩,hs⟩ := z.property
    change f z.val.swap ∈ Icc (-1:ℝ) 1 ∧ r z.val.swap ≤ b
    rw [f_swap,r_swap]
    exact ⟨⟨neg_le_neg hr,neg_le.mp (by simpa using hl)⟩,hs⟩⟩

def blockExchange (k q : ℕ) (b : ℝ) : block k q b ≃ₜ block q k b where
  toFun := flipBlock
  invFun := flipBlock
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _

def timeExchange : Time ≃ₜ Time where
  toFun t := ⟨-t.val,neg_le_neg t.property.2,neg_le.mp (by simpa using t.property.1)⟩
  invFun t := ⟨-t.val,neg_le_neg t.property.2,neg_le.mp (by simpa using t.property.1)⟩
  left_inv t := Subtype.ext (neg_neg t.val)
  right_inv t := Subtype.ext (neg_neg t.val)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

/-- Reflect the block and the unchanged exterior cylinder simultaneously.
The old complement is used as parameter space on both sides. -/
theorem dualBlock (G : Gluing a b C) :
    let i := G.inside ∘ blockExchange q k b
    let j := fun p : complement a × Time => G.outside (p.1,timeExchange p.2)
    IsQuotientMap (Sum.elim i j) ∧
    (∀ z, matchesAt (ambient Subtype.val) (charts C.W.smooth) i z) ∧
    (∀ z, -G.height (i z) = f z.val) ∧ (∀ p, -G.height (j p) = p.2.val) ∧
    (∀ z p, i z = j p ↔ ∃ u : Rim q k,
      z.val = recover (dirs u,p.2.val,b) ∧
      G.replacement.keep p.1 = (exchanged G.replacement).a (rim u)) ∧
    (∀ p, ∃ z, z.val = bottom b p ∧
      i z = (turn C).incoming.map ((exchanged G.replacement).a p)) ∧
    (∀ p, ∃ z, z.val = (bottom b p).swap ∧ i z = (turn C).outgoing.map (a.a p)) := by
  intro i j
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · let e := (blockExchange q k b).sumCongr
      ((Homeomorph.refl (complement a)).prodCongr timeExchange)
    convert G.quotient.comp e.isQuotientMap using 1
    funext x
    cases x <;> rfl
  · intro z n s g x hx
    refine Iff.trans ?_ (G.innerSmooth _ n s (blockExchange q k b ∘ g) x rfl)
    change ambient (fun p => (p.val.1,p.val.2)) s g x ↔
      ambient (fun p => (p.val.2,p.val.1)) s g x
    rw [ambientPair,ambientPair,and_comm]
  · intro z
    rw [show G.height (i z) = f z.val.swap from G.onBlock _,f_swap,neg_neg]
  · intro p
    exact (congrArg Neg.neg (G.onCylinder (p.1,timeExchange p.2))).trans (neg_neg _)
  · intro z p
    change G.inside _ = G.outside _ ↔ _
    rw [G.meet]
    constructor
    · rintro ⟨u,hz,hp⟩
      refine ⟨u.swap,?_,(G.replacement.meet _ _).mpr ⟨u,hp,rfl⟩⟩
      change z.val.swap = recover (dirs u,-p.2.val,b) at hz
      simpa [recover,dirs] using congrArg Prod.swap hz
    · rintro ⟨u,hz,hp⟩
      obtain ⟨v,hv,he⟩ := (G.replacement.meet p.1 (rim u)).mp hp
      have e : u = v.swap := Prod.ext (congrArg (fun w : Wall q k => w.1) he)
        (Subtype.ext (congrArg (fun w => w.2.val) he))
      subst u
      refine ⟨v,?_,hv⟩
      change z.val.swap = recover (dirs v,-p.2.val,b)
      simp [hz,recover,dirs]
  · intro p
    obtain ⟨z,hz,he⟩ := G.high p
    exact ⟨flipBlock z, (congrArg Prod.swap hz).trans rfl,he⟩
  · intro p
    obtain ⟨z,hz,he⟩ := G.low p
    exact ⟨flipBlock z,congrArg Prod.swap hz,he⟩

section Reflection
open SmoothManifolds MorseData
open private indices from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_3

variable {n : ℕ} {α : ModelKind} {X : Type u} [TopologicalSpace X]
  {A : Manifold n α X} {h : X → ℝ} {x : X}

private theorem index_sum (H : ModelData.Euclidean n →L[ℝ] ModelData.Euclidean n →L[ℝ] ℝ)
    (hs : ∀ v w, H v w = H w v) (hn : IsNonsingular H) :
    negativeIndex (-H) + negativeIndex H = n := by
  let B : LinearMap.BilinForm ℝ (ModelData.Euclidean n) :=
    { toFun := fun v => (H v).toLinearMap
      map_add' := by intro v w; ext y; simp
      map_smul' := by intro r v; ext y; simp }
  let Q := B.toQuadraticMap
  have e (v) : Q v = H v v := rfl
  have hr : Q.radical = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    obtain ⟨hz,he⟩ := QuadraticMap.mem_radical_iff'.mp hv
    apply hn
    intro w
    have ht := he w
    rw [e] at hz
    simp only [e,map_add,add_apply] at ht
    rw [hs w v] at ht
    linarith
  have hn' := indices (-H) (-Q) (fun _ => rfl)
  rw [sigNeg_neg] at hn'
  have hq := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hr,hn',indices H Q e] at hq
  simpa [ModelData.Euclidean] using hq

private theorem reflectChart {c : ModelData.ModelChart n α X} {g : ModelData.Euclidean n → ℝ}
    (hg : IsCriticalChart A h x c g) : IsCriticalChart A (-h) x c (-g) := by
  obtain ⟨⟨hc,hx,U,ho,hm,hs,he⟩,hz⟩ := hg
  exact ⟨⟨hc,hx,U,ho,hm,hs.neg,he.mono fun y hy => congrArg Neg.neg hy⟩,
    by rw [fderiv_neg,hz,neg_zero]⟩

private theorem reflectCritical : IsCritical A (-h) x ↔ IsCritical A h x := by
  have push {g : X → ℝ} : IsCritical A g x → IsCritical A (-g) x := by
    rintro ⟨c,f,hf⟩
    exact ⟨c,-f,reflectChart hf⟩
  exact ⟨fun e => by simpa only [neg_neg] using push e, push⟩

private theorem reflectHessian {c : ModelData.ModelChart n α X} {g : ModelData.Euclidean n → ℝ}
    {H : ModelData.Euclidean n →L[ℝ] ModelData.Euclidean n →L[ℝ] ℝ}
    (hg : HasHessianIn A h x c g H) : HasHessianIn A (-h) x c (-g) (-H) := by
  refine ⟨reflectChart hg.1,?_⟩
  have e : fderiv ℝ (-g) = -fderiv ℝ g := funext fun _ => fderiv_neg
  rw [hg.2,chartHessian,chartHessian,e,fderiv_neg]

theorem reflectMorse (hm : IsMorse A h) : IsMorse A (-h) := by
  constructor
  · intro p
    obtain ⟨hc,hs⟩ := hm.1 p
    refine ⟨hc.neg,?_⟩
    intro c hC hp
    obtain ⟨U,ho,hx,g,hg,he⟩ := hs c hC hp
    exact ⟨U,ho,hx,-g,hg.neg,he.mono fun y hy => congrArg Neg.neg hy⟩
  · intro p hp
    obtain ⟨c,g,H,hH,hn⟩ := hm.2 p (reflectCritical.mp hp)
    refine ⟨c,-g,-H,reflectHessian hH,fun v hv => hn v (fun w => ?_)⟩
    simpa using hv w

theorem reflectIndex (hm : IsMorse A h) (hi : HasIndex A h x k) (hd : k + q = n) :
    HasIndex A (-h) x q := by
  obtain ⟨c,g,H,hg,hk⟩ := hi
  obtain ⟨c',g',_,⟨hg',rfl⟩,hn⟩ := hm.2 x ⟨c,g,hg.1⟩
  have hn' : IsNonsingular H := by
    rw [hg.2]
    exact (Hessian.change A h x c c' g g' hg' hg.1.1).2.2.2.mpr hn
  have he := index_sum H (Hessian.symmetric A h x c g H hg) hn'
  exact ⟨c,-g,-H,reflectHessian hg,by omega⟩

end Reflection

/-- The retained part has the same topology in the two closed levels. -/
def keptEquiv (R : Replacement a M) : complement a ≃ₜ complement (exchanged R) where
  toFun x := ⟨R.keep x,keep_mem R x⟩
  invFun y := (keep_surj R y).choose
  left_inv _ := R.kept.injective (keep_surj R _).choose_spec
  right_inv y := Subtype.ext (keep_surj R y).choose_spec
  continuous_toFun := R.kept.continuous.subtype_mk _
  continuous_invFun := R.kept.isInducing.continuous_iff.mpr
    (continuous_subtype_val.congr fun y => (keep_surj R y).choose_spec.symm)

theorem kept_symm (R : Replacement a M) (x : complement (exchanged R)) :
    R.keep ((keptEquiv R).symm x) = x.val := (keep_surj R x).choose_spec

private def outsideChange (R : Replacement a M) :
    (complement (exchanged R) × Time) ≃ₜ (complement a × Time) :=
  (keptEquiv R).symm.prodCongr timeExchange

private def sideChange (k q : ℕ) (w : ℝ) : Side q k w ≃ₜ Side k q w :=
  (Homeomorph.prodComm _ _).prodCongr (timeExchange.prodCongr (Homeomorph.refl _))

private def rimChange (k q : ℕ) (w : ℝ) :
    (Rim q k × Ico (0 : ℝ) w) ≃ₜ (Rim k q × Ico (0 : ℝ) w) :=
  (Homeomorph.prodComm _ _).prodCongr (Homeomorph.refl _)

private theorem ambient_neg {Y : Type u} {i : Y → ℝ} {n : ℕ}
    {s : Set (SmoothManifolds.ModelData.Euclidean n)} (g : s → Y) {x : s} :
    ambient (fun p => -i p) s g x ↔ ambient i s g x := by
  have neg {j : Y → ℝ} : ambient j s g x → ambient (fun p => -j p) s g x := by
    rintro ⟨U,ho,hx,F,hF,he⟩
    exact ⟨U,ho,hx,-F,hF.neg,he.mono fun _ h => congrArg Neg.neg h⟩
  exact ⟨fun h => by simpa only [neg_neg] using neg h,neg⟩

private theorem reflectOutside (G : Gluing a b C) :
    ∀ z, matchesAt (pair
      (fun s g x => charts M.smooth s (Subtype.val ∘ g) x) (ambient Subtype.val))
      (charts C.W.smooth) (G.outside ∘ outsideChange G.replacement) z := by
  intro z n s g x _
  let R := G.replacement
  let f := (keptEquiv R).symm ∘ Prod.fst ∘ g
  have hs := R.keepSmooth _ n s f x rfl
  have eq : R.keep ∘ f = Subtype.val ∘ Prod.fst ∘ g := funext fun y => kept_symm R _
  rw [eq] at hs
  refine Iff.trans ?_ (G.outerSmooth _ n s (outsideChange R ∘ g) x rfl)
  exact and_congr hs.symm (ambient_neg (i := fun p : Time => p.val) (Prod.snd ∘ g)).symm

private theorem reflectSeam (G : Gluing a b C) :
    openProduct (ambient (fun p => (dirs p.1,p.2.1.val,p.2.2.val)))
      (charts C.W.smooth) (G.seam ∘ sideChange k q G.width) := by
  let e := sideChange k q G.width
  refine ⟨G.smooth.1.comp e.isOpenEmbedding,?_⟩
  intro z n s g x _
  refine Iff.trans ?_ (G.smooth.2 _ n s (e ∘ g) x rfl)
  change ambient (fun p => ((p.1.1.val,p.1.2.val),p.2.1.val,p.2.2.val)) s g x ↔
    ambient (fun p => ((p.1.2.val,p.1.1.val),-p.2.1.val,p.2.2.val)) s g x
  simp only [ambientPair,ambient_neg]
  exact and_congr and_comm Iff.rfl

private theorem reflectCollar (G : Gluing a b C) :
    openProduct (ambient (fun p => (dirs p.1,p.2.val)))
      (fun s g x => charts M.smooth s (Subtype.val ∘ g) x)
      (keptEquiv G.replacement ∘ G.collar ∘ rimChange k q G.width) := by
  let e := rimChange k q G.width
  refine ⟨(keptEquiv G.replacement).isOpenEmbedding.comp
    (G.product.1.comp e.isOpenEmbedding),?_⟩
  intro z n s g x _
  refine Iff.trans ?_ ((G.product.2 _ n s (e ∘ g) x rfl).trans
    (G.replacement.keepSmooth _ n s (G.collar ∘ e ∘ g) x rfl))
  change ambient (fun p => ((p.1.1.val,p.1.2.val),p.2.val)) s g x ↔
    ambient (fun p => ((p.1.2.val,p.1.1.val),p.2.val)) s g x
  simp only [ambientPair]
  exact and_congr and_comm Iff.rfl

/-- The very same body, with the turned collars and negative height, is a
quadratic gluing for the exchanged framing. The exterior coordinate is
transported using the original inclusion of the retained complement. -/
theorem reverseGluing (G : Gluing a b C) :
    ∃ H : Gluing (exchanged G.replacement) b (turn C),
      Restores G.replacement H.replacement ∧ H.height = -G.height ∧
      H.inside = G.inside ∘ blockExchange q k b ∧
      ∀ x t, H.outside (keptEquiv G.replacement x,t) = G.outside (x,timeExchange t) := by
  let R := G.replacement
  obtain ⟨S,hs⟩ := reverseReplacement_conditional R
  obtain ⟨hq,hi,hb,ht,hm,hl,hh⟩ := dualBlock G
  let e := keptEquiv R
  let j := outsideChange R
  let s := sideChange k q G.width
  let c := rimChange k q G.width
  let ends : Collared (turn C) := ⟨G.ends.right,G.ends.left⟩
  refine ⟨{
    replacement := S
    inside := G.inside ∘ blockExchange q k b
    outside := G.outside ∘ j
    innerEmb := G.innerEmb.comp (blockExchange q k b).isEmbedding
    outerEmb := G.outerEmb.comp j.isEmbedding
    innerSmooth := hi
    outerSmooth := reflectOutside G
    quotient := ?_
    meet := ?_
    width := G.width
    small := G.small
    seam := G.seam ∘ s
    smooth := reflectSeam G
    minus := ?_
    collar := e ∘ G.collar ∘ c
    product := reflectCollar G
    plus := ?_
    low := hl
    high := ?_
    left := ?_
    right := ?_
    ends := ends
    height := -G.height
    onBlock := hb
    onCylinder := fun p => ht (e.symm p.1,p.2)
    incoming := ?_
    outgoing := ?_
    morse := reflectMorse G.morse
    critical := ?_
  },hs,rfl,rfl,?_⟩
  · let E := (Homeomorph.refl (block q k b)).sumCongr
      (e.symm.prodCongr (Homeomorph.refl Time))
    have h : Sum.elim (G.inside ∘ blockExchange q k b) (G.outside ∘ j) =
        Sum.elim (G.inside ∘ blockExchange q k b)
          (fun p : complement a × Time => G.outside (p.1,timeExchange p.2)) ∘ E := by
      funext y
      cases y <;> rfl
    exact h.symm ▸ hq.comp E.isQuotientMap
  · intro z p
    have h := hm z (e.symm p.1,p.2)
    dsimp only at h
    rw [show G.replacement.keep (e.symm p.1) = p.1.val from kept_symm R _] at h
    exact h
  · intro p h
    obtain ⟨z,hz,he⟩ := G.minus (s p) h
    refine ⟨blockExchange k q b z,hz,?_⟩
    change z.val = recover (dirs p.1.swap,-p.2.1.val,b+p.2.2.val) at he
    change z.val.swap = _
    simp [he,recover,dirs]
  · intro p h
    let y := G.collar (p.1.swap,⟨p.2.2.val,h,p.2.2.property.2⟩)
    change G.seam (s p) = G.outside (e.symm (e y),timeExchange p.2.1)
    rw [e.symm_apply_apply]
    exact G.plus (s p) h
  · rw [hs.1]
    exact hh
  · intro x
    have he : timeExchange ⟨-1,le_rfl,by norm_num⟩ = ⟨1,by norm_num,le_rfl⟩ :=
      Subtype.ext (neg_neg _)
    change G.outside (e.symm x,timeExchange _) = C.outgoing.map x.val
    rw [he,G.right,show G.replacement.keep (e.symm x) = x.val from kept_symm R x]
  · intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    change G.outside (e.symm (e y),timeExchange _) = C.incoming.map (S.keep (e y))
    rw [e.symm_apply_apply,show S.keep (e y) = y.val from (hs.2 y).choose_spec]
    exact G.left y
  · intro p
    change -G.height (G.ends.right.j p) = _
    rw [G.outgoing]
    ring
  · intro p
    change -G.height (G.ends.left.j p) = _
    rw [G.incoming]
    ring
  · obtain ⟨z,hz,hidx,hu⟩ := G.critical
    exact ⟨blockExchange k q b z,congrArg Prod.swap hz,
      reflectIndex G.morse hidx a.dim,fun x => reflectCritical.trans (hu x)⟩
  · intro x t
    change G.outside (e.symm (e x),timeExchange t) = _
    rw [e.symm_apply_apply]

/-- At a cap the transverse vector space is zero, so increasing its
allowed radius does not enlarge the attaching region. -/
private theorem capBand (a : Framing L k 0) (hb : 0 < b) :
    Nonempty (Quadratic.Band a b) := by
  let R := max 1 (Quadratic.scale b (b/2)) + 1
  have hR : 1 < R := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hr : Quadratic.scale b (b/2) < R := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  let e : RimData.Wide k 0 R ≃ₜ Wall k 0 := {
    toFun := fun p => (p.1,⟨p.2.val,by rw [Subsingleton.elim p.2.val 0,norm_zero]; norm_num⟩)
    invFun := RimData.includeWall hR
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by
      refine continuous_fst.prodMk ?_
      apply IsInducing.subtypeVal.continuous_iff.mpr
      change Continuous (fun p : RimData.Wide k 0 R => p.2.val)
      exact continuous_subtype_val.comp continuous_snd
    continuous_invFun := by
      refine continuous_fst.prodMk ?_
      apply IsInducing.subtypeVal.continuous_iff.mpr
      change Continuous (fun p : Wall k 0 => p.2.val)
      exact continuous_subtype_val.comp continuous_snd }
  refine ⟨⟨hb,b/2,by linarith,by linarith,R,hR,hr,a.a ∘ e,⟨a.emb.comp e.isEmbedding,?_⟩,
    fun _ => rfl⟩⟩
  intro p n s g x _
  exact a.smooth _ n s (e ∘ g) x rfl

/-- All handle dimensions, including births and caps. -/
theorem gluingAllIndices (a : Framing L k q) (hb : 0 < b) :
    ∃ (M : Closed.{u} d) (C : Cobordism L M), Nonempty (Gluing a b C) := by
  have h : Nonempty (Quadratic.Band a b) := by
    rcases Nat.eq_zero_or_pos q with rfl|hq
    · exact capBand a hb
    · exact band_exists a hb hq
  obtain ⟨B⟩ := h
  exact B.realize

section Transfer
variable {n : ℕ} {W Y Z : Body.{u} n} {foot : Wall k q → W.X}

/-- Transport a rounded attachment along a smooth change of the entire target.
In particular, transport the actual rounding chart, including its support. -/
theorem moveAttachment (A : Attachment W Y foot) (e : Y.X ≃ₜ Z.X)
    (hs : ∀ y, matchesAt (charts Y.smooth) (charts Z.smooth) e y) :
    ∃ B : Attachment W Z foot, B.old = e ∘ A.old ∧ B.block = e ∘ A.block ∧
      ∀ y, e y ∈ B.rounding.zone ↔ y ∈ A.rounding.zone := by
  let P : Pushout W Z foot := {
    old := e ∘ A.old
    block := e ∘ A.block
    oldEmb := e.isEmbedding.comp A.oldEmb
    blockEmb := e.isEmbedding.comp A.blockEmb
    meet := fun x p => e.injective.eq_iff.trans (A.meet x p)
    quotientMap := by
      rw [show Sum.elim (e ∘ A.old) (e ∘ A.block) = e ∘ Sum.elim A.old A.block by
        funext v; cases v <;> rfl]
      exact e.isQuotientMap.comp A.quotientMap }
  let R := A.rounding
  let T : Rounding P := {
    radius := R.radius
    support := R.support
    pos := R.pos
    small := R.small
    graph := R.graph
    smooth := R.smooth
    domain := R.domain
    shape := R.shape
    change := R.change
    fixed := R.fixed
    chart := e ∘ R.chart
    product := ⟨e.isOpenEmbedding.comp R.product.1,fun p n s g x hx =>
      (R.product.2 p n s g x hx).trans (hs _ n s (R.chart ∘ g) x rfl)⟩
    left := R.left
    right := R.right
    leftProduct := R.leftProduct
    rightProduct := R.rightProduct
    leftFace := R.leftFace
    rightWall := R.rightWall
    rightFree := R.rightFree
    center := R.center
    oldChart := fun p => congrArg e (R.oldChart p)
    blockChart := fun p => congrArg e (R.blockChart p) }
  have zone (y : Y.X) : e y ∈ T.zone ↔ y ∈ R.zone := by
    constructor
    · rintro ⟨p,hp,he⟩
      exact ⟨p,hp,e.injective he⟩
    · rintro ⟨p,hp,he⟩
      exact ⟨p,hp,congrArg e he⟩
  refine ⟨⟨P,A.foot,T,?_,?_,?_⟩,rfl,rfl,zone⟩
  · intro p h h' n s g x hx
    exact (A.original p (mt (zone _).mpr h) h' n s g x hx).trans (hs _ n s (A.old ∘ g) x rfl)
  · intro p h h' n s g x hx
    exact (A.added p (mt (zone _).mpr h) h' n s g x hx).trans (hs _ n s (A.block ∘ g) x rfl)
  · intro p h
    obtain ⟨U,r,ho,hp,hr,hu,j,l,i,hj,hl,hi,hb,hg⟩ := A.glue p (mt (zone _).mpr h)
    refine ⟨U,r,ho,hp,hr,hu,e ∘ j,l,i,⟨e.isOpenEmbedding.comp hj.1,?_⟩,hl,hi,hb,?_⟩
    · intro v n s g x hx
      exact (hj.2 v n s g x hx).trans (hs _ n s (j ∘ g) x rfl)
    · intro v t ht
      exact ⟨congrArg e (hg v t ht).1,fun s h => congrArg e ((hg v t ht).2 s h)⟩

end Transfer

/-- Pull the entire marked presentation across a comparison of bodies.
The collars can be chosen afresh. Neither of the marking functions of the
replacement changes, even on the rounded part of the seam. -/
theorem traceAcross {D : Cobordism L M} (T : Trace a C) (c : Collared D)
    (e : C.W.X ≃ₜ D.W.X) (sm : ∀ x, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x)
    (left : ∀ x, e (C.incoming.map x) = D.incoming.map x)
    (right : ∀ y, e (C.outgoing.map y) = D.outgoing.map y) :
    ∃ U : Trace a D, U.step.endMap = T.step.endMap ∧
      U.step.glue.block = e ∘ T.step.glue.block ∧
      (∀ x, e x ∈ U.step.glue.rounding.zone ↔ x ∈ T.step.glue.rounding.zone) := by
  obtain ⟨A,ha,hb,hz⟩ := moveAttachment (Z := D.W) T.step.glue e sm
  have ho (x) : D.outgoing.map (T.step.endMap.keep x) = A.old (T.top.map x.val) := by
    rw [← right,T.step.oldEnd,ha]
    rfl
  have hn (p) : D.outgoing.map (T.step.endMap.insert p) = A.block (free p) := by
    rw [← right,T.step.newEnd,hb]
    rfl
  refine ⟨⟨c,T.cylinder,T.parametrization,T.product,T.top,T.level,
    ⟨A,T.step.endMap,ho,hn⟩,?_⟩,rfl,hb,hz⟩
  intro x
  change A.old _ = _
  rw [ha,Function.comp_apply,T.bottom,left]

/-- Present the reflected model using the original trace's outgoing framing.
The comparison fixes each marked end, so it also transports the reverse
presentation with its complement and reinserted face unchanged. -/
theorem dualTrace_conditional
    (markings : markingsType.{u})
    (modelTrace : ModelTrace.modelTraceType.{u})
    (comparison : RelativeTrace.comparisonType.{u}) : dualType.{u} := by
  intro d k q L M a C T
  obtain ⟨N, D, ⟨G⟩⟩ := gluingAllIndices a (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨H, hrestore, _⟩ := reverseGluing G
  obtain ⟨V, hvKeep, hvInsert⟩ := modelTrace G
  obtain ⟨U, huKeep, huInsert⟩ := modelTrace H
  have hu : Restores G.replacement U.step.endMap := by
    unfold Restores
    rw [huInsert, huKeep]
    exact hrestore
  obtain ⟨E, V', U', hvKeep', hvInsert', hu'⟩ :=
    markings G.replacement V hvKeep hvInsert U hu T.step.endMap
  obtain ⟨e, he, hin, hout⟩ := comparison V' T hvKeep' hvInsert'
  -- Turning the two cobordisms keeps the smooth bodies and exchanges the ends.
  let collars : Collared (turn C) := ⟨T.collars.right, T.collars.left⟩
  obtain ⟨W, hw, _⟩ := traceAcross U' collars e he hout hin
  exact ⟨W, by rw [hw]; exact hu'⟩

end JointTopology.Surgery

universe v8_closure_60a59e991dd24183_u0
theorem _root_.«JointTopology».«Surgery».«dualTrace» : _root_.«JointTopology».«DualData».«dualType».{v8_closure_60a59e991dd24183_u0} :=
  @_root_.«JointTopology».«Surgery».«dualTrace_conditional».{v8_closure_60a59e991dd24183_u0} (@_root_.«JointTopology».«DualData».«markings».{v8_closure_60a59e991dd24183_u0}) (@_root_.«JointTopology».«Surgery».«ModelTrace».«modelTrace».{v8_closure_60a59e991dd24183_u0}) (@_root_.«JointTopology».«RelativeTrace».«comparison».{v8_closure_60a59e991dd24183_u0})
theorem _root_.«JointTopology».«Surgery».«reverseOrientation» : _root_.«JointTopology».«DualData».«orientationType».{v8_closure_60a59e991dd24183_u0} :=
  @_root_.«JointTopology».«Surgery».«reverseOrientation_conditional».{v8_closure_60a59e991dd24183_u0}
theorem _root_.«JointTopology».«Surgery».«reverseReplacement» : _root_.«JointTopology».«DualData».«replacementType».{v8_closure_60a59e991dd24183_u0} :=
  @_root_.«JointTopology».«Surgery».«reverseReplacement_conditional».{v8_closure_60a59e991dd24183_u0}
