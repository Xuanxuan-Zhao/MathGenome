import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRimSmoothing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualSharpCollars
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare

noncomputable section
namespace JointTopology.RelativeTrace.Graph
open HandleData SurgeryData Topology Set Filter SmoothManifolds SmoothManifolds.ModelData
open CollarComparison
universe u v
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {C D : Cobordism L M}
variable {T : Trace a C} {Z : Trace a D}

def correctedForward (A : Sharp.Alignment T Z) (K J : M.X ≃ₜ M.X) : M.X ≃ₜ M.X :=
  (K.symm.trans (A.motion.path 1)).trans J

theorem correctedForward_act (A : Sharp.Alignment T Z) (K J : M.X ≃ₜ M.X) (x : M.X) :
    correctedForward A K J (K x) = J (A.motion.path 1 x) := by
  simp [correctedForward]

theorem correctedCoordinates (A : Sharp.Alignment T Z) (K J : M.X ≃ₜ M.X)
    (F : D.W.X ≃ₜ D.W.X)
    (sm : ∀ x, matchesAt (charts D.W.smooth) (charts D.W.smooth) F x)
    (fix : ∀ x, F (D.incoming.map x) = D.incoming.map x)
    (act : ∀ x, F (D.outgoing.map x) = D.outgoing.map ((correctedForward A K J).symm x)) :
    ∃ H : Coordinates T Z, Compatible H K J A.r := by
  let H : Coordinates T Z :=
    ⟨A.cylinder,A.handle,A.face,F,A.cylinderSmooth,A.handleSmooth,sm,
      A.boundary_iff,A.free_iff,A.attach,A.wall_eq,A.center⟩
  have e (x y : M.X) (h : A.motion.path 1 x = y) :
      F (D.outgoing.map (J y)) = D.outgoing.map (K x) := by
    rw [act, ← h, ← correctedForward_act A K J x, Homeomorph.symm_apply_apply]
  refine ⟨H,A.bottom,fix,?_,?_,A.left,A.right⟩
  · intro x
    obtain ⟨y,h,b⟩ := A.oldEnd x
    exact ⟨y,h,e _ _ b⟩
  · intro x
    obtain ⟨y,h,b⟩ := A.newEnd x
    exact ⟨y,h,e _ _ b⟩

private theorem out_inj (Z : Trace a D) : Function.Injective D.outgoing.map := by
  intro x y h
  have b := Z.collars.right
  exact congrArg Prod.fst (b.product.1.injective
    ((b.base x).trans (h.trans (b.base y).symm)))

/-- Data on the sharp boundary used for local comparison, before any
smoothness is asserted across its separator. -/
structure EdgeParam (T : Trace a C) where
  j : Edge k q T.step.glue.rounding.radius → M.X
  emb : IsOpenEmbedding j
  eqn : ∀ p, C.outgoing.map (j p) = edge T.step.glue.rounding p
  center : ∀ p, p.2.val = 0 → j p = T.step.endMap.insert (rim p.1.swap)
  sides : ∀ p, (j p ∈ range T.step.endMap.keep ↔ 0 ≤ p.2.val) ∧
        (j p ∈ range T.step.endMap.insert ↔ p.2.val ≤ 0)

theorem motion_edge (A : Sharp.Alignment T Z) (U : EdgeParam T) (V : EdgeParam Z)
    (p : Edge k q T.step.glue.rounding.radius)
    (b : Edge k q Z.step.glue.rounding.radius)
    (hz : p.1 = b.1) (hw : p.2.val = b.2.val) (hr : |p.2.val| < A.r) :
    A.motion.path 1 (U.j p) = V.j b := by
  let R := T.step.glue.rounding
  let S := Z.step.glue.rounding
  let v := sharp R p.2.val (abs_lt.mpr p.2.property)
  let w := sharp S b.2.val (abs_lt.mpr b.2.property)
  have e : v.val = w.val := congrArg (fun t : ℝ => slice t (-|t|)) hw
  have small : v.val ∈ square A.r := (squareIff _ _ _).mpr (by
    rw [abs_neg,abs_abs]; linarith)
  apply out_inj Z
  rw [V.eqn]
  rcases v.property.2 with h|h
  · let l : leftHalf R.radius := ⟨v.val,v.property.1,h⟩
    let m : leftHalf S.radius := ⟨w.val,w.property.1,by rw [← e]; exact h⟩
    have sign : 0 ≤ p.2.val := by
      change 0 ≤ (-|p.2.val| + p.2.val)/2 at h
      linarith [abs_nonneg p.2.val]
    obtain ⟨x,hx⟩ := (U.sides p).1.mpr sign
    obtain ⟨y,hy,hy'⟩ := A.oldEnd x
    have eq : T.top.map x.val = R.left (p.1,l) := by
      apply T.step.glue.oldEmb.injective
      rw [← T.step.oldEnd,hx,U.eqn,R.oldChart]
      rfl
    rw [← hx,hy',Z.step.oldEnd,← hy,eq,A.left _ l m e small,hz,S.oldChart]
    rfl
  · have sign : p.2.val ≤ 0 := by
      change 0 ≤ (-|p.2.val| - p.2.val)/2 at h
      linarith [abs_nonneg p.2.val]
    have neg : v.val.1 ≤ 0 := by
      change (-|p.2.val| + p.2.val)/2 ≤ 0
      linarith [abs_nonneg p.2.val]
    let l : quadrant R.radius := ⟨v.val,v.property.1,neg,h⟩
    let m : quadrant S.radius := ⟨w.val,w.property.1,by rw [← e]; exact ⟨neg,h⟩⟩
    obtain ⟨x,hx⟩ := (U.sides p).2.mpr sign
    obtain ⟨y,hy,hy'⟩ := A.newEnd x
    have eq : free x = R.right (p.1,l) := by
      apply T.step.glue.blockEmb.injective
      rw [← T.step.newEnd,hx,U.eqn,R.blockChart]
      rfl
    rw [← hx,hy',Z.step.newEnd,← hy,eq,A.right _ l m e small,hz,S.blockChart]
    rfl

private theorem pieces_closed (R : Replacement a M) :
    IsClosed (range R.keep) ∧ IsClosed (range R.insert) := by
  let : T2Space M.X := M.smooth.topologicalManifold.hausdorff
  have hc (n : ℕ) : CompactSpace (HandleData.Sphere n) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V n) 1
  let := hc k
  let := hc q
  let f := fun z : Rim k q => R.insert (rim z.swap)
  have cl : IsClosed (range f) := (isCompact_range
    (R.inserted.continuous.comp (show Continuous (fun z : Rim k q => rim z.swap) by
      unfold rim; fun_prop))).isClosed
  have e : R.insert ⁻¹' range R.keep = R.insert ⁻¹' range f := by
    ext y
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨z,_,rfl⟩ := (R.meet x y).mp h
      exact ⟨z,rfl⟩
    · rintro ⟨z,h⟩
      have hm : a.a (rim z) ∈ complement a := by
        rintro ⟨w,hw,he⟩
        have eq := a.emb.injective he
        subst w
        exact (ne_of_lt (show ‖z.2.val‖ < 1 from hw)) z.2.property
      exact ⟨⟨_,hm⟩, ((R.meet _ _).mpr ⟨z,rfl,rfl⟩).trans h⟩
  have aux (s : Set M.X) (h : IsClosed (R.keep ⁻¹' s)) (g : IsClosed (R.insert ⁻¹' s)) :
      IsClosed s := by
    rw [← R.quotientMap.isClosed_preimage, isClosed_sum_iff]
    exact ⟨h,g⟩
  constructor
  · apply aux
    · simp
    · rw [e]; exact cl.preimage R.inserted.continuous
  · apply aux
    · have he : R.keep ⁻¹' range R.insert = R.keep ⁻¹' range f := by
        ext x
        constructor
        · rintro ⟨y,h⟩
          obtain ⟨z,_,rfl⟩ := (R.meet x y).mp h.symm
          exact ⟨z,h⟩
        · rintro ⟨z,h⟩
          exact ⟨_,h⟩
      rw [he]; exact cl.preimage R.kept.continuous
    · simp

private theorem local_transfer {X : Type v} (j : X → M.X) (F : M.X ≃ₜ M.X)
    (x : M.X) (hj : range j ∈ 𝓝 x)
    (h : ∀ m (s : Set (ModelData.Euclidean m)) (p : s → X) (y : s),
      charts M.smooth s (j ∘ p) y ↔ charts M.smooth s (F ∘ j ∘ p) y) :
    matchesAt (charts M.smooth) (charts M.smooth) F x := by
  classical
  obtain ⟨z,hz⟩ := mem_of_mem_nhds hj
  let : Nonempty X := ⟨z⟩
  intro m s f y hy
  have aux (c : ContinuousAt f y) :
      charts M.smooth s f y ↔ charts M.smooth s (F ∘ f) y := by
    let p := Function.invFun j ∘ f
    have e : j ∘ p =ᶠ[𝓝 y] f := by
      filter_upwards [c (show range j ∈ 𝓝 (f y) by rwa [hy])] with t ht
      exact Function.invFun_eq ht
    exact ⟨fun a => charts_congr ((h m s p y).mp (charts_congr a e.symm)) (e.fun_comp F),
      fun a => charts_congr ((h m s p y).mpr (charts_congr a (e.fun_comp F).symm)) e⟩
  constructor
  · exact fun a => (aux a.1).mp a
  · intro a
    have c := F.symm.continuous.continuousAt.comp a.1
    simp only [Function.comp_def,Homeomorph.symm_apply_apply] at c
    exact (aux c).mpr a

def EdgeParam.regular (U : EdgeParam T) (K : M.X ≃ₜ M.X) : Prop :=
  openProduct (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
    (charts M.smooth) (K ∘ U.j)

theorem smooth_at_separator (A : Sharp.Alignment T Z) (U : EdgeParam T) (V : EdgeParam Z)
    (K J : M.X ≃ₜ M.X) (hu : U.regular K) (hv : V.regular J) (z : Rim k q) :
    matchesAt (charts M.smooth) (charts M.smooth) (correctedForward A K J)
      (K (T.step.endMap.insert (rim z.swap))) := by
  let R := T.step.glue.rounding
  let S := Z.step.glue.rounding
  let W : Set (Edge k q R.radius) := {p | |p.2.val| < min A.r S.radius}
  have op : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  let i : W → Edge k q R.radius := Subtype.val
  let l : W → Edge k q S.radius := fun p =>
    (p.val.1,⟨p.val.2.val, abs_lt.mp (lt_of_lt_of_le p.property (min_le_right _ _))⟩)
  have eq : correctedForward A K J ∘ (K ∘ U.j) ∘ i = (J ∘ V.j) ∘ l := by
    funext p
    exact (correctedForward_act A K J _).trans (congrArg J
      (motion_edge A U V (i p) (l p) rfl rfl (lt_of_lt_of_le p.property (min_le_left _ _))))
  apply local_transfer ((K ∘ U.j) ∘ i)
  · have o : IsOpen (range ((K ∘ U.j) ∘ i)) := by
      rw [range_comp,show range i = W from Subtype.range_val]
      exact hu.1.isOpenMap W op
    apply o.mem_nhds
    let p : Edge k q R.radius := (z,⟨0,abs_lt.mp (by rw [abs_zero]; exact R.pos.trans R.small)⟩)
    have hp : p ∈ W := by
      change |(0:ℝ)| < _
      rw [abs_zero]
      exact lt_min A.pos (S.pos.trans S.small)
    exact ⟨⟨p,hp⟩,congrArg K (U.center p rfl)⟩
  · intro m s p y
    rw [← Function.comp_assoc (correctedForward A K J),eq]
    exact (hu.2 _ m s (i ∘ p) y rfl).symm.trans (hv.2 _ m s (l ∘ p) y rfl)

def smoothPieces (T : Trace a C) (K : M.X ≃ₜ M.X) : Prop :=
  (∀ x, matchesAt (fun s f t => charts L.smooth s (Subtype.val ∘ f) t)
      (charts M.smooth) (K ∘ T.step.endMap.keep) x) ∧
    ∀ x, matchesAt (wallPlots q k) (charts M.smooth) (K ∘ T.step.endMap.insert) x

private theorem side_transfer {X : Type v} {P : Plots X} (A : Sharp.Alignment T Z)
    (K J : M.X ≃ₜ M.X) (f g : X → M.X) (e : f = g)
    (side : range f = range T.step.endMap.keep ∨ range f = range T.step.endMap.insert)
    (pres : ∀ x, A.motion.path 1 x ∈ range f ↔ x ∈ range f)
    (sf : ∀ x, matchesAt P (charts M.smooth) f x)
    (sk : ∀ x, matchesAt P (charts M.smooth) (K ∘ f) x)
    (sj : ∀ x, matchesAt P (charts M.smooth) (J ∘ g) x)
    (x : M.X) (hx : range f ∈ 𝓝 x) :
    matchesAt (charts M.smooth) (charts M.smooth) (correctedForward A K J) (K x) := by
  subst g
  apply local_transfer (K ∘ f)
  · rw [range_comp]
    exact K.isOpenMap.image_mem_nhds hx
  intro m s p y
  choose b hb using fun t : s => (pres (f (p t))).mpr (mem_range_self (p t))
  have hi : (fun t : s => A.motion.path 1 ((f ∘ p) t)) = f ∘ b := funext fun t => (hb t).symm
  have ht : ambient id s (fun _ => (1:ℝ)) y :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 1,contDiffOn_const,EventuallyEq.rfl⟩
  have h := A.motion.plots _ side (f ∘ p) (fun _ => mem_range_self _) _ y ht
  rw [hi] at h
  have eq : correctedForward A K J ∘ (K ∘ f) ∘ p = (J ∘ f) ∘ b :=
    funext fun t => (correctedForward_act A K J _).trans (congrArg J (hb t).symm)
  rw [eq]
  exact (sk _ m s p y rfl).symm.trans ((sf _ m s p y rfl).trans
    (h.trans ((sf _ m s b y rfl).symm.trans (sj _ m s b y rfl))))
/-- Smoothness of the corrected endpoint uses the product on the separator
and only the two individual plot equivalences elsewhere. -/
theorem corrected_smooth (A : Sharp.Alignment T Z)
    (hk : T.step.endMap.keep = Z.step.endMap.keep)
    (hi : T.step.endMap.insert = Z.step.endMap.insert)
    (U : EdgeParam T) (V : EdgeParam Z) (K J : M.X ≃ₜ M.X)
    (hu : U.regular K) (hv : V.regular J)
    (pk : smoothPieces T K) (pj : smoothPieces Z J) (y : M.X) :
    matchesAt (charts M.smooth) (charts M.smooth) (correctedForward A K J) y := by
  obtain ⟨x,rfl⟩ := K.surjective y
  have cover (t : M.X) : t ∈ range T.step.endMap.keep ∨ t ∈ range T.step.endMap.insert := by
    obtain ⟨b,rfl⟩ := T.step.endMap.quotientMap.surjective t
    cases b with
    | inl w => exact Or.inl ⟨w,rfl⟩
    | inr w => exact Or.inr ⟨w,rfl⟩
  obtain ⟨ck,ci⟩ := pieces_closed T.step.endMap
  by_cases h : x ∈ range T.step.endMap.keep
  · by_cases g : x ∈ range T.step.endMap.insert
    · obtain ⟨b,rfl⟩ := g
      obtain ⟨w,hw⟩ := h
      obtain ⟨z,_,rfl⟩ := (T.step.endMap.meet w b).mp hw
      exact smooth_at_separator A U V K J hu hv z
    · apply side_transfer A K J _ _ hk (Or.inl rfl) (A.motion.keep 1)
        T.step.endMap.keepSmooth pk.1 pj.1
      exact mem_of_superset (ci.isOpen_compl.mem_nhds g) fun t ht => (cover t).resolve_right ht
  · apply side_transfer A K J _ _ hi (Or.inr rfl) (A.motion.insert 1)
      T.step.endMap.insertSmooth pk.2 pj.2
    exact mem_of_superset (ck.isOpen_compl.mem_nhds h) fun t ht => (cover t).resolve_left ht

def EndIsotopy.inverse (I : EndIsotopy M) : EndIsotopy M where
  path t := (I.path t).symm
  start x := (I.path 0).symm_apply_eq.mpr (I.start x).symm
  cont := I.back
  back := I.cont
  plots t p x ht := by
    have h := I.plots t (fun y => (I.path (t y)).symm (p y)) x ht
    simp only [Homeomorph.apply_symm_apply] at h
    exact h.symm

def EndIsotopy.compose (I B : EndIsotopy M) : EndIsotopy M where
  path t := (B.path t).trans (I.path t)
  start x := by simp [B.start,I.start]
  cont := I.cont.comp (continuous_fst.prodMk B.cont)
  back := B.back.comp (continuous_fst.prodMk I.back)
  plots t p x ht := (B.plots t p x ht).trans (I.plots t _ x ht)

theorem EndIsotopy.smooth (I : EndIsotopy M) (t : ℝ) (x : M.X) :
    matchesAt (charts M.smooth) (charts M.smooth) (I.path t) x := by
  intro m s p y _
  exact I.plots (fun _ => t) p y ⟨univ,isOpen_univ,mem_univ _,fun _ => t,
    contDiffOn_const,EventuallyEq.rfl⟩

namespace Piecewise
variable {R S : Replacement a M}

def transport (B : Sharp.Motion S) (hk : R.keep = S.keep) (hi : R.insert = S.insert) :
    Sharp.Motion R where
  path := B.path
  start := B.start
  cont := B.cont
  back := B.back
  keep := by rw [hk]; exact B.keep
  insert := by rw [hi]; exact B.insert
  fixed := by rw [hi]; exact B.fixed
  plots := by rw [hk,hi]; exact B.plots

theorem preserves (B : Sharp.Motion R) (U : Set M.X)
    (h : U = range R.keep ∨ U = range R.insert) (t : ℝ) (x : M.X) :
    B.path t x ∈ U ↔ x ∈ U := by
  rcases h with rfl|rfl
  · exact B.keep _ _
  · exact B.insert _ _

theorem inverse_preserves (B : Sharp.Motion R) (U : Set M.X)
    (h : U = range R.keep ∨ U = range R.insert) (t : ℝ) (x : M.X) :
    (B.path t).symm x ∈ U ↔ x ∈ U := by
  rw [← preserves B U h t ((B.path t).symm x),Homeomorph.apply_symm_apply]

def inverse (B : Sharp.Motion R) : Sharp.Motion R where
  path t := (B.path t).symm
  start x := (B.path 0).symm_apply_eq.mpr (B.start x).symm
  cont := B.back
  back := B.cont
  keep := inverse_preserves B _ (Or.inl rfl)
  insert := inverse_preserves B _ (Or.inr rfl)
  fixed t z := (B.path t).symm_apply_eq.mpr (B.fixed t z).symm
  plots U h _ _ p hp t x ht := by
    have g := B.plots U h (fun y => (B.path (t y)).symm (p y))
      (fun y => (inverse_preserves B U h _ _).mpr (hp y)) t x ht
    simp only [Homeomorph.apply_symm_apply] at g
    exact g.symm

def compose (I B : Sharp.Motion R) : Sharp.Motion R where
  path t := (B.path t).trans (I.path t)
  start x := by simp [B.start,I.start]
  cont := I.cont.comp (continuous_fst.prodMk B.cont)
  back := B.back.comp (continuous_fst.prodMk I.back)
  keep t x := (I.keep t _).trans (B.keep t x)
  insert t x := (I.insert t _).trans (B.insert t x)
  fixed t z := by simp [B.fixed,I.fixed]
  plots U h _ _ p hp t x ht := (B.plots U h p hp t x ht).trans
    (I.plots U h _ (fun y => (preserves B U h _ _).mpr (hp y)) t x ht)

end Piecewise

/-- The scalar translation is smooth on the entire end. Its composition
with the correction is required only to admit a motion on the two halves. -/
structure Centering (T : Trace a C) (K : M.X ≃ₜ M.X) where
  shift : EndIsotopy M
  motion : Sharp.Motion T.step.endMap
  endpoint : ∀ x, motion.path 1 x = shift.path 1 (K x)

variable {K J : M.X ≃ₜ M.X}

def centeredMotion (A : Sharp.Alignment T Z)
    (hk : T.step.endMap.keep = Z.step.endMap.keep)
    (hi : T.step.endMap.insert = Z.step.endMap.insert)
    (P : Centering T K) (Q : Centering Z J) : Sharp.Motion T.step.endMap :=
  Piecewise.compose (Piecewise.transport Q.motion hk hi)
    (Piecewise.compose A.motion (Piecewise.inverse P.motion))

theorem centered_eq (A : Sharp.Alignment T Z)
    (hk : T.step.endMap.keep = Z.step.endMap.keep)
    (hi : T.step.endMap.insert = Z.step.endMap.insert)
    (P : Centering T K) (Q : Centering Z J) (x : M.X) :
    (centeredMotion A hk hi P Q).path 1 x =
      Q.shift.path 1 (correctedForward A K J ((P.shift.path 1).symm x)) := by
  obtain ⟨y,rfl⟩ := (P.motion.path 1).surjective x
  change Q.motion.path 1 (A.motion.path 1 ((P.motion.path 1).symm (P.motion.path 1 y))) = _
  rw [Homeomorph.symm_apply_apply,P.endpoint,Homeomorph.symm_apply_apply,
    correctedForward_act,Q.endpoint]

theorem centered_smooth (A : Sharp.Alignment T Z)
    (hk : T.step.endMap.keep = Z.step.endMap.keep)
    (hi : T.step.endMap.insert = Z.step.endMap.insert)
    (P : Centering T K) (Q : Centering Z J)
    (hf : ∀ x, matchesAt (charts M.smooth) (charts M.smooth) (correctedForward A K J) x)
    (x : M.X) : matchesAt (charts M.smooth) (charts M.smooth)
      ((centeredMotion A hk hi P Q).path 1) x := by
  intro m s p y _
  have e : (centeredMotion A hk hi P Q).path 1 ∘ p =
      Q.shift.path 1 ∘ correctedForward A K J ∘ (P.shift.path 1).symm ∘ p :=
    funext fun z => centered_eq A hk hi P Q (p z)
  rw [e]
  exact (P.shift.inverse.smooth 1 _ m s p y rfl).trans
    ((hf _ m s ((P.shift.path 1).symm ∘ p) y rfl).trans
      (Q.shift.smooth 1 _ m s _ y rfl))

theorem undo_centering (A : Sharp.Alignment T Z)
    (hk : T.step.endMap.keep = Z.step.endMap.keep)
    (hi : T.step.endMap.insert = Z.step.endMap.insert)
    (P : Centering T K) (Q : Centering Z J)
    (I : EndIsotopy M)
    (e : ∀ x, I.path 1 x = (centeredMotion A hk hi P Q).path 1 x) :
    ∃ B : EndIsotopy M, ∀ x, B.path 1 x = (correctedForward A K J).symm x := by
  let F := Q.shift.inverse.compose (I.compose P.shift)
  have hf : F.path 1 = correctedForward A K J := by
    ext x
    change (Q.shift.path 1).symm (I.path 1 (P.shift.path 1 x)) = _
    rw [e,centered_eq,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  exact ⟨F.inverse,fun x => congrArg (fun f : M.X ≃ₜ M.X => f.symm x) hf⟩

open scoped ContDiff

private theorem transition_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨c,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (h.continuous_deriv (by simp)).continuousOn
  refine ⟨max c 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun t => ?_⟩
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · rw [← Real.norm_eq_abs]
    exact (hc t ht).trans (le_max_left _ _)
  have e : ∃ a : ℝ, Real.smoothTransition =ᶠ[𝓝 t] (fun _ => a) := by
    rcases lt_or_ge t 0 with hn|hp
    · refine ⟨0,?_⟩
      filter_upwards [gt_mem_nhds hn] with x hx
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
    · refine ⟨1,?_⟩
      filter_upwards [lt_mem_nhds (show 1 < t from lt_of_not_ge fun l => ht ⟨hp,l⟩)] with x hx
      exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
  obtain ⟨a,ha⟩ := e
  rw [ha.deriv_eq,deriv_const,abs_zero]
  exact le_trans zero_le_one (le_max_right _ _)

/-- A smooth cutoff for the signed collar coordinate. Multiplication by the
height makes the derivative uniformly small, even in a very thin collar. -/
theorem slow_cutoff (r ε : ℝ) (hr : 0 < r) (he : 0 < ε) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧
      (∀ᶠ x in 𝓝 (0:ℝ), χ x = 0) ∧ (∀ x, r ≤ |x| → χ x = 1) ∧
      ∀ x, |x * deriv χ x| < ε := by
  obtain ⟨C,hC,hb⟩ := transition_bound
  let N := 2*C/ε + 1
  have hn : 0 < N := by unfold N; positivity
  let δ := Real.exp (Real.log (r^2) - N - 1)
  have hd : 0 < δ := Real.exp_pos _
  have hp (x : ℝ) : 0 < x^2 + δ := by positivity
  let f := fun x : ℝ => 1 + (Real.log (x^2 + δ) - Real.log (r^2))/N
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.add ((((contDiff_id.pow 2).add contDiff_const).log
      (fun x => (hp x).ne')).sub contDiff_const |>.div_const N)
  refine ⟨Real.smoothTransition ∘ f,Real.smoothTransition.contDiff.comp hf,
    fun x => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_,?_,?_⟩
  · have h0 : f 0 < 0 := by
      simp only [f,zero_pow (by decide : 2 ≠ 0),zero_add,δ,Real.log_exp]
      rw [← lt_sub_iff_add_lt',div_lt_iff₀ hn]
      linarith
    filter_upwards [hf.continuous.continuousAt (gt_mem_nhds h0)] with x hx
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    apply le_add_of_nonneg_right
    apply div_nonneg _ hn.le
    apply sub_nonneg.mpr
    apply Real.log_le_log (by positivity)
    nlinarith [sq_abs x,abs_nonneg x]
  · intro x
    have df : HasDerivAt f (((2*x)/(x^2+δ))/N) x := by
      have a : HasDerivAt (fun y : ℝ => y^2 + δ) (2*x) x := by
        simpa using ((hasDerivAt_id' x).pow 2).add_const δ
      exact ((((a.log (hp x).ne').sub_const _).div_const N).const_add 1)
    have dt : Differentiable ℝ Real.smoothTransition :=
      (show ContDiff ℝ ∞ _ from Real.smoothTransition.contDiff).differentiable (by simp)
    rw [((dt (f x)).hasDerivAt.comp x df).deriv]
    have aux : x * (deriv Real.smoothTransition (f x) * (2*x/(x^2+δ)/N)) =
        deriv Real.smoothTransition (f x) * (2*x^2/(x^2+δ))/N := by ring
    rw [aux,abs_div,abs_mul,abs_of_pos hn,abs_of_nonneg
      (show 0 ≤ 2*x^2/(x^2+δ) by positivity)]
    have h2 : 2*x^2/(x^2+δ) ≤ 2 := (div_le_iff₀ (hp x)).mpr (by linarith)
    apply (div_lt_iff₀ hn).mpr
    calc
      _ ≤ C * 2 := mul_le_mul (hb _) h2 (by positivity) hC.le
      _ < ε * N := by
        unfold N
        rw [mul_add,mul_div_cancel₀ _ he.ne']
        linarith

/-- For fixed x the bad times are closed by compact projection and local
injectivity at the diagonal. They are open by the open mapping property. -/
theorem track_bijective_of_start {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] (f : ℝ → X → X) (start : ∀ x, f 0 x = x)
    (h : IsLocalHomeomorph (fun p : ℝ × X => (p.1,f p.1 p.2))) :
    ∀ t, Function.Bijective (f t) := by
  let F : ℝ × X → ℝ × X := fun p => (p.1,f p.1 p.2)
  have c : Continuous F := h.continuous
  intro t
  constructor
  · intro x y eq
    let S : Set (ℝ × X) := {p | f p.1 p.2 = f p.1 x ∧ p.2 ≠ x}
    let g : ℝ → ℝ × X := fun s => (s,x)
    have cg : Continuous g := continuous_id.prodMk continuous_const
    have cls : IsClosed S := by
      rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
      rintro ⟨s,z⟩ hz
      by_cases e : z = x
      · subst z
        obtain ⟨U,ou,m,inj⟩ := h.isLocallyInjective (s,x)
        filter_upwards [ou.mem_nhds m, (ou.preimage (cg.comp continuous_fst)).mem_nhds
          (show (s,x) ∈ (g ∘ Prod.fst) ⁻¹' U from m)] with p hp hg
        intro b
        exact b.2 (congrArg Prod.snd (inj hp hg (Prod.ext rfl b.1)))
      · have ne : F (s,z) ≠ F (g s) := fun a => hz ⟨congrArg Prod.snd a,e⟩
        filter_upwards [(isClosed_eq c (c.comp (cg.comp continuous_fst))).isOpen_compl.mem_nhds
          (show (s,z) ∈ {p | F p = F (g p.1)}ᶜ from ne)] with p hp
        exact fun b => hp (Prod.ext rfl b.1)
    have op : IsOpen (Prod.fst '' S) := by
      have e : Prod.fst '' S = (F ∘ g) ⁻¹' (F '' (Prod.snd ⁻¹' ({x}ᶜ : Set X))) := by
        ext s
        constructor
        · rintro ⟨⟨a,b⟩,⟨hb,nb⟩,rfl⟩
          exact ⟨(a,b),nb,Prod.ext rfl hb⟩
        · rintro ⟨⟨a,b⟩,nb,hb⟩
          obtain ⟨rfl,ee⟩ := Prod.mk.inj (show (a,f a b) = (s,f s x) from hb)
          exact ⟨(a,b),⟨ee,nb⟩,rfl⟩
      rw [e]
      exact (h.isOpenMap _ (isClosed_singleton.isOpen_compl.preimage continuous_snd)).preimage
        (c.comp cg)
    have cl : IsClopen (Prod.fst '' S) := ⟨isClosedMap_fst_of_compactSpace S cls,op⟩
    by_contra n
    have h0 : (0:ℝ) ∈ Prod.fst '' S :=
      (cl.eq_univ ⟨t,(t,y),⟨eq.symm,Ne.symm n⟩,rfl⟩).symm ▸ mem_univ _
    obtain ⟨⟨s,z⟩,⟨he,hn⟩,hs⟩ := h0
    change s = 0 at hs
    subst s
    exact hn ((start z).symm.trans (he.trans (start x)))
  · intro x
    let B := {p : ℝ × X | f p.1 p.2 = x}
    have cl : IsClosed B := isClosed_eq c.snd continuous_const
    have e : Prod.fst '' B = (fun s => (s,x)) ⁻¹' range F := by
      ext s
      constructor
      · rintro ⟨⟨a,b⟩,hb,rfl⟩
        exact ⟨(a,b),Prod.ext rfl hb⟩
      · rintro ⟨⟨a,b⟩,hb⟩
        exact ⟨(a,b),congrArg Prod.snd hb,congrArg Prod.fst hb⟩
    have hcl : IsClopen (Prod.fst '' B) := by
      refine ⟨isClosedMap_fst_of_compactSpace B cl,?_⟩
      rw [e]
      exact h.isOpenMap.isOpen_range.preimage (continuous_id.prodMk continuous_const)
    have ht : t ∈ Prod.fst '' B := by
      rw [hcl.eq_univ ⟨0,(0,x),start x,rfl⟩]; trivial
    obtain ⟨⟨s,z⟩,hz,rfl⟩ := ht
    exact ⟨z,hz⟩

/-- Package the local track criterion, including joint continuity of the inverse. -/
theorem isotopy_of_track (M : Closed.{u} d) (f : ℝ → M.X → M.X)
    (start : ∀ x, f 0 x = x)
    (h : IsLocalHomeomorph (fun p : ℝ × M.X => (p.1,f p.1 p.2)))
    (plots : ∀ {m : ℕ} {s : Set (ModelData.Euclidean m)} (t : s → ℝ) (p : s → M.X) (x : s),
      ambient id s t x → ContinuousAt p x →
        (charts M.smooth s p x ↔ charts M.smooth s (fun y => f (t y) (p y)) x)) :
    ∃ I : EndIsotopy M, ∀ t x, I.path t x = f t x := by
  let : T2Space M.X := M.smooth.topologicalManifold.hausdorff
  let : CompactSpace M.X := M.closed.1
  let F : ℝ × M.X → ℝ × M.X := fun p => (p.1,f p.1 p.2)
  have b := track_bijective_of_start f start h
  have bf : Function.Bijective F := by
    constructor
    · rintro ⟨t,x⟩ ⟨s,y⟩ e
      obtain ⟨rfl,he⟩ := Prod.mk.inj (show (t,f t x) = (s,f s y) from e)
      exact Prod.ext rfl ((b t).1 he)
    · rintro ⟨t,x⟩
      obtain ⟨y,hy⟩ := (b t).2 x
      exact ⟨(t,y),Prod.ext rfl hy⟩
  let E := (Equiv.ofBijective F bf).toHomeomorphOfContinuousOpen h.continuous h.isOpenMap
  let g := fun (t : ℝ) (x : M.X) => (E.symm (t,x)).2
  have r (t : ℝ) (x : M.X) : f t (g t x) = x := by
    have e : F (E.symm (t,x)) = (t,x) := E.apply_symm_apply _
    obtain ⟨a,b'⟩ := Prod.mk.inj e
    change (E.symm (t,x)).1 = t at a
    change f (E.symm (t,x)).1 (g t x) = x at b'
    rwa [a] at b'
  let P (t : ℝ) : M.X ≃ₜ M.X := {
    toFun := f t
    invFun := g t
    left_inv := fun x => (b t).1 (r t (f t x))
    right_inv := r t
    continuous_toFun := h.continuous.snd.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := E.symm.continuous.snd.comp (continuous_const.prodMk continuous_id) }
  refine ⟨⟨P,start,h.continuous.snd,E.symm.continuous.snd,?_⟩,fun _ _ => rfl⟩
  intro m s t p x ht
  constructor
  · intro a
    exact (plots t p x ht a.1).mp a
  · intro a
    have c := E.symm.continuous.continuousAt.comp ((scalar_cont ht).prodMk a.1)
    have e : E.symm ∘ (fun y => (t y,P (t y) (p y))) = (fun y => (t y,p y)) :=
      funext fun y => E.symm_apply_apply (t y,p y)
    rw [e] at c
    exact (plots t p x ht c.snd).mpr a


namespace Scalar
open Real
structure Change (r : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  pos : ∀ x, 0 < deriv f x
  outside : ∀ x, r ≤ |x| → f x = x

variable {r : ℝ}

def Change.refl (r : ℝ) : Change r :=
  ⟨id,contDiff_id,by intro x; simp, fun _ _ => rfl⟩

def Change.compose (g f : Change r) : Change r where
  f := g.f ∘ f.f
  smooth := g.smooth.comp f.smooth
  pos x := by
    rw [deriv_comp x ((g.smooth.differentiable (by simp)) _)
      ((f.smooth.differentiable (by simp)) _)]
    exact mul_pos (g.pos _) (f.pos _)
  outside x h := by simp [f.outside x h,g.outside x h]

private theorem bump (b : ℝ) (hb : |b| < r) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ x, |x| ≤ |b| → w x = 1) ∧
      (∀ x, r ≤ |x| → w x = 0) ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, |deriv w x| ≤ C := by
  let w := fun x : ℝ => smoothTransition ((r^2-x^2)/(r^2-b^2))
  have hr : 0 < r := (abs_nonneg _).trans_lt hb
  have h : 0 < r^2-b^2 := by nlinarith [sq_abs b, abs_nonneg b]
  have sw : ContDiff ℝ ∞ w := smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have z (x : ℝ) (hx : r ≤ |x|) : w x = 0 := by
    apply smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs x]) h.le
  refine ⟨w,sw,?_,z,?_⟩
  · intro x hx
    apply smoothTransition.one_of_one_le
    rw [one_le_div h]
    nlinarith [sq_abs x,sq_abs b,abs_nonneg x]
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    (sw.continuous_deriv (by simp)).continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun x => ?_⟩
  rcases le_or_gt |x| r with hx|hx
  · rw [← Real.norm_eq_abs]
    exact (hC x (abs_le.mp hx)).trans (le_max_right _ _)
  have e : w =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [continuous_abs.continuousAt (lt_mem_nhds hx)] with y hy
    exact z y (le_of_lt hy)
  rw [e.deriv_eq,deriv_const,abs_zero]
  exact zero_le_one.trans (le_max_left _ _)

/-- A finite sequence of small smooth translations. Only the total displacement
must lie inside the support interval. -/
theorem move_zero (b : ℝ) (hb : |b| < r) : ∃ g : Change r, g.f 0 = b := by
  obtain ⟨w,sw,hw,zw,C,hC,bw⟩ := bump b hb
  obtain ⟨N,hN⟩ := exists_nat_gt (|b| * C)
  have hn : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  let a := b / N
  have small : |a| * C < 1 := by
    rw [show a = b/N from rfl,abs_div,abs_of_pos hn,div_mul_eq_mul_div,div_lt_iff₀ hn,one_mul]
    exact hN
  let g : Change r := {
    f := fun x => x + a*w x
    smooth := contDiff_id.add (contDiff_const.mul sw)
    pos := by
      intro x
      have d := (hasDerivAt_id' x).add (((sw.differentiable (by simp)) x).hasDerivAt.const_mul a)
      erw [d.deriv]
      have e : |a * deriv w x| < 1 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (bw x) (abs_nonneg _)).trans_lt small
      linarith [(abs_lt.mp e).1]
    outside := fun x hx => by simp [zw x hx] }
  have aux (m : ℕ) (hm : m ≤ N) : ∃ f : Change r, f.f 0 = m * a := by
    induction m with
    | zero => exact ⟨Change.refl _,by simp [Change.refl]⟩
    | succ m ih =>
      have hmn : m ≤ N := Nat.le_trans (Nat.le_succ _) hm
      obtain ⟨f,hf⟩ := ih hmn
      have hh : |(m:ℝ)*a| ≤ |b| := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),show a = b/N from rfl,
          abs_div,abs_of_pos hn,← mul_div_assoc,div_le_iff₀ hn,mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) (abs_nonneg _)
      refine ⟨g.compose f,?_⟩
      change f.f 0 + a * w (f.f 0) = _
      rw [hf,hw _ hh,Nat.cast_succ]
      ring
  obtain ⟨f,hf⟩ := aux N le_rfl
  exact ⟨f,hf.trans (mul_div_cancel₀ b hn.ne')⟩

open JointTopology.Surgery.Radial

def mix (f g : ℝ → ℝ) (t x : ℝ) := (1-smoothTransition t) * f x + smoothTransition t * g x

theorem mix_strict {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) (t : ℝ) :
    StrictMono (mix f g t) := by
  intro x y h
  unfold mix
  rcases (smoothTransition.nonneg t).eq_or_lt with e|e
  · simpa [← e] using hf h
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (hf h).le (sub_nonneg.mpr (smoothTransition.le_one _)))
    (mul_lt_mul_of_pos_left (hg h) e)

theorem mix_surj {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ff : ∀ x, r ≤ |x| → f x = x) (fg : ∀ x, r ≤ |x| → g x = x) (t : ℝ) :
    Function.Surjective (mix f g t) := by
  have eq (x : ℝ) (hx : r ≤ |x|) : mix f g t x = x := by
    unfold mix
    rw [ff x hx,fg x hx]
    ring
  intro x
  rcases le_or_gt r |x| with h|h
  · exact ⟨x,eq x h⟩
  have hr := (abs_nonneg _).trans_lt h
  have c : Continuous (mix f g t) := by unfold mix; fun_prop
  have m : x ∈ Icc (mix f g t (-r)) (mix f g t r) := by
    rw [eq (-r) (by rw [abs_neg]; exact le_abs_self _),eq r (le_abs_self _)]
    exact abs_le.mp h.le
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc (neg_le_self hr.le) c.continuousOn m
  exact ⟨z,hz⟩

structure Base (r : ℝ) where
  f : ℝ ≃o ℝ
  outside : ∀ x, r ≤ |x| → f x = x

def Base.identity (r : ℝ) : Base r := ⟨OrderIso.refl _,fun _ _ => rfl⟩

variable (B : Base r) (g : Change r)

def interp (t : ℝ) : ℝ ≃o ℝ :=
  let h := mix_surj B.f.continuous g.smooth.continuous B.outside g.outside t
  StrictMono.orderIsoOfRightInverse _ (mix_strict B.f.strictMono (strictMono_of_deriv_pos g.pos) t)
    _ (Function.rightInverse_surjInv h)

theorem interp_cont : Continuous (fun p : ℝ × ℝ => interp B g p.1 p.2) := by
  change Continuous (fun p : ℝ × ℝ => mix B.f g.f p.1 p.2)
  have := g.smooth.continuous
  have := B.f.continuous
  unfold mix
  fun_prop

theorem inv_cont (F : ℝ → ℝ ≃o ℝ) (h : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => (F p.1).symm p.2) := by
  have aux (a : ℝ) : Continuous (fun p : ℝ × ℝ => F p.1 a) :=
    h.comp (continuous_fst.prodMk continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact ((aux a).continuousAt.eventually_lt continuous_snd.continuousAt
      ((F p.1).lt_symm_apply.mp ha)).mono fun q hq => (F q.1).lt_symm_apply.mpr hq
  · intro a ha
    exact (continuous_snd.continuousAt.eventually_lt (aux a).continuousAt
      ((F p.1).symm_apply_lt.mp ha)).mono fun q hq => (F q.1).symm_apply_lt.mpr hq

def path (t : ℝ) := B.f.symm.trans (interp B g t)

theorem path_cont : Continuous (fun p : ℝ × ℝ => path B g p.1 p.2) :=
  (interp_cont B g).comp (continuous_fst.prodMk (B.f.symm.continuous.comp continuous_snd))

theorem path_start (x : ℝ) : path B g 0 x = x := by
  change mix B.f g.f 0 (B.f.symm x) = x
  simp [mix]

theorem path_end (x : ℝ) : path B g 1 (B.f x) = g.f x := by
  change mix B.f g.f 1 (B.f.symm (B.f x)) = _
  simp [mix]

theorem path_outside (t x : ℝ) (h : r ≤ |x|) : path B g t x = x := by
  change mix B.f g.f t (B.f.symm x) = _
  rw [B.f.symm_apply_eq.mpr (B.outside x h).symm]
  unfold mix
  rw [B.outside x h,g.outside x h]
  ring

theorem path_center (h : g.f 0 = B.f 0) (t : ℝ) : path B g t (B.f 0) = B.f 0 := by
  change mix B.f g.f t (B.f.symm (B.f 0)) = _
  rw [B.f.symm_apply_apply]
  unfold mix
  rw [h]
  ring

theorem mix_inverse {f : ℝ → ℝ} {t x : ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : 0 < deriv f x) :
    ∃ j : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (t,x) ∈ j.source ∧ (j : ℝ × ℝ → ℝ × ℝ) = (fun z => (z.1,mix f g.f z.1 z.2)) ∧
      ContDiffOn ℝ ∞ j.symm j.target := by
  let F := fun z : ℝ × ℝ => mix f g.f z.1 z.2
  have hf' : ContDiff ℝ ∞ F := by
    have sg := g.smooth
    unfold F mix
    fun_prop
  have hd := (hf'.differentiable (by simp) (t,x)).hasFDerivAt
  have hs := hd.comp x (hasFDerivAt_prodMk_right t x)
  have d := (((hf.differentiable (by simp)) x).hasDerivAt.const_mul (1-smoothTransition t)).add
    (((g.smooth.differentiable (by simp)) x).hasDerivAt.const_mul (smoothTransition t))
  have pos : 0 < (1-smoothTransition t)*deriv f x + smoothTransition t * deriv g.f x := by
    rcases (smoothTransition.nonneg t).eq_or_lt with e|e
    · simpa [← e] using hp
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (smoothTransition.le_one _)) hp.le) (mul_pos e (g.pos _))
  apply smoothInverse isOpen_univ (contDiffOn_fst.prodMk hf'.contDiffOn) (mem_univ _)
  rw [(hasFDerivAt_fst.prodMk hd).fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨s,y⟩ h
  have h0 : s = 0 := congrArg Prod.fst h
  subst s
  have he := DFunLike.congr_fun (hs.unique d.hasFDerivAt) y
  change fderiv ℝ F (t,x) (0,y) =
    y * ((1-smoothTransition t)*deriv f x + smoothTransition t * deriv g.f x) at he
  have hz : fderiv ℝ F (t,x) (0,y) = 0 := congrArg Prod.snd h
  exact Prod.ext rfl ((mul_eq_zero.mp (he.symm.trans hz)).resolve_right pos.ne')

variable {m : ℕ} {s : Set (ModelData.Euclidean m)} {x : s}

theorem ambient_pair {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : s → E} {b : s → F}
    (ha : ambient id s a x) (hb : ambient id s b x) :
    ambient id s (fun y => (a y,b y)) x := by
  obtain ⟨U,ou,hu,A,hA,eA⟩ := ha
  obtain ⟨V,ov,hv,B,hB,eB⟩ := hb
  refine ⟨_,ou.inter ov,⟨hu,hv⟩,fun p => (A p,B p),
    (hA.mono inter_subset_left).prodMk (hB.mono inter_subset_right),?_⟩
  filter_upwards [eA,eB] with y hy hz
  exact Prod.ext hy hz

theorem ambient_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : s → E} (ha : ambient id s a x) (e : a =ᶠ[𝓝 x] b) :
    ambient id s b x := by
  obtain ⟨U,ou,hu,A,hA,eA⟩ := ha
  exact ⟨U,ou,hu,A,hA,eA.trans e⟩

theorem mix_plot {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {t w : s → ℝ} (ht : ambient id s t x) (hw : ContinuousAt w x)
    (hp : 0 < deriv f (w x)) :
    ambient id s w x ↔ ambient id s (fun y => mix f g.f (t y) (w y)) x := by
  let p := fun y => (t y,w y)
  let F := fun z : ℝ × ℝ => mix f g.f z.1 z.2
  obtain ⟨j,hx,ej,hj⟩ := mix_inverse g (t := t x) hf hp
  constructor
  · intro h
    have sf : ContDiff ℝ ∞ F := by
      have := g.smooth
      unfold F mix
      fun_prop
    exact ambient_comp (ambient_pair ht h) isOpen_univ (mem_univ _) sf.contDiffOn
  · intro h
    have hy : (t x,F (p x)) ∈ j.target := by
      have a := j.map_source hx
      rw [ej] at a
      exact a
    have sm := ambient_comp (ambient_pair ht h) j.open_target hy hj.snd
    have c : ContinuousAt p x := (scalar_cont ht).prodMk hw
    refine ambient_eq (a := fun y => (j.symm (t y,F (p y))).2) sm ?_
    filter_upwards [c (j.open_source.mem_nhds hx)] with y hmem
    have he := j.left_inv (show p y ∈ j.source from hmem)
    rw [ej] at he
    exact congrArg Prod.snd he

/-- The smooth extensions are allowed to differ on opposite sides. -/
def RegularOn (A : Set ℝ) : Prop :=
  ∀ a ∈ A, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ 0 < deriv f a ∧
    ∀ᶠ z in 𝓝 a, z ∈ A → f z = B.f z

theorem regular_of_plots (A : Set ℝ) (hc : IsCompact A) (hu : UniqueDiffOn ℝ A)
    (plots : ∀ {n} {D : Set (ModelData.Euclidean n)} (p : D → ℝ) (y : D),
      (∀ i, p i ∈ A) → ambient id D p y → ambient id D (B.f ∘ p) y)
    (hp : ∀ a ∈ A, 0 < derivWithin B.f A a) : RegularOn B A := by
  let := isCompact_iff_compactSpace.mp hc
  obtain ⟨f,hf,he⟩ := extendPlot (Subtype.val : A → ℝ) continuous_subtype_val
    Subtype.val_injective (B.f ∘ Subtype.val) (fun _ _ p y h =>
      plots (Subtype.val ∘ p) y (fun i => (p i).property) h)
  have eq : EqOn f B.f A := fun a ha => he ⟨a,ha⟩
  intro a ha
  refine ⟨f,hf,?_,Eventually.of_forall fun _ h => eq h⟩
  have hd := hp a ha
  rw [← derivWithin_congr eq (eq ha),
    ((hf.differentiable (by simp)) a).derivWithin (hu _ ha)] at hd
  exact hd

theorem interp_plot {A : Set ℝ} (reg : RegularOn B A)
    {t w : s → ℝ} (ht : ambient id s t x) (mA : ∀ᶠ y in 𝓝 x, w y ∈ A) :
    ambient id s w x ↔ ambient id s (fun y => interp B g (t y) (w y)) x := by
  obtain ⟨f,hf,hp,he⟩ := reg _ mA.self_of_nhds
  have aux (cw : ContinuousAt w x) :
      (fun y => mix f g.f (t y) (w y)) =ᶠ[𝓝 x] (fun y => interp B g (t y) (w y)) := by
    filter_upwards [cw.eventually he,mA] with y hy h
    change mix f g.f _ _ = mix B.f g.f _ _
    unfold mix
    rw [hy h]
  constructor
  · intro hw
    have cw := scalar_cont hw
    exact ambient_eq ((mix_plot g hf ht cw hp).mp hw) (aux cw)
  · intro hw
    have cc := (inv_cont _ (interp_cont B g)).continuousAt.comp
      ((scalar_cont ht).prodMk (scalar_cont hw))
    have cw : ContinuousAt w x := by
      simpa only [Function.comp_def,OrderIso.symm_apply_apply] using cc
    exact (mix_plot g hf ht cw hp).mpr (ambient_eq hw (aux cw).symm)

theorem path_plot {A : Set ℝ} (reg : RegularOn B A)
    {t w : s → ℝ} (ht : ambient id s t x)
    (mA : ∀ᶠ y in 𝓝 x, B.f.symm (w y) ∈ A) :
    ambient id s w x ↔ ambient id s (fun y => path B g (t y) (w y)) x := by
  have h0 : ambient id s (fun _ => (0:ℝ)) x :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,EventuallyEq.rfl⟩
  have e := (interp_plot B g reg (w := B.f.symm ∘ w) h0 mA).symm.trans
    (interp_plot B g reg ht mA)
  change ambient id s (fun y => path B g 0 (w y)) x ↔ _ at e
  simp only [path_start] at e
  exact e

variable {R : ℝ}

theorem stays {F : ℝ ≃o ℝ} (out : ∀ x, r ≤ |x| → F x = x)
    (hr : r < R) (x : Ioo (-R) R) : F x.val ∈ Ioo (-R) R := by
  have a := F.strictMono x.property.1
  have b := F.strictMono x.property.2
  rw [out _ (by rw [abs_neg]; exact hr.le.trans (le_abs_self _))] at a
  rw [out _ (hr.le.trans (le_abs_self _))] at b
  exact ⟨a,b⟩

def onEdge (hr : r < R) (t : ℝ) (p : Edge k q R) : Edge k q R :=
  (p.1,⟨_,stays (path_outside B g t) hr p.2⟩)

theorem strip_closed (hr : r < R) {e : Edge k q R → M.X} (oe : IsOpenEmbedding e) :
    IsClosed (e '' (univ ×ˢ (Subtype.val ⁻¹' Icc (-r) r))) := by
  have compact (n : ℕ) : CompactSpace (HandleData.Sphere n) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V n) 1
  let := compact k
  let := compact q
  let := M.smooth.topologicalManifold.hausdorff
  have sub : Icc (-r) r ⊆ range (Subtype.val : Ioo (-R) R → ℝ) :=
    fun x hx => ⟨⟨x,(neg_lt_neg hr).trans_le hx.1,hx.2.trans_lt hr⟩,rfl⟩
  exact ((isCompact_univ.prod (IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    isCompact_Icc sub)).image oe.continuous).isClosed

theorem extend_continuous (hr : r < R)
    {e : Edge k q R → M.X} (oe : IsOpenEmbedding e)
    (F : ℝ → ℝ ≃o ℝ) (c : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (out : ∀ t x, r ≤ |x| → F t x = x)
    (f : ℝ → M.X → M.X)
    (act : ∀ t p, f t (e p) = e (p.1,⟨_,stays (out t) hr p.2⟩))
    (off : ∀ t y, y ∉ range e → f t y = y) :
    Continuous (fun p : ℝ × M.X => f p.1 p.2) := by
  let K : Set (Edge k q R) := univ ×ˢ (Subtype.val ⁻¹' Icc (-r) r)
  have ck : IsClosed (e '' K) := strip_closed (M := M) hr oe
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,y⟩
  by_cases h : y ∈ range e
  · obtain ⟨p,rfl⟩ := h
    have emb := (IsOpenEmbedding.id (X := ℝ)).prodMap oe
    apply (emb.continuousAt_iff (x := (t,p))).mp
    apply Continuous.continuousAt
    change Continuous (fun z : ℝ × Edge k q R => f z.1 (e z.2))
    simp_rw [act]
    exact oe.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      ((c.comp (continuous_fst.prodMk (continuous_subtype_val.comp
        (continuous_snd.comp continuous_snd)))).subtype_mk _))
  · apply (continuous_snd.continuousAt (x := (t,y))).congr
    filter_upwards [continuous_snd.continuousAt (ck.isOpen_compl.mem_nhds
      (show y ∈ (e '' K)ᶜ from fun h' => h (image_subset_range _ _ h')))] with z hz
    rcases z with ⟨s,w⟩
    by_cases m : w ∈ range e
    · obtain ⟨p,rfl⟩ := m
      have lt : r < |p.2.val| := lt_of_not_ge fun a => hz ⟨p,⟨mem_univ _,abs_le.mp a⟩,rfl⟩
      change e p = f s (e p)
      rw [act]
      exact congrArg e (Prod.ext rfl (Subtype.ext (out s _ lt.le).symm))
    exact (off s w m).symm

structure Lift (M : Closed.{u} d) (e : Edge k q R → M.X) (hr : r < R) where
  map : ℝ → M.X ≃ₜ M.X
  cont : Continuous (fun p : ℝ × M.X => map p.1 p.2)
  back : Continuous (fun p : ℝ × M.X => (map p.1).symm p.2)
  act : ∀ t p, map t (e p) = e (onEdge B g hr t p)
  off : ∀ t y, y ∉ range e → map t y = y

def lift (M : Closed.{u} d) {e : Edge k q R → M.X} (oe : IsOpenEmbedding e)
    (hr : r < R) : Lift B g M e hr := by
  let P := path B g
  have sout (t x : ℝ) (h : r ≤ |x|) : (P t).symm x = x :=
    (P t).symm_apply_eq.mpr (path_outside B g t x h).symm
  let inv := fun t (p : Edge k q R) =>
    ((p.1,⟨_,stays (sout t) hr p.2⟩) : Edge k q R)
  let f := fun t => Function.extend e (e ∘ onEdge B g hr t) id
  let b := fun t => Function.extend e (e ∘ inv t) id
  have act (t p) : f t (e p) = e (onEdge B g hr t p) := oe.injective.extend_apply _ _ p
  have back (t p) : b t (e p) = e (inv t p) := oe.injective.extend_apply _ _ p
  have off (t y) (h : y ∉ range e) : f t y = y := Function.extend_apply' _ _ _ h
  have boff (t y) (h : y ∉ range e) : b t y = y := Function.extend_apply' _ _ _ h
  have cf := extend_continuous (M := M) hr oe P (path_cont B g) (path_outside B g) f act off
  have cb := extend_continuous (M := M) hr oe (fun t => (P t).symm)
    (inv_cont P (path_cont B g)) sout b back boff
  let H (t : ℝ) : M.X ≃ₜ M.X := {
    toFun := f t
    invFun := b t
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cb.comp (continuous_const.prodMk continuous_id)
    left_inv := by
      intro y
      by_cases h : y ∈ range e
      · obtain ⟨p,rfl⟩ := h
        rw [act,back]
        exact congrArg e (Prod.ext rfl (Subtype.ext ((P t).symm_apply_apply _)))
      rw [off t y h,boff t y h]
    right_inv := by
      intro y
      by_cases h : y ∈ range e
      · obtain ⟨p,rfl⟩ := h
        rw [back,act]
        exact congrArg e (Prod.ext rfl (Subtype.ext ((P t).apply_symm_apply _)))
      rw [boff t y h,off t y h] }
  exact ⟨H,cf,cb,act,off⟩

variable {B : Base r} {g : Change r} {e : Edge k q R → M.X} {hr : r < R}

theorem Lift.start (H : Lift B g M e hr) (y : M.X) : H.map 0 y = y := by
  by_cases h : y ∈ range e
  · obtain ⟨p,rfl⟩ := h
    rw [H.act]
    exact congrArg e (Prod.ext rfl (Subtype.ext (path_start B g _)))
  exact H.off _ _ h

theorem Lift.fixed_near (H : Lift B g M e hr) (oe : IsOpenEmbedding e)
    {y : M.X} (h : y ∉ range e) :
    ∀ᶠ z in 𝓝 y, ∀ t, H.map t z = z := by
  filter_upwards [(strip_closed (M := M) hr oe).isOpen_compl.mem_nhds
    (show y ∈ (e '' (univ ×ˢ (Subtype.val ⁻¹' Icc (-r) r)))ᶜ from
      fun h' => h (image_subset_range _ _ h'))] with z hz
  intro t
  by_cases m : z ∈ range e
  · obtain ⟨p,rfl⟩ := m
    have lt : r < |p.2.val| := lt_of_not_ge fun a => hz ⟨p,⟨mem_univ _,abs_le.mp a⟩,rfl⟩
    rw [H.act]
    exact congrArg e (Prod.ext rfl (Subtype.ext (path_outside B g t _ lt.le)))
  exact H.off _ _ m

def edgeData (p : Edge k q R) := (p.1.1.val,p.1.2.val,p.2.val)

theorem edge_ambient (p : s → Edge k q R) :
    ambient edgeData s p x ↔ ambient id s (fun y => (p y).1.1.val) x ∧
      ambient id s (fun y => (p y).1.2.val) x ∧ ambient id s (fun y => (p y).2.val) x := by
  constructor
  · intro h
    exact ⟨ambient_comp h isOpen_univ (mem_univ _) contDiffOn_fst,
      ambient_comp h isOpen_univ (mem_univ _) contDiffOn_snd.fst,
      ambient_comp h isOpen_univ (mem_univ _) contDiffOn_snd.snd⟩
  · rintro ⟨h,h',h''⟩
    exact ambient_pair h (ambient_pair h' h'')

theorem Lift.plots (H : Lift B g M e hr)
    (oe : openProduct (ambient edgeData) (charts M.smooth) e)
    {A : Set ℝ} (reg : RegularOn B A)
    {t : s → ℝ} {p : s → M.X} (ht : ambient id s t x)
    (side : ∀ y z, e z = p y → B.f.symm z.2.val ∈ A) :
    charts M.smooth s p x ↔ charts M.smooth s (fun y => H.map (t y) (p y)) x := by
  classical
  let f := fun y => H.map (t y) (p y)
  suffices aux : ContinuousAt p x → (charts M.smooth s p x ↔ charts M.smooth s f x) by
    constructor
    · exact fun h => (aux h.1).mp h
    · intro h
      have cf : ContinuousAt f x := h.1
      have cp := H.back.continuousAt.comp ((scalar_cont ht).prodMk cf)
      apply (aux _).mpr h
      simpa only [Function.comp_def,f,Homeomorph.symm_apply_apply] using cp
  intro cp
  by_cases m : p x ∈ range e
  · obtain ⟨z,hz⟩ := m
    let : Nonempty (Edge k q R) := ⟨z⟩
    let q' := Function.invFun e ∘ p
    let q'' := fun y => onEdge B g hr (t y) (q' y)
    have eq : e ∘ q' =ᶠ[𝓝 x] p := by
      filter_upwards [cp (oe.1.isOpen_range.mem_nhds (show p x ∈ range e from ⟨z,hz⟩))]
        with y hy
      exact Function.invFun_eq hy
    have eq' : e ∘ q'' =ᶠ[𝓝 x] f := eq.mono fun y hy =>
      (H.act _ _).symm.trans (congrArg (H.map (t y)) hy)
    have hs := path_plot B g reg (w := fun y => (q' y).2.val) ht
      (eq.mono fun y hy => side y _ hy)
    have he : ambient edgeData s q' x ↔ ambient edgeData s q'' x := by
      rw [edge_ambient,edge_ambient]
      exact and_congr_right fun _ => and_congr_right fun _ => hs
    have hc := (oe.2 _ _ s q' x rfl).symm.trans
      (he.trans (oe.2 _ _ s q'' x rfl))
    exact ⟨fun h => charts_congr (hc.mp (charts_congr h eq.symm)) eq',
      fun h => charts_congr (hc.mpr (charts_congr h eq'.symm)) eq⟩
  · have eq : f =ᶠ[𝓝 x] p := (cp.eventually (H.fixed_near oe.1 m)).mono fun _ h => h _
    exact ⟨fun h => charts_congr h eq.symm, fun h => charts_congr h eq⟩

def shift (g : Change r) (oe : openProduct (ambient edgeData) (charts M.smooth) e)
    (hr : r < R) : EndIsotopy M := by
  let H := lift (Base.identity r) g M oe.1 hr
  have reg : RegularOn (Base.identity r) univ := by
    intro a _
    exact ⟨id,contDiff_id,by simp,Eventually.of_forall fun _ _ => rfl⟩
  exact ⟨H.map,H.start,H.cont,H.back,fun _ _ _ h => H.plots oe reg h
    (fun _ _ _ => mem_univ _)⟩

theorem centering (U : EdgeParam T) (c : Corrects T K) (hu : U.regular K)
    (cover : C.outgoing.map ⁻¹' range (edge T.step.glue.rounding) =
      C.outgoing.map ⁻¹' range T.step.glue.rounding.chart)
    (B : Base T.step.glue.rounding.support)
    (eq : ∀ x, B.f x = boundaryCoord T.step.glue.rounding x)
    (pos : RegularOn B (Ico 0 T.step.glue.rounding.radius))
    (neg : RegularOn B (Ioc (-T.step.glue.rounding.radius) 0)) :
    Nonempty (Centering T K) := by
  let S := T.step.glue.rounding
  let e := K ∘ U.j
  have oe : openProduct (ambient edgeData) (charts M.smooth) e := hu
  have b : |B.f 0| < S.support := by
    have l := B.f.strictMono (neg_lt_zero.mpr S.pos)
    have u := B.f.strictMono S.pos
    rw [B.outside _ (by rw [abs_neg]; exact le_abs_self _)] at l
    rw [B.outside _ (le_abs_self _)] at u
    exact abs_lt.mpr ⟨l,u⟩
  obtain ⟨g,hg⟩ := move_zero _ b
  let H := lift B g M oe.1 S.small
  let G := lift (Base.identity S.support) g M oe.1 S.small
  let w := fun p : Edge k q S.radius =>
    ((p.1,⟨_,stays B.outside S.small p.2⟩) : Edge k q S.radius)
  have ew (p : Edge k q S.radius) : e (w p) = U.j p := by
    apply out_inj T
    exact (c.along _ (w p) p (U.eqn _) rfl (eq _)).trans (U.eqn _).symm
  have sw : Function.Surjective w := by
    intro p
    have h (x : ℝ) (hx : S.support ≤ |x|) : B.f.symm x = x :=
      B.f.symm_apply_eq.mpr (B.outside x hx).symm
    exact ⟨(p.1,⟨_,stays h S.small p.2⟩),Prod.ext rfl (Subtype.ext (B.f.apply_symm_apply _))⟩
  have side (p : Edge k q S.radius) :
      (e p ∈ range T.step.endMap.keep ↔ B.f 0 ≤ p.2.val) ∧
      (e p ∈ range T.step.endMap.insert ↔ p.2.val ≤ B.f 0) := by
    obtain ⟨p,rfl⟩ := sw p
    rw [ew]
    exact ⟨(U.sides p).1.trans B.f.le_iff_le.symm,(U.sides p).2.trans B.f.le_iff_le.symm⟩
  have fixed (t : ℝ) (p : Edge k q S.radius) (hp : p.2.val = B.f 0) :
      H.map t (e p) = e p := by
    rw [H.act]
    apply congrArg e
    refine Prod.ext rfl (Subtype.ext ?_)
    change path B g t p.2.val = p.2.val
    rw [hp,path_center B g hg]
  have keep (t : ℝ) (y : M.X) :
      H.map t y ∈ range T.step.endMap.keep ↔ y ∈ range T.step.endMap.keep := by
    by_cases h : y ∈ range e
    · obtain ⟨p,rfl⟩ := h
      rw [H.act,(side _).1,(side _).1]
      exact (show B.f 0 ≤ path B g t p.2.val ↔ B.f 0 ≤ p.2.val by
        simpa only [path_center B g hg] using
          ((path B g t).le_iff_le (x := B.f 0) (y := p.2.val)))
    rw [H.off _ _ h]
  have ins (t : ℝ) (y : M.X) :
      H.map t y ∈ range T.step.endMap.insert ↔ y ∈ range T.step.endMap.insert := by
    by_cases h : y ∈ range e
    · obtain ⟨p,rfl⟩ := h
      rw [H.act,(side _).2,(side _).2]
      exact (show path B g t p.2.val ≤ B.f 0 ↔ p.2.val ≤ B.f 0 by
        simpa only [path_center B g hg] using
          ((path B g t).le_iff_le (x := p.2.val) (y := B.f 0)))
    rw [H.off _ _ h]
  refine ⟨shift (M := M) g oe S.small,
    ⟨H.map,H.start,H.cont,H.back,keep,ins,?_,?_⟩,?_⟩
  · intro t z
    let p : Edge k q S.radius :=
      (z,⟨0,abs_lt.mp (by rw [abs_zero]; exact S.pos.trans S.small)⟩)
    have h : e (w p) = T.step.endMap.insert (rim z.swap) := (ew p).trans (U.center p rfl)
    rw [← h]
    exact fixed t (w p) rfl
  · intro A h m D p hp t x ht
    have inside (z : Edge k q S.radius) : B.f.symm z.2.val ∈ Ioo (-S.radius) S.radius := by
      obtain ⟨z,rfl⟩ := sw z
      change B.f.symm (B.f z.2.val) ∈ _
      rw [B.f.symm_apply_apply]
      exact z.2.property
    rcases h with rfl|rfl
    · apply H.plots oe pos ht
      intro y z hz
      have hl := (side z).1.mp (hz.symm ▸ hp y)
      exact ⟨B.f.le_symm_apply.mpr hl,(inside z).2⟩
    · apply H.plots oe neg ht
      intro y z hz
      have hl := (side z).2.mp (hz.symm ▸ hp y)
      exact ⟨(inside z).1,B.f.symm_apply_le.mpr hl⟩
  · intro y
    change H.map 1 y = G.map 1 (K y)
    by_cases m : y ∈ range U.j
    · obtain ⟨p,rfl⟩ := m
      change H.map 1 (U.j p) = G.map 1 (e p)
      rw [← ew p,H.act,G.act]
      apply congrArg e
      refine Prod.ext rfl (Subtype.ext ?_)
      exact (path_end B g p.2.val).trans (path_end (Base.identity S.support) g p.2.val).symm
    have no : y ∉ range e := by
      rintro ⟨z,hz⟩
      obtain ⟨p,rfl⟩ := sw z
      exact m ⟨p,(ew p).symm.trans hz⟩
    have fix : K y = y := by
      apply c.away
      change y ∉ C.outgoing.map ⁻¹' range _
      rw [← cover]
      rintro ⟨p,hp⟩
      exact m ⟨p,out_inj T ((U.eqn p).trans hp)⟩
    rw [fix,H.off _ _ no,G.off _ _ no]

/-- It suffices to know regularity on compact one-sided subintervals.
The auxiliary smooth extension need only agree locally on that side. -/
theorem half_regular (B : Base r) (R : ℝ)
    (h : ∀ a b : ℝ, -R < a → a < b → b < R → (b ≤ 0 ∨ 0 ≤ a) →
      RegularOn B (Icc a b)) :
    RegularOn B (Ico 0 R) ∧ RegularOn B (Ioc (-R) 0) := by
  constructor
  · intro a ha
    obtain ⟨b,ab,br⟩ := exists_between ha.2
    obtain ⟨f,hf,hp,he⟩ := h 0 b (neg_lt_zero.mpr (ha.1.trans_lt ha.2))
      (ha.1.trans_lt ab) br (Or.inr le_rfl) a ⟨ha.1,ab.le⟩
    refine ⟨f,hf,hp,?_⟩
    filter_upwards [he,gt_mem_nhds ab] with y hy yl
    exact fun hm => hy ⟨hm.1,le_of_lt yl⟩
  · intro b hb
    obtain ⟨a,ra,ab⟩ := exists_between hb.1
    obtain ⟨f,hf,hp,he⟩ := h a 0 ra (ab.trans_le hb.2)
      (neg_lt_zero.mp (hb.1.trans_le hb.2)) (Or.inl le_rfl) b ⟨ab.le,hb.2⟩
    refine ⟨f,hf,hp,?_⟩
    filter_upwards [he,lt_mem_nhds ab] with y hy yl
    exact fun hm => hy ⟨le_of_lt yl,hm.2⟩

theorem centering_of_boundary (U : EdgeParam T) (c : Corrects T K) (hu : U.regular K)
    (cover : C.outgoing.map ⁻¹' range (edge T.step.glue.rounding) =
      C.outgoing.map ⁻¹' range T.step.glue.rounding.chart)
    (f : ℝ ≃o ℝ)
    (eq : ∀ x, f x = boundaryCoord T.step.glue.rounding x)
    (fix : ∀ x, T.step.glue.rounding.support ≤ |x| → boundaryCoord T.step.glue.rounding x = x)
    (plots : ∀ {n} {D : Set (ModelData.Euclidean n)} (p : D → ℝ) (y : D),
      (∀ i, |p i| < T.step.glue.rounding.radius) →
      ((∀ i, p i ≤ 0) ∨ (∀ i, 0 ≤ p i)) →
      (ambient id D p y ↔ ambient id D (boundaryCoord T.step.glue.rounding ∘ p) y))
    (positive : ∀ A : Set ℝ, (∀ y ∈ A, |y| < T.step.glue.rounding.radius) →
      ((∀ y ∈ A, y ≤ 0) ∨ (∀ y ∈ A, 0 ≤ y)) →
      ∀ y ∈ A, UniqueDiffWithinAt ℝ A y → 0 < derivWithin f A y) :
    Nonempty (Centering T K) := by
  let B : Base T.step.glue.rounding.support := ⟨f,fun x h => (eq x).trans (fix x h)⟩
  have h (a b : ℝ) (ha : -T.step.glue.rounding.radius < a) (ab : a < b)
      (hb : b < T.step.glue.rounding.radius) (side : b ≤ 0 ∨ 0 ≤ a) :
      RegularOn B (Icc a b) := by
    have w : ∀ y ∈ Icc a b, |y| < T.step.glue.rounding.radius :=
      fun _ hy => abs_lt.mpr ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩
    have s : (∀ y ∈ Icc a b, y ≤ 0) ∨ (∀ y ∈ Icc a b, 0 ≤ y) :=
      side.imp (fun he _ hy => hy.2.trans he) (fun he _ hy => he.trans hy.1)
    apply regular_of_plots B _ isCompact_Icc (uniqueDiffOn_Icc ab)
    · intro n D p y hp h
      change ambient id D (f ∘ p) y
      rw [show ⇑f = _ from funext eq]
      exact (plots p y (fun i => w _ (hp i)) (s.imp
        (fun e i => e _ (hp i)) (fun e i => e _ (hp i)))).mp h
    · exact fun y hy => positive _ w s y hy (uniqueDiffOn_Icc ab y hy)
  obtain ⟨pos,neg⟩ := half_regular B _ h
  exact centering U c hu cover B eq pos neg

end Scalar

namespace Damping
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Space (E : Type) := ℝ × E × ℝ

def spatial (F : Space E → E × ℝ) (p : Space E) : E × ℝ →L[ℝ] E × ℝ :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ (E × ℝ))

def velocity (F : Space E → E × ℝ) (p : Space E) : E × ℝ :=
  fderiv ℝ F p (1,0)

def shear (v : E × ℝ) : E × ℝ →L[ℝ] E × ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).smulRight v

def corner (p : Space E) : Space E := (p.1,p.2.1,0)

variable {F : Space E → E × ℝ} {a : ℝ} {z : E}

/-- The tangential variables may include the time of the original path.
Only the first coordinate is the interpolation fraction. -/
structure AtSeam (F : Space E → E × ℝ) (a : ℝ) (z : E) : Prop where
  nice : Nice F (a,z,0)
  fixes : ∀ᶠ p : ℝ × E in 𝓝 (a,z), F (p.1,p.2,0) = (p.2,0)
  transverse : 0 < (spatial F (a,z,0) (0,1)).2

omit [FiniteDimensional ℝ E] in
theorem plane_derivative (h : Nice F (a,z,0))
    (e : ∀ᶠ p : ℝ × E in 𝓝 (a,z), F (p.1,p.2,0) = (p.2,0)) (b : ℝ) (w : E) :
    fderiv ℝ F (a,z,0) (b,w,0) = (w,0) := by
  have h0 := hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) (a,z)
  have hs := (hasFDerivAt_snd (𝕜 := ℝ) (p := (a,z))).prodMk h0
  have hd := h.diff.hasFDerivAt.comp (a,z) (hasFDerivAt_fst.prodMk hs)
  have eq := hd.unique (hs.congr_of_eventuallyEq e)
  exact DFunLike.congr_fun eq (b,w)

omit [FiniteDimensional ℝ E] in
theorem AtSeam.injective (h : AtSeam F a z) : Function.Injective (spatial F (a,z,0)) := by
  let D := spatial F (a,z,0)
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨w,s⟩ he
  have hw : D (w,0) = (w,0) := plane_derivative h.nice h.fixes 0 w
  have eq : D (w,s) = (w,0) + s • D (0,1) := by
    rw [← hw,← map_smul,← map_add]
    simp
  have hs : s = 0 := by
    have hb := congrArg Prod.snd (eq.symm.trans he)
    change (0:ℝ) + s * (D (0,1)).2 = 0 at hb
    rw [zero_add] at hb
    exact (mul_eq_zero.mp hb).resolve_right h.transverse.ne'
  subst s
  exact hw.symm.trans he

omit [FiniteDimensional ℝ E] in
theorem AtSeam.velocity_bound (h : AtSeam F a z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 (a,z,(0:ℝ)), ‖velocity F p‖ ≤ C * |p.2.2| := by
  obtain ⟨U,ou,hu,sm⟩ := h.nice
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) (a,z,0) :=
    (sm.contDiffAt (ou.mem_nhds hu)).fderiv_right (by simp)
  have hv : ContDiffAt ℝ 1 (velocity F) (a,z,0) := hd.clm_apply contDiffAt_const
  obtain ⟨C,V,hV,lip⟩ := hv.exists_lipschitzOnWith
  have cc : Continuous (corner (E := E)) := by unfold corner; fun_prop
  have ca : ContinuousAt corner (a,z,(0:ℝ)) := cc.continuousAt
  have ht : ∀ᶠ p : Space E in 𝓝 (a,z,0),
      ∀ᶠ q : ℝ × E in 𝓝 (p.1,p.2.1), F (q.1,q.2,0) = (q.2,0) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt.eventually
      (eventually_eventually_nhds.mpr h.fixes)
  refine ⟨C,C.coe_nonneg,?_⟩
  filter_upwards [hV,ca hV,ca.eventually h.nice.near,ht] with p hp hc hn he
  have zero : velocity F (corner p) = 0 := plane_derivative hn he 1 0
  have le := lip.norm_sub_le hp hc
  rw [zero,sub_zero] at le
  have dist : ‖p - corner p‖ = |p.2.2| := by
    simp [corner,Prod.norm_def,Real.norm_eq_abs]
  rwa [dist] at le

def Safe (F : Space E → E × ℝ) (p : Space E) (ε : ℝ) : Prop :=
  Nice F p ∧ ∀ n : ℝ, |p.2.2 * n| < ε →
    Function.Injective (spatial F p + shear (n • velocity F p))

theorem AtSeam.safe (h : AtSeam F a z) :
    ∀ᶠ p : ℝ × Space E in 𝓝 (0,a,z,0), Safe F p.2 p.1 := by
  obtain ⟨C,hC,hb⟩ := h.velocity_bound
  let P : Space E := (a,z,0)
  have cd : ContinuousAt (fderiv ℝ F) P := by
    obtain ⟨U,ou,hu,sm⟩ := h.nice
    exact (sm.continuousOn_fderiv_of_isOpen ou (by simp)).continuousAt (ou.mem_nhds hu)
  have cs : ContinuousAt (spatial F) P := cd.clm_comp continuousAt_const
  have sh : Continuous (shear (E := E)) :=
    (ContinuousLinearMap.smulRightL ℝ (E × ℝ) (E × ℝ)
      (ContinuousLinearMap.snd ℝ E ℝ)).continuous
  have stable : ∀ᶠ q : Space E × (E × ℝ) in 𝓝 (P,0),
      Function.Injective (spatial F q.1 + shear q.2) := by
    have ct : ContinuousAt (fun q : Space E × (E × ℝ) => spatial F q.1 + shear q.2)
        (P,0) := (cs.comp (f := Prod.fst) (x := (P,(0 : E × ℝ))) continuousAt_fst).add (sh.comp continuous_snd).continuousAt
    apply ct.eventually (p := fun L : E × ℝ →L[ℝ] E × ℝ => Function.Injective L)
    apply ContinuousLinearMap.isOpen_injective.eventually_mem
    have e : shear (0 : E × ℝ) = 0 := by ext <;> simp [shear]
    change Function.Injective (spatial F P + shear (0 : E × ℝ))
    rw [e,add_zero]
    exact h.injective
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp stable
  have c2 : ContinuousAt (@Prod.snd ℝ (Space E)) (0,P) := continuousAt_snd
  have c1 : ContinuousAt (fun p : ℝ × Space E => C*p.1) (0,P) :=
    continuousAt_const.mul continuousAt_fst
  filter_upwards [c2.eventually hb,c2.eventually h.nice.near,
    c2 (Metric.ball_mem_nhds P hd),c1 (gt_mem_nhds (show C * (0:ℝ) < δ by simpa))]
    with p hp hn hdist hc
  refine ⟨hn,fun n hsmall => hδ (y := (p.2,n • velocity F p.2)) ?_⟩
  rw [Prod.dist_eq,max_lt_iff,dist_zero_right,norm_smul,Real.norm_eq_abs]
  refine ⟨hdist,?_⟩
  calc
    _ ≤ |n| * (C * |p.2.2.2|) := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ = C * |p.2.2.2 * n| := by rw [abs_mul]; ring
    _ ≤ C * p.1 := mul_le_mul_of_nonneg_left hsmall.le hC
    _ < δ := hc

theorem uniform {K : Set (ℝ × E)} (hc : IsCompact K)
    (h : ∀ p ∈ K, AtSeam F p.1 p.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ∀ s : ℝ, |s| < δ → Safe F (p.1,p.2,s) δ := by
  have he : ∀ᶠ q : ℝ × ℝ in 𝓝 (0,0), ∀ p ∈ K, Safe F (p.1,p.2,q.2) q.1 := by
    apply hc.eventually_forall_of_forall_eventually
    intro p hp
    have ct : Continuous (fun y : (ℝ × ℝ) × ℝ × E =>
        (y.1.1,y.2.1,y.2.2,y.1.2)) := by fun_prop
    exact (ct.continuousAt (x := (((0,0) : ℝ × ℝ),p))).eventually (h p hp).safe
  obtain ⟨d,hd,step⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨d/2,half_pos hd,fun p hp s hs => step (y := (d/2,s)) ?_ p hp⟩
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
    abs_of_pos (half_pos hd)]
  exact ⟨half_lt_self hd,hs.trans (half_lt_self hd)⟩

def applyWeight (F : Space E → E × ℝ) (χ : ℝ → ℝ) (p : E × ℝ) : E × ℝ :=
  F (χ p.2,p)

omit [FiniteDimensional ℝ E] in
theorem Safe.differential {χ : ℝ → ℝ} {p : E × ℝ} {ε : ℝ}
    (h : Safe F (χ p.2,p) ε) (hc : ContDiff ℝ ∞ χ)
    (hs : |p.2 * deriv χ p.2| < ε) :
    Function.Injective (fderiv ℝ (applyWeight F χ) p) := by
  have dc := ((hc.differentiable (by simp)) p.2).hasDerivAt.hasFDerivAt
  have dg := (dc.comp p hasFDerivAt_snd).prodMk (hasFDerivAt_id _)
  have dd := h.1.diff.hasFDerivAt.comp (f := fun x : E × ℝ => (χ x.2,x)) p dg
  have eq : fderiv ℝ (applyWeight F χ) p =
      spatial F (χ p.2,p) + shear (deriv χ p.2 • velocity F (χ p.2,p)) := by
    erw [dd.fderiv]
    apply ContinuousLinearMap.ext
    intro y
    let D := fderiv ℝ F (χ p.2,p)
    change D (y.2 * deriv χ p.2,y) = D (0,y) + y.2 • (deriv χ p.2 • D (1,0))
    rw [← map_smul,← map_smul,← map_add]
    simp
  rw [eq]
  exact h.2 _ hs

theorem Safe.inverse {χ : ℝ → ℝ} {p : E × ℝ} {ε : ℝ}
    (h : Safe F (χ p.2,p) ε) (hc : ContDiff ℝ ∞ χ)
    (hs : |p.2 * deriv χ p.2| < ε) :
    ∃ j : OpenPartialHomeomorph (E × ℝ) (E × ℝ), p ∈ j.source ∧
      (j : E × ℝ → E × ℝ) = applyWeight F χ ∧ ContDiffOn ℝ ∞ j.symm j.target := by
  have nice : Nice (applyWeight F χ) p :=
    h.1.comp (f := fun x : E × ℝ => (χ x.2,x)) ((Nice.of_global (hc.comp contDiff_snd)).pair (Nice.of_global contDiff_id))
  obtain ⟨U,ou,hu,sm⟩ := nice
  exact JointTopology.Surgery.Radial.smoothInverse ou sm hu (h.differential hc hs)

omit [FiniteDimensional ℝ E] in
/-- Normal derivative detected by a single inward ray, allowing either sign
for the choice of half. The ambient inverse only needs to invert this ray
and fix the central plane. -/
theorem normal_positive {H G : E × ℝ → E × ℝ} {b : ℝ} (hb : b ≠ 0)
    (h : DifferentiableAt ℝ H (z,0)) (g : DifferentiableAt ℝ G (z,0))
    (hz : H (z,0) = (z,0))
    (fix : ∀ᶠ y in 𝓝 z, G (y,0) = (y,0))
    (inv : ∀ᶠ s in 𝓝[≥] (0:ℝ), G (H (z,b*s)) = (z,b*s))
    (sign : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ b * (H (z,b*s)).2) :
    0 < (fderiv ℝ H (z,0) (0,1)).2 := by
  let D := fderiv ℝ H (z,0)
  let L := fderiv ℝ G (z,0)
  let ray := fun s : ℝ => (z,b*s)
  have r0 : ray 0 = (z,0) := by simp [ray]
  have dr : HasDerivAt ray (0,b) 0 := by
    simpa [ray] using (hasDerivAt_const (0:ℝ) z).prodMk ((hasDerivAt_id' (0:ℝ)).const_mul b)
  have dh : HasFDerivAt H D (ray 0) := by rw [r0]; exact h.hasFDerivAt
  have dg : HasFDerivAt G L ((H ∘ ray) 0) := by
    rw [Function.comp_apply,r0,hz]; exact g.hasFDerivAt
  have out := dh.comp_hasDerivAt 0 dr
  have einv : (G ∘ (H ∘ ray)) =ᶠ[𝓝[≥] (0:ℝ)] ray := inv
  have comp : HasDerivWithinAt ray (L (D (0,b))) (Ici 0) 0 :=
    (dg.comp_hasDerivAt 0 out).hasDerivWithinAt.congr_of_eventuallyEq
      einv.symm (einv.eq_of_nhdsWithin self_mem_Ici).symm
  have eq : L (D (0,b)) = (0,b) :=
    (comp.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      (dr.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _))
  have ds : D (0,b) = b • D (0,1) := by rw [← map_smul]; simp
  have nonneg : 0 ≤ b * (D (0,b)).2 := by
    have os : HasDerivAt (fun s => (H (ray s)).2) (D (0,b)).2 0 :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := ℝ)).comp_hasDerivAt (0:ℝ) out
    have slope := hasDerivWithinAt_iff_tendsto_slope.mp
      ((os.const_mul b).hasDerivWithinAt (s := Ici 0))
    rw [Ici_sdiff_left] at slope
    apply ge_of_tendsto slope
    filter_upwards [self_mem_nhdsWithin,sign] with s hs hpos
    rw [slope_def_field]
    simp only [r0,hz,mul_zero,sub_zero]
    exact div_nonneg hpos (le_of_lt hs)
  have le : 0 ≤ (D (0,1)).2 := by
    rw [ds] at nonneg
    change 0 ≤ b * (b * (D (0,1)).2) at nonneg
    rw [← mul_assoc] at nonneg
    exact nonneg_of_mul_nonneg_right nonneg (mul_self_pos.mpr hb)
  apply le.lt_of_ne
  intro hzero
  let w := (D (0,b)).1
  have zero : D (0,b) = (w,0) := by
    refine Prod.ext rfl ?_
    rw [ds]
    change b * (D (0,1)).2 = 0
    rw [← hzero,mul_zero]
  have di := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0:ℝ) z)
  have he : L (w,0) = (w,0) :=
    DFunLike.congr_fun ((g.hasFDerivAt.comp z di).unique (di.congr_of_eventuallyEq fix)) w
  rw [zero,he] at eq
  exact hb (congrArg Prod.snd eq.symm)

omit [FiniteDimensional ℝ E] in
theorem of_interpolation {H : E × ℝ → E × ℝ} {b : ℝ}
    (h : Nice F (a,z,0))
    (fix : ∀ᶠ p : ℝ × E in 𝓝 (a,z), F (p.1,p.2,0) = (p.2,0))
    (hb : b ∈ Icc (0:ℝ) 1) (sm : DifferentiableAt ℝ H (z,0))
    (hp : 0 < (fderiv ℝ H (z,0) (0,1)).2)
    (height : ∀ᶠ s in 𝓝 (0:ℝ), (F (a,z,s)).2 = (1-b)*s + b*(H (z,s)).2) :
    AtSeam F a z := by
  refine ⟨h,fix,?_⟩
  have di := (hasDerivAt_const (0:ℝ) z).prodMk (hasDerivAt_id' (0:ℝ))
  have dj := (hasDerivAt_const (0:ℝ) a).prodMk di
  have lhs : HasDerivAt (fun s => (F (a,z,s)).2) (spatial F (a,z,0) (0,1)).2 0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := ℝ)).comp_hasDerivAt (0:ℝ) (h.diff.hasFDerivAt.comp_hasDerivAt
      (f := fun s => (a,z,s)) 0 dj)
  have dh : HasDerivAt (fun s => (H (z,s)).2) (fderiv ℝ H (z,0) (0,1)).2 0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := ℝ)).comp_hasDerivAt (0:ℝ) (sm.hasFDerivAt.comp_hasDerivAt (f := fun s => (z,s)) 0 di)
  have rhs := ((hasDerivAt_id' (0:ℝ)).const_mul (1-b)).add (dh.const_mul b)
  have e := lhs.unique (rhs.congr_of_eventuallyEq height)
  rw [e,mul_one]
  rcases hb.1.eq_or_lt with he|he
  · simp [← he]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hb.2) (mul_pos he hp)

/-- Choose one width and one weight for finitely many chart extensions.
The two one-sided extensions and the smooth endpoint extension can therefore
use the very same interpolation on their common domains. -/
theorem common_weight {ι : Type} [Fintype ι] [Nonempty ι]
    {K : Set E} (hc : IsCompact K) (G : ι → Space E → E × ℝ)
    (h : ∀ i a, a ∈ Icc (0:ℝ) 1 → ∀ z ∈ K, AtSeam (G i) a z)
    (r : ℝ) (hr : 0 < r) :
    ∃ (ρ : ℝ) (χ : ℝ → ℝ), 0 < ρ ∧ ρ < r ∧ ContDiff ℝ ∞ χ ∧
      (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧ (∀ᶠ x in 𝓝 (0:ℝ), χ x = 0) ∧
      (∀ x, ρ ≤ |x| → χ x = 1) ∧
      ∀ i z, z ∈ K → ∀ s : ℝ, |s| ≤ ρ →
        Nice (applyWeight (G i) χ) (z,s) ∧
        ∃ j : OpenPartialHomeomorph (E × ℝ) (E × ℝ), (z,s) ∈ j.source ∧
          (j : E × ℝ → E × ℝ) = applyWeight (G i) χ ∧ ContDiffOn ℝ ∞ j.symm j.target := by
  choose δ hd hδ using fun i =>
    uniform (F := G i) (isCompact_Icc.prod hc) (fun p hp => h i _ hp.1 _ hp.2)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  obtain ⟨ρ,hρ,lt⟩ := exists_between (lt_min hr (hd i))
  obtain ⟨χ,sm,range,zero,one,small⟩ := slow_cutoff ρ (δ i) hρ (hd i)
  refine ⟨ρ,χ,hρ,lt_min_iff.mp lt |>.1,sm,range,zero,one,?_⟩
  intro j z hz s hs
  have le := hi j (Finset.mem_univ _)
  have safe := hδ j (χ s,z) ⟨range _,hz⟩ s
    (hs.trans_lt ((lt_min_iff.mp lt).2.trans_le le))
  exact ⟨safe.1.comp (f := fun x : E × ℝ => (χ x.2,x))
    ((Nice.of_global (sm.comp contDiff_snd)).pair (Nice.of_global contDiff_id)),
    safe.inverse sm ((small _).trans_le le)⟩

end Damping

def lastTime (t : ℝ) := Real.smoothTransition (3*t-2)

theorem stages (t : ℝ) : (∀ᶠ s in 𝓝 t, lastTime s = 0) ∨
    (∀ᶠ s in 𝓝 t, firstTime s = 1) := by
  rcases lt_or_ge t (2/3) with h|h
  · left
    filter_upwards [gt_mem_nhds h] with s hs
    exact Real.smoothTransition.zero_of_nonpos (by change s < 2/3 at hs; linarith)
  right
  filter_upwards [lt_mem_nhds (show 1/3 < t by linarith)] with s hs
  exact Real.smoothTransition.one_of_one_le (by change 1/3 < s at hs; linarith)


theorem LocalTrack.congr {f g : ℝ → M.X → M.X} {u : ℝ × M.X}
    (h : LocalTrack M f u) (he : ∀ᶠ y in 𝓝 u, g y.1 y.2 = f y.1 y.2) :
    LocalTrack M g u := by
  obtain ⟨j,hj,ej⟩ := h.model
  refine ⟨⟨j,hj,?_⟩,?_⟩
  · filter_upwards [he,ej] with y hy e
    rwa [hy]
  · intro m s t p x hu ht hp
    have e : (fun y => g (t y) (p y)) =ᶠ[𝓝 x] (fun y => f (t y) (p y)) := by
      rw [← hu] at he
      exact ((scalar_cont ht).prodMk hp).eventually he
    exact (h.plots t p x hu ht hp).trans
      ⟨fun a => charts_congr a e.symm,fun a => charts_congr a e⟩

theorem LocalTrack.identity (M : Closed.{u} d) (u : ℝ × M.X) :
    LocalTrack M (fun _ x => x) u :=
  ⟨⟨(Homeomorph.refl _).toOpenPartialHomeomorph,trivial,Eventually.of_forall fun _ => rfl⟩,
    fun _ _ _ _ _ _ => Iff.rfl⟩

variable {R : Replacement a M}

def motionTrack (B : Sharp.Motion R) (τ : ℝ → ℝ) (c : Continuous τ) :
    (ℝ × M.X) ≃ₜ (ℝ × M.X) where
  toFun y := (y.1,B.path (τ y.1) y.2)
  invFun y := (y.1,(B.path (τ y.1)).symm y.2)
  left_inv _ := Prod.ext rfl ((B.path _).symm_apply_apply _)
  right_inv _ := Prod.ext rfl ((B.path _).apply_symm_apply _)
  continuous_toFun := continuous_fst.prodMk (B.cont.comp ((c.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk (B.back.comp ((c.comp continuous_fst).prodMk continuous_snd))

theorem LocalTrack.off_separator (B : Sharp.Motion R) (τ : ℝ → ℝ) (c : ContDiff ℝ ∞ τ)
    (u : ℝ × M.X) (outside : ∀ z : Rim k q, u.2 ≠ R.insert (rim z.swap)) :
    LocalTrack M (fun t x => B.path (τ t) x) u := by
  classical
  have cover (y : M.X) : y ∈ range R.keep ∨ y ∈ range R.insert := by
    obtain ⟨p,rfl⟩ := R.quotientMap.surjective y
    cases p with
    | inl p => exact Or.inl ⟨p,rfl⟩
    | inr p => exact Or.inr ⟨p,rfl⟩
  have piece : ∃ S, (S = range R.keep ∨ S = range R.insert) ∧ S ∈ 𝓝 u.2 := by
    obtain ⟨ck,ci⟩ := pieces_closed R
    by_cases h : u.2 ∈ range R.insert
    · have n : u.2 ∉ range R.keep := by
        rintro ⟨w,hw⟩
        obtain ⟨v,hv⟩ := h
        obtain ⟨z,_,rfl⟩ := (R.meet w v).mp (hw.trans hv.symm)
        exact outside z hv.symm
      exact ⟨_,Or.inr rfl,mem_of_superset (ck.isOpen_compl.mem_nhds n)
        fun y hy => (cover y).resolve_left hy⟩
    exact ⟨_,Or.inl rfl,mem_of_superset (ci.isOpen_compl.mem_nhds h)
      fun y hy => (cover y).resolve_right hy⟩
  obtain ⟨S,hS,hs⟩ := piece
  refine ⟨⟨(motionTrack B τ c.continuous).toOpenPartialHomeomorph,trivial,
    Eventually.of_forall fun _ => rfl⟩,?_⟩
  intro m s t p x hu ht hp
  subst u
  let l := fun y => if p y ∈ S then p y else p x
  have ml (y) : l y ∈ S := by
    unfold l
    split
    · assumption
    · exact mem_of_mem_nhds hs
  have e : l =ᶠ[𝓝 x] p := by
    filter_upwards [hp hs] with y hy
    exact ite_eq_left hy
  have ts : ambient id s (τ ∘ t) x :=
    JointTopology.Surgery.Radial.ambient_comp ht isOpen_univ (mem_univ _) c.contDiffOn
  have h := B.plots S hS l ml _ x ts
  have eq : (fun y => B.path (τ (t y)) (l y)) =ᶠ[𝓝 x] (fun y => B.path (τ (t y)) (p y)) :=
    e.mono fun y hy => congrArg (B.path _) hy
  exact ⟨fun a => charts_congr (h.mp (charts_congr a e.symm)) eq,
    fun a => charts_congr (h.mpr (charts_congr a eq.symm)) e⟩

theorem isotopy_of_local (M : Closed.{u} d) (f : ℝ → M.X → M.X)
    (start : ∀ x, f 0 x = x) (loc : ∀ p, LocalTrack M f p) :
    ∃ I : EndIsotopy M, ∀ t x, I.path t x = f t x := by
  apply isotopy_of_track M f start
  · apply IsLocalHomeomorph.mk
    intro p
    obtain ⟨j,hj,he⟩ := (loc p).model
    obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp he
    exact ⟨j.restrOpen U op,⟨hj,mem⟩,fun _ h => sub h.2⟩
  · exact fun t p x ht hp => (loc _).plots t p x rfl ht hp


/-- A repair in the seam chart suffices. Outside the chosen closed strip
the given motion supplies the local model. -/
theorem smooth_of_strip (B : Sharp.Motion R) (ρ : ℝ) (hp : 0 < ρ) (hr : ρ < R.width)
    (f : ℝ → M.X → M.X)
    (start : ∀ x, f 0 x = x) (finish : ∀ x, f 1 x = B.path 1 x)
    (inside : ∀ t (p : Edge k q R.width), |p.2.val| ≤ ρ → LocalTrack M f (t,R.seam p))
    (outside : ∀ t x, x ∉ R.seam '' {p | |p.2.val| ≤ ρ} → f t x = B.path (firstTime t) x) :
    ∃ I : EndIsotopy M, ∀ x, I.path 1 x = B.path 1 x := by
  let A := R.seam '' {p | |p.2.val| ≤ ρ}
  have cl : IsClosed A := by
    have e : A = R.seam '' (univ ×ˢ (Subtype.val ⁻¹' Icc (-ρ) ρ)) := by
      apply congrArg (R.seam '' ·)
      ext p
      exact ⟨fun h => ⟨mem_univ _,abs_le.mp h⟩,fun h => abs_le.mpr h.2⟩
    rw [e]
    exact Scalar.strip_closed (M := M) hr R.product.1
  have loc : ∀ p, LocalTrack M f p := by
    rintro ⟨t,x⟩
    by_cases h : x ∈ A
    · obtain ⟨p,hp',rfl⟩ := h
      exact inside t p hp'
    have sep (z : Rim k q) : x ≠ R.insert (rim z.swap) := by
      intro e
      let p : Edge k q R.width :=
        (z,⟨0,abs_lt.mp (by rw [abs_zero]; exact R.pos)⟩)
      exact h ⟨p,show |(0:ℝ)| ≤ ρ by rw [abs_zero]; exact hp.le,(R.center p rfl).trans e.symm⟩
    have smooth : ContDiff ℝ ∞ firstTime := by unfold firstTime; fun_prop
    apply (LocalTrack.off_separator B firstTime smooth (t,x) sep).congr
    filter_upwards [(cl.isOpen_compl.preimage (continuous_snd (X := ℝ))).mem_nhds
      (show (t,x) ∈ Prod.snd ⁻¹' Aᶜ from h)] with p m
    exact outside _ _ m
  obtain ⟨I,hi⟩ := isotopy_of_local M f start loc
  exact ⟨I,fun x => (hi 1 x).trans (finish x)⟩

theorem centering_exists (T : Trace a C) (c : Corrects T K) (z : Rim k q) :
    Nonempty (Centering T K) ∧ ∃ U : EdgeParam T, U.regular K := by
  obtain ⟨j,ej,hj,h0,hs⟩ := edge_seam T
  let U : EdgeParam T := ⟨j,ej,hj,h0,hs⟩
  have hu : U.regular K := c.seam j ej hj
  refine ⟨?_,U,hu⟩
  exact Scalar.centering_of_boundary U c hu (edge_range T) (boundaryOrder _)
    (boundaryOrder_apply _) (boundary_fixed _) (boundary_coord_plots T z)
    (fun A hw side => (boundary_regular T z A hw side).2.2)

theorem alignment_of_smoothing
    (smooth : ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q}
      {R : Replacement a M}, (B : Sharp.Motion R) →
      (∀ x, matchesAt (charts M.smooth) (charts M.smooth) (B.path 1) x) →
      ∃ I : EndIsotopy M, ∀ x, I.path 1 x = B.path 1 x) :
    alignCorrectedType.{u} := by
  intro d k q L M a C D hk hq T Z hkeep hins K J ck cj
  obtain ⟨A⟩ := Sharp.align hk hq T Z hkeep hins
  have sphere (n : ℕ) (hn : 0 < n) : Nonempty (HandleData.Sphere n) :=
    ⟨⟨EuclideanSpace.single (⟨0,hn⟩ : Fin n) (1 : ℝ), by simp⟩⟩
  obtain ⟨x⟩ := sphere k hk
  obtain ⟨y⟩ := sphere q hq
  obtain ⟨⟨P⟩,U,hu⟩ := centering_exists T ck (x,y)
  obtain ⟨⟨Q⟩,V,hv⟩ := centering_exists Z cj (x,y)
  have hf := corrected_smooth A hkeep hins U V K J hu hv ck.halves cj.halves
  obtain ⟨I,e⟩ := smooth _ (centered_smooth A hkeep hins P Q hf)
  obtain ⟨B,hb⟩ := undo_centering A hkeep hins P Q I e
  obtain ⟨F,sm,fix,act⟩ := extendEnd Z B
  obtain ⟨H,hH⟩ := correctedCoordinates A K J F sm fix
    (fun w => (act w).trans (congrArg D.outgoing.map (hb w)))
  exact ⟨H,A.r,A.pos,hH⟩

namespace Strip
open Sharp

def join {r : ℝ} (a : unitInterval) (p y : Edge k q r) : Edge k q r :=
  (rimBlend a p.1 y.1, ⟨blend a p.2.val y.2.val,
    convex_Ioo (-r) r p.2.property y.2.property (sub_nonneg.mpr a.property.2)
      a.property.1 (sub_add_cancel _ _)⟩)

theorem join_one {r : ℝ} (a : unitInterval) (h : a.val = 1) (p y : Edge k q r) :
    join a p y = y := by
  apply Prod.ext
  · simp [join,rimBlend,h]
  · apply Subtype.ext
    simp [join,h,blend]

theorem join_self {r : ℝ} (a : unitInterval) (p : Edge k q r) : join a p p = p := by
  apply Prod.ext
  · simp [join,rimBlend,sphereBlend_self]
  · apply Subtype.ext
    simp [join,blend]; ring

def fraction (χ : ℝ → unitInterval) (t s : ℝ) : unitInterval :=
  ⟨(1-lastTime t)*(χ s).val + lastTime t,
    by
      have h : lastTime t ∈ Icc (0:ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
      refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (χ s).property.1) h.1,?_⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr (χ s).property.2)]⟩

open Classical in
def patch (B : Motion R) (χ : ℝ → unitInterval) (t : ℝ) (x : M.X) : M.X :=
  if h : x ∈ range R.seam then
    if e : B.path (firstTime t) x ∈ range R.seam then
      R.seam (join (fraction χ t h.choose.2.val) h.choose e.choose)
    else B.path (firstTime t) x
  else B.path (firstTime t) x

variable (B : Motion R) (χ : ℝ → unitInterval)

theorem eval (t : ℝ) (p y : Edge k q R.width)
    (e : R.seam y = B.path (firstTime t) (R.seam p)) :
    patch B χ t (R.seam p) = R.seam (join (fraction χ t p.2.val) p y) := by
  have h := mem_range_self (f := R.seam) p
  have hy : B.path (firstTime t) (R.seam p) ∈ range R.seam := ⟨y,e⟩
  rw [patch,dite_eq_left h,dite_eq_left hy,R.product.1.injective h.choose_spec,
    R.product.1.injective (hy.choose_spec.trans e.symm)]

theorem full (t : ℝ) (x : M.X)
    (h : ∀ p, R.seam p = x → (fraction χ t p.2.val).val = 1) :
    patch B χ t x = B.path (firstTime t) x := by
  unfold patch
  split
  next hx =>
    split
    next hy => rw [join_one _ (h _ hx.choose_spec),hy.choose_spec]
    rfl
  rfl

theorem start (t : ℝ) (ht : t ≤ 0) (x : M.X) : patch B χ t x = x := by
  have he : firstTime t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  by_cases h : x ∈ range R.seam
  · obtain ⟨p,rfl⟩ := h
    rw [eval B χ t p p (by rw [he,B.start]),join_self]
  rw [full B χ t x (fun p hp => (h ⟨p,hp⟩).elim),he,B.start]

theorem finish (t : ℝ) (ht : 1 ≤ t) (x : M.X) : patch B χ t x = B.path 1 x := by
  have he : firstTime t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hl : lastTime t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [full B χ t x (by intros; simp [fraction,hl]),he]

theorem smooth (hf : ∀ x, matchesAt (charts M.smooth) (charts M.smooth) (B.path 1) x)
    {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < R.width) (one : ∀ s, ρ ≤ |s| → (χ s).val = 1)
    (inside : ∀ t ∈ Icc (0:ℝ) 1, ∀ p : Edge k q R.width, |p.2.val| ≤ ρ →
      LocalTrack M (patch B χ) (t,R.seam p)) :
    ∃ I : EndIsotopy M, ∀ x, I.path 1 x = B.path 1 x := by
  apply smooth_of_strip B ρ hp hr (patch B χ) (start B χ 0 le_rfl) (finish B χ 1 le_rfl)
  · intro t p h
    rcases lt_or_ge t 0 with ht|ht
    · apply (LocalTrack.identity M _).congr
      filter_upwards [continuousAt_fst.eventually (gt_mem_nhds ht)] with y hy
      exact start B χ y.1 (le_of_lt hy) y.2
    rcases le_or_gt t 1 with h1|h1
    · exact inside t ⟨ht,h1⟩ p h
    have loc : LocalTrack M (fun _ x => B.path 1 x) (t,R.seam p) :=
      ⟨⟨((Homeomorph.refl ℝ).prodCongr (B.path 1)).toOpenPartialHomeomorph,
        trivial,Eventually.of_forall fun _ => rfl⟩,fun _ v x _ _ _ => hf _ _ _ v x rfl⟩
    apply loc.congr
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h1)] with y hy
    exact finish B χ y.1 (le_of_lt hy) y.2
  · intro t x h
    apply full
    intro p e
    have ht : ρ ≤ |p.2.val| := le_of_not_ge fun hn => h ⟨p,hn,e⟩
    simp [fraction,one _ ht]

end Strip
namespace Strip
open Sharp JointTopology.Surgery.Radial
theorem uniform (B : Motion R) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R.width ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ p : Edge k q R.width,
      |p.2.val| ≤ δ → B.path t (R.seam p) ∈ range R.seam := by
  let : CompactSpace (HandleData.Sphere k) := sphereCompact
  let : CompactSpace (HandleData.Sphere q) := sphereCompact
  let z : Ioo (-R.width) R.width := ⟨0,neg_lt_zero.mpr R.pos,R.pos⟩
  let f := fun w : (ℝ × Rim k q) × Ioo (-R.width) R.width =>
    B.path w.1.1 (R.seam (w.1.2,w.2))
  have cf : Continuous f := B.cont.comp (by
    exact continuous_fst.fst.prodMk (R.product.1.continuous.comp
      (continuous_fst.snd.prodMk continuous_snd)))
  have sub : (Icc (0:ℝ) 1 ×ˢ (univ : Set (Rim k q))) ×ˢ {z} ⊆ f ⁻¹' range R.seam := by
    rintro ⟨⟨t,y⟩,s⟩ ⟨_,hs⟩
    obtain rfl : s = z := hs
    change B.path t (R.seam (y,z)) ∈ range R.seam
    exact ⟨(y,z),by rw [R.center _ rfl,B.fixed]⟩
  obtain ⟨U,V,_,o,hu,hv,h⟩ := generalized_tube_lemma (isCompact_Icc.prod isCompact_univ)
    isCompact_singleton (R.product.1.isOpen_range.preimage cf) sub
  obtain ⟨ε,he,m⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (hv (mem_singleton z)))
  obtain ⟨δ,hd,lt⟩ := exists_between (lt_min he R.pos)
  refine ⟨δ,hd,(lt_min_iff.mp lt).2,fun t ht p hp =>
    @h ((t,p.1),p.2) ⟨hu ⟨ht,mem_univ _⟩,m ?_⟩⟩
  change dist p.2.val (0:ℝ) < ε
  rw [Real.dist_eq,sub_zero]
  exact hp.trans_lt (lt_min_iff.mp lt).1

def Represents (B : Motion R) (τ : ℝ → ℝ) (S : Set ℝ) (F : Total k q → Total k q) :=
  ∀ t ∈ Icc (-1:ℝ) 2, ∀ p : Edge k q R.width, p.2.val ∈ S →
    ∃ y : Edge k q R.width, R.seam y = B.path (τ t) (R.seam p) ∧
      F (pack t p) = pack t y

theorem extension (B : Motion R) (τ : ℝ → ℝ) (S : Set ℝ)
    (hc : IsCompact S) (hs : S ⊆ Ioo (-R.width) R.width)
    (stay : ∀ t ∈ Icc (-1:ℝ) 2, ∀ p : Edge k q R.width, p.2.val ∈ S →
      B.path (τ t) (R.seam p) ∈ range R.seam)
    (plots : ∀ {n} {D : Set (ModelData.Euclidean n)} (t : D → ℝ)
      (p : D → Edge k q R.width) (x : D), (∀ i, (p i).2.val ∈ S) →
      ambient id D t x → charts M.smooth D (R.seam ∘ p) x →
      charts M.smooth D (fun i => B.path (τ (t i)) (R.seam (p i))) x) :
    ∃ F : Total k q → Total k q, ContDiff ℝ ∞ F ∧ Represents B τ S F := by
  let : CompactSpace (HandleData.Sphere k) := sphereCompact
  let : CompactSpace (HandleData.Sphere q) := sphereCompact
  let X := Icc (-1:ℝ) 2 ×ˢ ((univ : Set (Rim k q)) ×ˢ
    ((Subtype.val : Ioo (-R.width) R.width → ℝ) ⁻¹' S))
  have sub : S ⊆ range (Subtype.val : Ioo (-R.width) R.width → ℝ) :=
    fun s h => ⟨⟨s,hs h⟩,rfl⟩
  let : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_Icc.prod
    (isCompact_univ.prod (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hc sub)))
  let t := fun w : X => w.val.1
  let p := fun w : X => w.val.2
  choose y hy using fun w : X => stay (t w) w.property.1 (p w) w.property.2.2
  let i := fun w : X => pack (t w) (p w)
  have ci : Continuous i := by unfold i pack t p; fun_prop
  have inj : Function.Injective i := by
    intro u v h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    obtain ⟨ht,hz⟩ := Prod.mk.inj h1
    obtain ⟨hx,hy'⟩ := Prod.mk.inj hz
    exact Subtype.ext (Prod.ext ht (Prod.ext (Prod.ext (Subtype.ext hx)
      (Subtype.ext hy')) (Subtype.ext h2)))
  obtain ⟨F,dF,hF⟩ := extendPlot i ci inj (fun w => pack (t w) (y w)) (by
    intro n D v x h
    have ht : ambient id D (t ∘ v) x :=
      ambient_comp h isOpen_univ (mem_univ _) contDiffOn_fst.fst
    have hv : ambient Scalar.edgeData D (p ∘ v) x := by
      rw [Scalar.edge_ambient]
      exact ⟨ambient_comp h isOpen_univ (mem_univ _) contDiffOn_fst.snd.fst,
        ambient_comp h isOpen_univ (mem_univ _) contDiffOn_fst.snd.snd,
        ambient_comp h isOpen_univ (mem_univ _) contDiffOn_snd⟩
    have m := plots (t ∘ v) (p ∘ v) x (fun j => (v j).property.2.2) ht
      ((R.product.2 _ n D _ x rfl).mp hv)
    have eq : (fun j => B.path (τ ((t ∘ v) j)) (R.seam ((p ∘ v) j))) =
        R.seam ∘ y ∘ v := funext fun j => (hy (v j)).symm
    rw [eq] at m
    obtain ⟨h1,h2,h3⟩ := (Scalar.edge_ambient (y ∘ v)).mp ((R.product.2 _ n D _ x rfl).mpr m)
    exact Scalar.ambient_pair (Scalar.ambient_pair ht (Scalar.ambient_pair h1 h2)) h3)
  refine ⟨F,dF,?_⟩
  intro u hu v hv
  let w : X := ⟨(u,v),hu,mem_univ _,hv⟩
  exact ⟨y w,hy w,hF w⟩

theorem extensions (B : Motion R)
    (hf : ∀ x, matchesAt (charts M.smooth) (charts M.smooth) (B.path 1) x) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R.width ∧
    ∀ S : Set ℝ, IsCompact S → S ⊆ Icc (-δ) δ →
      ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → (∀ t, τ t ∈ Icc (0:ℝ) 1) →
      ((∀ t, τ t = 1) ∨ (∀ s ∈ S, 0 ≤ s) ∨ (∀ s ∈ S, s ≤ 0)) →
      ∃ F : Total k q → Total k q, ContDiff ℝ ∞ F ∧ Represents B τ S F := by
  obtain ⟨δ,hd,hr,h⟩ := uniform B
  refine ⟨δ,hd,hr,?_⟩
  intro S hc hs τ dτ hτ side
  apply extension B τ S hc (fun _ m => ⟨(neg_lt_neg hr).trans_le (hs m).1,
    (hs m).2.trans_lt hr⟩) (fun t _ p hp => h _ (hτ t) p (abs_le.mpr (hs hp)))
  intro n D t p x m ht hp
  have ht' : ambient id D (τ ∘ t) x :=
    ambient_comp ht isOpen_univ (mem_univ _) dτ.contDiffOn
  rcases side with e|e|e
  · simp only [e]
    exact (hf _ n D (R.seam ∘ p) x rfl).mp hp
  · exact (B.plots _ (Or.inl rfl) (R.seam ∘ p)
      (fun i => (R.sides _).1.mpr (e _ (m i))) _ x ht').mp hp
  · exact (B.plots _ (Or.inr rfl) (R.seam ∘ p)
      (fun i => (R.sides _).2.mpr (e _ (m i))) _ x ht').mp hp

def flat (F : Total k q → Total k q) (x : Total k q) :=
  F x - F (x.1,0) + (x.1,0)

theorem flat_fixed (F : Total k q → Total k q) (z : Tang k q) :
    flat F (z,0) = (z,0) := by simp [flat]

variable {B : Motion R} {τ : ℝ → ℝ} {S : Set ℝ} {F G : Total k q → Total k q}

theorem Represents.flat (h : Represents B τ S F) (h0 : 0 ∈ S) :
    Represents B τ S (Strip.flat F) := by
  intro t ht p hp
  let w : Edge k q R.width := (p.1,⟨0,neg_lt_zero.mpr R.pos,R.pos⟩)
  obtain ⟨y,hy,fy⟩ := h t ht p hp
  obtain ⟨v,hv,fv⟩ := h t ht w h0
  have e : v = w := R.product.1.injective (hv.trans (by rw [R.center _ rfl,B.fixed]))
  subst v
  refine ⟨y,hy,?_⟩
  change F (pack t p) - F (pack t w) + pack t w = _
  rw [fv,sub_add_cancel,fy]

def center (t : ℝ) (z : Rim k q) : Tang k q := (t,z.1.val,z.2.val)

theorem normal (dF : ContDiff ℝ ∞ F) (dG : ContDiff ℝ ∞ G)
    (ff : ∀ z, F (z,0) = (z,0)) (fg : ∀ z, G (z,0) = (z,0))
    (f : Represents B τ S F) (g : Represents (Piecewise.inverse B) τ S G)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z : Rim k q)
    (b : ℝ) (hb : b ≠ 0) (hS : ∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ b*s → s ∈ S) :
    0 < (fderiv ℝ F (center t z,0) (0,1)).2 := by
  have ht' : t ∈ Icc (-1:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let ray := fun s : ℝ => (center t z,b*s)
  have c : Continuous ray := by unfold ray; fun_prop
  have cy : Tendsto (fun s => (F (ray s)).2) (𝓝 0) (𝓝 0) := by
    simpa [ray,ff] using (dF.continuous.comp c).snd.continuousAt (x := 0) |>.tendsto
  have cx : Tendsto (fun s => b*s) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_const.mul continuous_id' : Continuous (fun s : ℝ => b*s)).continuousAt
      (x := 0) |>.tendsto
  have aux : ∀ᶠ s in 𝓝[≥] (0:ℝ), G (F (ray s)) = ray s ∧ 0 ≤ b * (F (ray s)).2 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (cx hS),mem_nhdsWithin_of_mem_nhds (cy hS),
      mem_nhdsWithin_of_mem_nhds (cx (Ioo_mem_nhds (neg_lt_zero.mpr R.pos) R.pos))]
      with s hs xs ys m
    let p : Edge k q R.width := (z,⟨b*s,m⟩)
    obtain ⟨y,hy,ey⟩ := f t ht' p (xs (by rw [← mul_assoc]; exact mul_nonneg (mul_self_nonneg b) hs))
    have sign : 0 ≤ b*y.2.val := by
      rcases le_total 0 b with h|h
      · apply mul_nonneg h
        rw [← (R.sides y).1,hy,B.keep,(R.sides p).1]
        exact mul_nonneg h hs
      · apply mul_nonneg_of_nonpos_of_nonpos h
        rw [← (R.sides y).2,hy,B.insert,(R.sides p).2]
        exact mul_nonpos_of_nonpos_of_nonneg h hs
    change F (ray s) = pack t y at ey
    change 0 ≤ b * (F (ray s)).2 → (F (ray s)).2 ∈ S at ys
    rw [ey] at ys ⊢
    obtain ⟨v,hv,ev⟩ := g t ht' y (ys sign)
    change R.seam v = (B.path (τ t)).symm (R.seam y) at hv
    rw [hy,Homeomorph.symm_apply_apply] at hv
    rw [R.product.1.injective hv] at ev
    exact ⟨ev,sign⟩
  exact Damping.normal_positive hb (dF.differentiable (by simp) _)
    (dG.differentiable (by simp) _) (ff _) (Eventually.of_forall fg)
    (aux.mono fun _ h => h.1)
    ((aux.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).mono fun _ h => h.2)

end Strip
end JointTopology.RelativeTrace.Graph
