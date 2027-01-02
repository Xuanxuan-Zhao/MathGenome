import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorStages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomOrderedMotion

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open scoped OnePoint
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.OrderedSmash.Transition
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Block
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {B : BU} {P : Base B}
theorem raiseProjection (M : Realization B) (r : ℕ) (t : Times) (x : level P M.A r) (k : ℕ) :
    vector P _ _ (raiseBy (M.obj P) r t x k) = addLines M r t (vector P _ _ x) k := by
  let : T2Space B.Space := B.tower.cw.hausdorff
  let l : Over P (universal B) := ⟨P.f,fun _ => rfl⟩
  have eq (n : ℕ) (y : level P M.A n) :
      vector P _ _ y = vector (universal B) _ _ (component M l n y) := by
    rcases levelCases y with rfl|⟨p,a,h,rfl⟩
    · rw [BasedMap.point_eq,BasedMap.point_eq,BasedMap.point_eq]
    obtain ⟨_,e⟩ := componentActs M l n p a h
    rw [e]
    rfl
  rw [eq,componentRaise,eq r x]
  unfold addLines
  have e : (universalHomeo B M.A r).symm (vector (universal B) _ _ (component M l r x)) =
      component M l r x := (universalHomeo B M.A r).symm_apply_apply _
  rw [e]
namespace Motion
theorem raise_point (M : Realization B) (P : Base B) (r : ℕ) (t : Times) (k : ℕ) :
    raiseBy (M.obj P) r t (level P M.A r).point k = (level P M.A (r+k)).point := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [raiseBy,ih]
    unfold Block.insert
    rw [suspMk_eq_point (.inr (.inr rfl)),suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq]
    rfl

end Motion
end IndexGeometry.TOP05.ThomFunctor.Exterior.OrderedSmash.Transition

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.OrderedSmash.Transition.Coordinates
open JointTopology.Bundles JointTopology.Bundles.Frames ThomLevels
variable {N k L J : ℕ}
open JointTopology.Bundles.Grass
open Charts Models

theorem squareConnected (m : ℕ) : PathConnectedSpace (Frame ℂ m m) := by
  obtain ⟨e,_⟩ := Stages.prove_comparison ℂ m m
  have hl : 0 < Module.finrank ℝ ℂ * (m+1-m) - 1 := by simp
  let := (Stages.conn ℂ m m le_rfl).2.1 hl
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

abbrev slots (k N : ℕ) := (Fin k ⊕ Fin k) ⊕ (Fin N ⊕ Fin N)

/-- In the new placement the inserted coordinates precede their own summand. -/
def separate (j : Fin ((k+N)+(k+N)) ↪ Fin J) : slots k N ↪ Fin J :=
  ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)).toEmbedding.trans j

/-- In the stabilized old placement both strings precede the original product. -/
def together (k : ℕ) (i : Fin (N+N) ↪ Fin L) : slots k N ↪ Fin (k+k+L) :=
  (Function.Embedding.sumMap finSumFinEquiv.toEmbedding
    (finSumFinEquiv.toEmbedding.trans i)).trans finSumFinEquiv.toEmbedding

def pad {a b : ℕ} (h : a ≤ b) : Fin a ↪ Fin b :=
  ⟨Fin.castLE h,fun _ _ e => Fin.ext (congrArg (@Fin.val b) e)⟩

theorem rotate (i : Fin (N+N) ↪ Fin L) (j : Fin ((k+N)+(k+N)) ↪ Fin J)
    {D : ℕ} (h : J ≤ D) (l : k+k+L ≤ D) :
    ∃ perm : Equiv.Perm (Fin D),
      (∀ a, perm (pad h (separate j a)) = pad l (together k i a)) ∧
      Nonempty (Path (coordinateFrame (K := ℂ) (Function.Embedding.refl (Fin D)))
        (coordinateFrame perm.toEmbedding)) := by
  obtain ⟨perm,hperm⟩ := Equiv.Perm.exists_extending_pair _ _
    ((separate j).trans (pad h)).injective ((together k i).trans (pad l)).injective
  let := squareConnected D
  exact ⟨perm,hperm,PathConnectedSpace.joined _ _⟩


theorem transport {A : Type} {D : ℕ} (f g : A ↪ Fin D) (perm : Equiv.Perm (Fin D))
    (h : ∀ a, perm (f a) = g a) (v : A → ℂ) :
    ThomLevels.place perm.toEmbedding (Function.extend f v 0) = Function.extend g v 0 := by
  funext j
  obtain ⟨j,rfl⟩ := perm.surjective j
  change Function.extend perm.toEmbedding (Function.extend f v 0) 0 (perm.toEmbedding j) = _
  rw [perm.toEmbedding.injective.extend_apply]
  by_cases hj : ∃ a, f a = j
  · obtain ⟨a,rfl⟩ := hj
    rw [f.injective.extend_apply,h,g.injective.extend_apply]
  · have hn : ¬ ∃ a, g a = perm j := by
      rintro ⟨a,e⟩
      exact hj ⟨a,perm.injective ((h a).trans e)⟩
    rw [Function.extend_apply' _ _ _ hj,Function.extend_apply' _ _ _ hn]
    rfl

theorem orderedPath (i : Fin (N+N) ↪ Fin L) (j : Fin ((k+N)+(k+N)) ↪ Fin J)
    {D : ℕ} (h : J ≤ D) (l : k+k+L ≤ D) :
    ∃ p : C(I,Frame ℂ D D), (∀ v (a : Fin D), (p 0).eval v a.val = v a) ∧
      ∀ (v : slots k N → ℂ) (a : Fin D),
        (p 1).eval (Function.extend ((separate j).trans (pad h)) v 0) a.val =
          Function.extend ((together k i).trans (pad l)) v 0 a := by
  obtain ⟨perm,e,⟨p⟩⟩ := rotate i j h l
  refine ⟨p.toContinuousMap,?_,?_⟩
  · intro v a
    change (p 0).eval v a.val = _
    rw [p.source]
    change zeroPad (ThomLevels.place (Function.Embedding.refl (Fin D)) v) a.val = _
    rw [zeroPad_fin]
    exact (Function.Embedding.refl (Fin D)).injective.extend_apply v 0 a
  · intro v a
    change (p 1).eval _ a.val = _
    rw [p.target]
    change zeroPad (ThomLevels.place perm.toEmbedding (Function.extend ((separate j).trans (pad h)) v 0)) a.val = _
    rw [zeroPad_fin,transport _ ((together k i).trans (pad l)) perm e]

end IndexGeometry.TOP05.ThomFunctor.Exterior.OrderedSmash.Transition.Coordinates
noncomputable section
open scoped OnePoint unitInterval
open JointTopology.Bundles JointTopology.Bundles.Frames JointTopology.Bundles.Grass
open Topology
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.OrderedSmash.Transition.AmbientAction
open ThomLevels ThomRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {D N M r : ℕ}

def turn (u : Frame ℂ D D) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n < D then u.eval (fun j => x j.val) n else x n

def enlarge (N : ℕ) (u : Frame ℂ D D) : Frame ℂ (D+N) (D+N) :=
  actBlock (first ℂ (D+N)) u (first ℂ N)

def move (u : Frame ℂ D D) (a : Frame ℂ r N) : Frame ℂ r (D+N) :=
  actBlock (M := 0) (N := D+N) (enlarge N u)
    (extend (WithTop.coe_le_coe.mpr (Nat.le_add_left N D)) a) (first ℂ 0)

theorem enlarge_eval (u : Frame ℂ D D) (x : ℕ → ℂ) (j : Fin (D+N)) :
    (enlarge N u).eval (fun k => x k.val) j.val = turn u x j.val := by
  unfold enlarge actBlock
  rw [LinearMap.comp_apply,first_eval]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [juxtapose,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,Fin.val_castAdd,
      turn,ite_eq_left k.isLt]
  · simp only [juxtapose,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right,first_eval,
      Fin.val_natAdd,turn,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right D k.val))]

theorem move_eval (u : Frame ℂ D D) (a : Frame ℂ r N) (v : Std ℂ r) :
    (move u a).eval v = turn u (a.eval v) := by
  funext n
  by_cases h : n < D+N
  · let b : Frame ℂ r (D+N) := extend (WithTop.coe_le_coe.mpr (Nat.le_add_left N D)) a
    have e := actBlock_eval (M := 0) (N := D+N) (enlarge N u) b (first ℂ 0) v 0
    rw [Ambient.appendEmpty,Subsingleton.elim (fun j : Fin 0 => (first ℂ 0).eval 0 j.val)
      (0 : Std ℂ 0),Ambient.appendEmpty] at e
    exact (congrFun e n).trans (enlarge_eval u (a.eval v) ⟨n,h⟩)
  rw [outside _ _ (by omega),turn,ite_eq_right (by omega),outside _ _ (by omega)]

theorem move_cont : Continuous (fun z : Frame ℂ D D × Frame ℂ r N => move z.1 z.2) := by
  have ce : Continuous (fun a : Frame ℂ r N =>
      (extend (WithTop.coe_le_coe.mpr (Nat.le_add_left N D)) a : Frame ℂ r (D+N))) := by
    apply continuous_induced_rng.mpr
    exact continuous_induced_dom
  have cu : Continuous (enlarge (D := D) N) :=
    continuous_actBlock.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  exact (continuous_actBlock (K := ℂ) (N := D+N) (M := 0) (r := r) (s := 0) (L := D+N)).comp ((cu.comp continuous_fst).prodMk
    ((ce.comp continuous_snd).prodMk continuous_const))

theorem move_range (u : Frame ℂ D D) (a : Frame ℂ r N) :
    ↑(LinearMap.range (move u a).eval) = Set.image (turn u) (LinearMap.range a.eval : Set (ℕ → ℂ)) := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,⟨v,rfl⟩,(move_eval u a v).symm⟩
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨v,move_eval u a v⟩

variable {A : Utower}

theorem move_respects (u : Frame ℂ D D) {a : Frame ℂ r N} {b : Frame ℂ r M}
    {v w} (e : A.rep a v = A.rep b w) :
    A.rep (move u a) v = A.rep (move u b) w := by
  have he := common A e
  have hr : LinearMap.range a.eval = LinearMap.range b.eval :=
    congrArg (fun z => z.base.space) he
  have hv : a.eval v = b.eval w := congrArg (fun z => z.vector.val) he
  have hd : LinearMap.range (move u a).eval = LinearMap.range (move u b).eval := by
    apply SetLike.coe_injective
    rw [move_range,move_range,hr]
  rw [← extend_rep A (Nat.le_add_right (D+N) (D+M)) (move u a) v,
      ← extend_rep A (Nat.le_add_left (D+M) (D+N)) (move u b) w]
  apply equalComplex hd
  change (move u a).eval v = (move u b).eval w
  rw [move_eval,move_eval,hv]

theorem finite (A : Utower) (p : C(I,Frame ℂ D D)) (r N : ℕ) :
    ∃ g : I × Utotal r N → Utotal r (D+N), IsProperMap g ∧
      ∀ t (a : Frame ℂ r N) v, g (t,evaluate (a,v)) = evaluate (move (p t) a,v) := by
  let q := Prod.map (id : I → I) (@evaluate ℂ _ r ↑N)
  have hq : IsProperMap q := isProperMap_id.prodMap
    (properEvaluation (Models.standard ℂ r N) (A.haus _ _))
  have hs : Function.Surjective q := Function.surjective_id.prodMap
    (evaluationSurj (Models.standard ℂ r N) Charts.span_surjective)
  let f := fun z : I × Raw ℂ r N => (move (p z.1) z.2.1,z.2.2)
  have hf : IsProperMap f := by
    let : T2Space (Frame ℂ r (D+N)) := frameHausdorff
    let : CompactSpace (Frame ℂ r N) := frameCompact
    have pg : IsProperMap (fun z : I × Raw ℂ r N => z.2.2) :=
      isProperMap_snd_of_compactSpace.comp isProperMap_snd_of_compactSpace
    refine isProperMap_of_comp_of_t2 ?_ (continuous_snd (X := Frame ℂ r (D+N))) pg
    exact (move_cont.comp ((p.continuous.comp continuous_fst).prodMk
      continuous_snd.fst)).prodMk continuous_snd.snd
  obtain ⟨g,hg,eg⟩ := descendProper q hq hs _
    ((properEvaluation (Models.standard ℂ r (D+N)) (A.haus _ _)).comp hf) (by
      rintro ⟨t,a,v⟩ ⟨s,b,w⟩ e
      have et : t = s := congrArg Prod.fst e
      subst s
      have ea : A.rep a v = A.rep b w :=
        congrArg (fun z => (A.U r).inc N (OnePoint.some z)) (congrArg Prod.snd e)
      exact OnePoint.coe_injective (((A.U r).emb _).injective (move_respects (p t) ea)))
  exact ⟨g,hg,fun t a v => eg (t,a,v)⟩

theorem onto (r N : ℕ) : Function.Surjective (@evaluate ℂ _ r ↑N) :=
  evaluationSurj (Models.standard ℂ r N) Charts.span_surjective

structure Action (A : Utower) (r : ℕ) (p : C(I,Frame ℂ D D)) where
  map : C(I × A.level r,A.level r)
  fixed : ∀ t, map (t,A.pt r) = A.pt r
  rep : ∀ t {N} (a : Frame ℂ r N) v, map (t,A.rep a v) = A.rep (move (p t) a) v

theorem action (A : Utower) (r : ℕ) (p : C(I,Frame ℂ D D)) :
    Nonempty (Action A r p) := by
  choose g pg eg using finite A p r
  let : ∀ N, T2Space (OnePoint (Utotal r N)) := A.haus r
  let : ∀ N, T2Space (Utotal r N) := fun _ => OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : ∀ N, LocallyCompactSpace (Utotal r N) := fun _ =>
    OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let stage (N : ℕ) : C(OnePoint (Utotal r N), C(I,A.level r)) :=
    ContinuousMap.curry ⟨fun z => (A.U r).inc (D+N) (OnePoint.map (fun x => g N (z.2,x)) z.1),
      ((A.U r).emb _).continuous.comp ((properFamily _ (pg N)).comp continuous_swap)⟩
  have ev (N) (a : Frame ℂ r N) v t :
      stage N (OnePoint.some (evaluate (a,v))) t = A.rep (move (p t) a) v := by
    exact congrArg (fun z => (A.U r).inc (D+N) (OnePoint.some z)) (eg N t a v)
  have ex (x : A.level r) : ∃ y : C(I,A.level r), (x = A.pt r → ∀ t, y t = A.pt r) ∧
      ∀ N (a : Frame ℂ r N) v, x = A.rep a v → ∀ t, y t = A.rep (move (p t) a) v := by
    rcases level_cases A onto x with hx|⟨N,a,v,rfl⟩
    · exact ⟨.const _ (A.pt r),fun _ _ => rfl,fun N a v h =>
        (rep_ne A a v (h.symm.trans hx)).elim⟩
    exact ⟨stage N (OnePoint.some (evaluate (a,v))),fun h => (rep_ne A a v h).elim,
      fun _ b w h t => (ev N a v t).trans (move_respects (p t) h)⟩
  choose f pt hf using ex
  have eq (N) : f ∘ (A.U r).inc N = stage N := by
    funext x
    apply ContinuousMap.ext
    intro t
    induction x using OnePoint.rec with
    | infty => exact (pt _ (A.basedInc r N) t).trans (A.basedInc r (D+N)).symm
    | coe z =>
      obtain ⟨⟨a,v⟩,rfl⟩ := onto r N z
      exact (hf _ N a v rfl t).trans (ev N a v t).symm
  have cf : Continuous f := by
    apply continuous_iff_isClosed.mpr
    intro S hS
    apply ((A.U r).finalTopology _).mpr
    intro N
    change IsClosed ((f ∘ (A.U r).inc N) ⁻¹' S)
    rw [eq]
    exact hS.preimage (stage N).continuous
  exact ⟨⟨⟨fun z => f z.2 z.1,continuous_eval.comp
    ((cf.comp continuous_snd).prodMk continuous_fst)⟩,pt _ rfl,
    fun t {_} a v => hf _ _ a v rfl t⟩⟩

theorem Action.initial {p : C(I,Frame ℂ D D)} (H : Action A r p)
    (h : ∀ v (i : Fin D), (p 0).eval v i.val = v i) (x : A.level r) :
    H.map (0,x) = x := by
  rcases level_cases A onto x with hx|⟨N,a,v,rfl⟩
  · rw [hx,H.fixed]
  rw [H.rep]
  apply same_rep
  intro w i
  rw [move_eval,turn]
  split
  next hi => exact h _ ⟨i,hi⟩
  rfl

open ThomFunctorSpec BottSpaceSpec Block
variable {B : BU} {P : Base B} {p : C(I,Frame ℂ D D)}

theorem move_plane (u : Frame ℂ D D) {a : Frame ℂ r N} {b : Frame ℂ r M}
    (e : LinearMap.range a.eval = LinearMap.range b.eval) :
    LinearMap.range (move u a).eval = LinearMap.range (move u b).eval := by
  apply SetLike.coe_injective
  rw [move_range,move_range,e]

theorem path (p : C(I,Frame ℂ D D)) (hp : Presented P r) :
    ∃ f : C(I × P.X,B.Space), ∀ t x {N} (a : Frame ℂ r N), At P x a →
      f (t,x) = B.tower.inc r (extendPlane le_top (spanMap (move (p t) a))) := by
  obtain ⟨N,g,hg⟩ := hp
  let : CompactSpace (Frame ℂ r N) := frameCompact
  let := planeHaus r N
  choose k hk using fun z : Plane ℂ r ↑N => Charts.span_surjective z
  let m := fun z : I × Plane ℂ r ↑N => spanMap (move (p z.1) (k z.2))
  have cm : Continuous m := by
    let q := Prod.map (id : I → I) (@spanMap ℂ _ r ↑N)
    have cq : Continuous q := continuous_id.prodMap continuous_coinduced_rng
    apply (cq.isClosedMap.isQuotientMap cq
      (Function.surjective_id.prodMap Charts.span_surjective)).continuous_iff.mpr
    apply (continuous_coinduced_rng.comp
      (move_cont.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd))).congr
    rintro ⟨t,a⟩
    apply (Plane.mk.injEq ..).mpr
    exact move_plane (p t) (congrArg Plane.space (hk (spanMap a)).symm)
  refine ⟨⟨fun z => B.tower.inc r (extendPlane le_top (m (z.1,g z.2))),
    (B.tower.emb _).continuous.comp ((StableGrass.extendCont _ _).comp
      (cm.comp (continuous_id.prodMap g.continuous)))⟩,?_⟩
  intro t x L a ha
  apply congrArg (B.tower.inc r)
  apply (Plane.mk.injEq ..).mpr
  apply move_plane
  exact (congrArg Plane.space (hk (g x))).trans
    (congrArg Plane.space ((B.tower.emb r).injective ((hg x).symm.trans ha)))

def orbit (p : C(I,Frame ℂ D D)) (hp : Presented P r) := (path p hp).choose

theorem orbit_start (hp : Presented P r)
    (h : ∀ v (i : Fin D), (p 0).eval v i.val = v i) (x : P.X) :
    orbit p hp (0,x) = P.f x := by
  obtain ⟨N,a,ha⟩ := hp.frame x
  refine ((path p hp).choose_spec 0 x a ha).trans (Eq.trans ?_ ha.symm)
  apply congrArg (B.tower.inc r)
  apply (Plane.mk.injEq ..).mpr
  have e : (move (p 0) a).eval = a.eval := by
    apply LinearMap.ext
    intro v
    funext i
    rw [move_eval,turn]
    split
    next hi => exact h _ ⟨i,hi⟩
    rfl
  exact congrArg LinearMap.range e

theorem Action.support (H : Action A r p) (hp : Presented P r)
    {Q : Base B} (t : I) {x : P.X} {y : Q.X} (e : Q.f y = orbit p hp (t,x))
    {v} (hv : Supports P A r x v) : Supports Q A r y (H.map (t,v)) := by
  rcases hv with rfl|⟨N,a,w,ha,rfl⟩
  · exact .inl (H.fixed t)
  exact .inr ⟨_,move (p t) a,w,e.trans ((path p hp).choose_spec _ _ a ha),H.rep t a w⟩
open ThomLevels ThomRing Coordinates
variable {k s L J : ℕ} {α β : Type}

def Rep (A : Utower) (x : A.level r) (f : α → Std ℂ N) (v : α) : Prop :=
  ∃ (a : Frame ℂ r N) (e : α → Std ℂ r), Function.Surjective e ∧
    (∀ z (j : Fin N), a.eval (e z) j.val = f z j) ∧ x = A.rep a (e v)

theorem basic (A : Utower) (a : Frame ℂ r N) (v : Std ℂ r) :
    Rep A (A.rep a v) (fun w j : _ => a.eval w (j : Fin N).val) v :=
  ⟨a,id,Function.surjective_id,fun _ _ => rfl,rfl⟩

variable {x : A.level r} {y : A.level s} {f : α → Std ℂ N} {g : β → Std ℂ M} {v : α} {w : β}

def ProdRule (R : ThomRingSpec.Ring A) (r s : ℕ) (i : Fin (N+M) ↪ Fin L) :=
  ∀ (a : Frame ℂ r N) (b : Frame ℂ s M), ∃ c : Frame ℂ (r+s) L, joined i a b c ∧
    ∀ v w, R.mul r s (A.rep a v) (A.rep b w) = A.rep c (Fin.append v w)

def join (i : Fin (N+M) ↪ Fin L) (a : Std ℂ N) (b : Std ℂ M) : Std ℂ L :=
  Function.extend i (Fin.append a b) 0

theorem Rep.prod {R : ThomRingSpec.Ring A} {i : Fin (N+M) ↪ Fin L}
    (hx : Rep A x f v) (hy : Rep A y g w) (hi : ProdRule R r s i) :
    Rep A (R.mul r s x y) (fun z : α × β => join i (f z.1) (g z.2)) (v,w) := by
  obtain ⟨a,e,se,he,rfl⟩ := hx
  obtain ⟨b,d,sd,hd,rfl⟩ := hy
  obtain ⟨c,hc,eq⟩ := hi a b
  refine ⟨c,fun z => Fin.append (e z.1) (d z.2),?_,?_,eq _ _⟩
  · exact appendEquiv.surjective.comp (se.prodMap sd)
  · intro z j
    rw [hc,show (fun l : Fin N => a.eval (e z.1) l.val) = f z.1 from funext (he _),
      show (fun l : Fin M => b.eval (d z.2) l.val) = g z.2 from funext (hd _)]
    rfl

theorem Rep.congr {y : A.level r} {g : β → Std ℂ M}
    (hx : Rep A x f v) (hy : Rep A y g w)
    (e : α → β) (he : Function.Surjective e) (hw : e v = w)
    (eq : ∀ z (n : ℕ), Models.zeroPad (f z) n = Models.zeroPad (g (e z)) n) :
    x = y := by
  obtain ⟨a,l,sl,hl,rfl⟩ := hx
  obtain ⟨b,d,sd,hd,rfl⟩ := hy
  have padEq {T : Type} {q : ℕ} (a : Frame ℂ r q) (l : T → Std ℂ r) (f : T → Std ℂ q)
      (h : ∀ z (i : Fin q), a.eval (l z) i.val = f z i) (z : T) (n : ℕ) :
      a.eval (l z) n = Models.zeroPad (f z) n := by
    by_cases hn : n < q
    · exact (h z ⟨n,hn⟩).trans (Models.zeroPad_fin _ _).symm
    rw [outside _ _ (not_lt.mp hn)]
    simp [Models.zeroPad,hn]
  have hv (z) : a.eval (l z) = b.eval (d (e z)) := by
    funext n
    rw [padEq a l f hl,padEq b d g hd,eq]
  have hr : LinearMap.range a.eval = LinearMap.range b.eval := by
    ext t
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨z,rfl⟩ := sl u
      exact ⟨_,(hv z).symm⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨z,rfl⟩ := (sd.comp he) u
      exact ⟨_,hv z⟩
  rw [← extend_rep A (Nat.le_add_right N M) a,← extend_rep A (Nat.le_add_left M N) b,← hw]
  exact equalComplex hr (hv v)

def pre (k : ℕ) (f : α → Std ℂ N) (z : Std ℂ k × α) : Std ℂ (k+N) :=
  Fin.append z.1 (f z.2)

theorem Rep.prefixZero (hx : Rep A x f v) :
    Rep A x (pre 0 f) (0,v) := by
  obtain ⟨a,e,se,h,rfl⟩ := hx
  let b : Frame ℂ r (0+N) := extend (WithTop.coe_le_coe.mpr (Nat.le_add_left N 0)) a
  refine ⟨b,fun z => e z.2,fun u => ?_,?_,(extend_rep A (Nat.le_add_left N 0) a _).symm⟩
  · obtain ⟨z,rfl⟩ := se u
    exact ⟨(0,z),rfl⟩
  · intro z j
    refine Fin.addCases (fun i : Fin 0 => Fin.elim0 i) (fun i => ?_) j
    rw [pre,Fin.append_right]
    change a.eval (e z.2) (0+i.val) = _
    rw [Nat.zero_add,h]

theorem prefixSucc (a : Frame ℂ r (k+N)) (e : Std ℂ k × α → Std ℂ r)
    (se : Function.Surjective e)
    (h : ∀ z (j : Fin (k+N)), a.eval (e z) j.val = pre k f z j)
    (b : Frame ℂ (r+1) (k+N+1)) (hb : addsLine a b) (c : ℂ) (u : Std ℂ k) :
    Rep A (A.rep b (Fin.cons c (e (u,v)))) (pre (k+1) f) (Fin.cons c u,v) := by
  have le : k+N+1 ≤ k+1+N := by omega
  let d : Frame ℂ (r+1) (k+1+N) := extend (WithTop.coe_le_coe.mpr le) b
  let l (z : Std ℂ (k+1) × α) : Std ℂ (r+1) := Fin.cons (z.1 0) (e (Fin.tail z.1,z.2))
  refine ⟨d,l,?_,?_,?_⟩
  · intro y
    obtain ⟨⟨t,z⟩,eq⟩ := se (Fin.tail y)
    exact ⟨(Fin.cons (y 0) t,z),by simp [l,eq]⟩
  · rintro ⟨w,z⟩ j
    change b.eval (Fin.cons (w 0) (e (Fin.tail w,z))) j.val = Fin.append w (f z) j
    have hh (p : Std ℂ r) (i : Fin (k+N+1)) (c : ℂ) :
        b.eval (Fin.cons c p) i.val =
          (Fin.cons c (fun j : Fin (k+N) => a.eval p j.val) : Std ℂ (k+N+1)) i := by
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using (hb (Fin.cons c p)).1
      · simpa using (hb (Fin.cons c p)).2 i.val
    have ee : (fun j : Fin (k+N) => a.eval (e (Fin.tail w,z)) j.val) =
        Fin.append (Fin.tail w) (f z) := funext (h _)
    have eq := congrFun (Fin.append_cons (w 0) (Fin.tail w) (f z)) j
    rw [Fin.cons_self_tail] at eq
    exact (hh _ (Fin.cast (Nat.add_right_comm k 1 N) j) _).trans (by rw [ee]; exact eq.symm)
  · unfold l
    simp only [Fin.cons_zero,Fin.tail_cons]
    exact (extend_rep A le b _).symm

theorem Rep.padded (hx : Rep A x f v) (le : N ≤ D) :
    Rep A x (fun z => Function.extend (pad le) (f z) 0) v := by
  obtain ⟨a,e,se,h,rfl⟩ := hx
  let b : Frame ℂ r D := extend (WithTop.coe_le_coe.mpr le) a
  refine ⟨b,e,se,?_,(extend_rep A le a _).symm⟩
  intro z j
  by_cases hj : j.val < N
  · exact (h z ⟨j.val,hj⟩).trans ((pad le).injective.extend_apply _ _ ⟨j.val,hj⟩).symm
  have hn : ¬ ∃ i, pad le i = j := by
    rintro ⟨i,rfl⟩
    exact hj i.isLt
  exact (outside a _ (not_lt.mp hj)).trans (Function.extend_apply' (f z) (0 : Std ℂ D) _ hn).symm

theorem Rep.rotate {p : C(I,Frame ℂ D D)} (H : Action A r p)
    {f : α → Std ℂ D} (hx : Rep A x f v) (t : I) :
    Rep A (H.map (t,x)) (fun z (j : Fin D) => (p t).eval (f z) j.val) v := by
  obtain ⟨a,e,se,h,rfl⟩ := hx
  let b : Frame ℂ r D := actBlock (M := 0) (N := D) (p t) a (first ℂ 0)
  have be (u : Std ℂ r) : b.eval u = (p t).eval (fun j => a.eval u j.val) := by
    have eq := actBlock_eval (M := 0) (N := D) (p t) a (first ℂ 0) u 0
    rw [Ambient.appendEmpty,Subsingleton.elim (fun j : Fin 0 => (first ℂ 0).eval 0 j.val)
      (0 : Std ℂ 0),Ambient.appendEmpty] at eq
    exact eq
  refine ⟨b,e,se,fun z j => ?_,?_⟩
  · rw [be,show (fun j : Fin D => a.eval (e z) j.val) = f z from funext (h z)]
  rw [H.rep]
  apply same_rep
  intro u n
  rw [move_eval,turn]
  split
  · rw [be]
  next hn => rw [outside a _ (not_lt.mp hn),outside b _ (not_lt.mp hn)]

def values (t u : Std ℂ k) (x y : Std ℂ N) : slots k N → ℂ :=
  Sum.elim (Sum.elim t u) (Sum.elim x y)

theorem extZero {T : Type} (l : T ↪ Fin D) (q : T → ℂ) (z : Std ℂ D)
    (h : ∀ i, z (l i) = q i) (hz : ∀ j, z j ≠ 0 → ∃ i, l i = j) :
    z = Function.extend l q 0 := by
  funext j
  by_cases hj : ∃ i, l i = j
  · obtain ⟨i,rfl⟩ := hj
    rw [l.injective.extend_apply,h]
  rw [Function.extend_apply' _ _ _ hj]
  exact not_ne_iff.mp (mt (hz j) hj)

theorem separate_eq (j : Fin ((k+N)+(k+N)) ↪ Fin J)
    (t u : Std ℂ k) (x y : Std ℂ N) :
    join j (Fin.append t x) (Fin.append u y) =
      Function.extend (separate j) (values t u x y) 0 := by
  let e : slots k N ≃ Fin ((k+N)+(k+N)) :=
    (Equiv.sumSumSumComm _ _ _ _).trans
      ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)
  have h : Fin.append (Fin.append t x) (Fin.append u y) =
      Function.extend e (values t u x y) 0 := by
    apply extZero e.toEmbedding
    · rintro ((a|a)|(a|a))
      · exact (Fin.append_left _ _ (Fin.castAdd N a)).trans (Fin.append_left _ _ a)
      · exact (Fin.append_right _ _ (Fin.castAdd N a)).trans (Fin.append_left _ _ a)
      · exact (Fin.append_left _ _ (Fin.natAdd k a)).trans (Fin.append_right _ _ a)
      · exact (Fin.append_right _ _ (Fin.natAdd k a)).trans (Fin.append_right _ _ a)
    exact fun i _ => e.surjective i
  unfold join
  rw [h]
  exact (e.injective.extend_comp j.injective _ (0 : Std ℂ J)).symm

theorem together_eq (i : Fin (N+N) ↪ Fin L) (l : k+k+L ≤ D) (l' : k+(k+L) ≤ D)
    (t u : Std ℂ k) (x y : Std ℂ N) :
    Function.extend (pad l') (Fin.append t (Fin.append u (join i x y))) 0 =
      Function.extend ((together k i).trans (pad l)) (values t u x y) 0 := by
  have a (j : Fin k) : pad l' (Fin.castAdd (k+L) j) =
      pad l (together k i (.inl (.inl j))) := rfl
  have b (j : Fin k) : pad l' (Fin.natAdd k (Fin.castAdd L j)) =
      pad l (together k i (.inl (.inr j))) := rfl
  have c (j : Fin N ⊕ Fin N) :
      pad l' (Fin.natAdd k (Fin.natAdd k (i (finSumFinEquiv j)))) =
      pad l (together k i (.inr j)) := by
    apply Fin.ext
    exact (Nat.add_assoc k k (i (finSumFinEquiv j)).val).symm
  apply extZero
  · rintro ((j|j)|j)
    · rw [Function.Embedding.trans_apply,← a,(pad l').injective.extend_apply,Fin.append_left]
      rfl
    · rw [Function.Embedding.trans_apply,← b,(pad l').injective.extend_apply,
        Fin.append_right,Fin.append_left]
      rfl
    · rw [Function.Embedding.trans_apply,← c,(pad l').injective.extend_apply,
        Fin.append_right,Fin.append_right,join,i.injective.extend_apply]
      cases j with
      | inl j => exact Fin.append_left x y j
      | inr j => exact Fin.append_right x y j
  · intro j
    by_cases hj : ∃ z, pad l' z = j
    · obtain ⟨z,rfl⟩ := hj
      rw [(pad l').injective.extend_apply]
      refine Fin.addCases (fun w _ => ⟨.inl (.inl w),(a w).symm⟩) (fun w => ?_) z
      rw [Fin.append_right]
      refine Fin.addCases (fun m _ => ⟨.inl (.inr m),(b m).symm⟩) (fun m => ?_) w
      rw [Fin.append_right,join]
      by_cases hm : ∃ v, i v = m
      · obtain ⟨v,rfl⟩ := hm
        obtain ⟨q,rfl⟩ := (finSumFinEquiv (m := N) (n := N)).surjective v
        exact fun _ => ⟨.inr q,(c q).symm⟩
      rw [Function.extend_apply' _ _ _ hm]
      exact fun h => (h rfl).elim
    rw [Function.extend_apply' _ _ _ hj]
    exact fun h => (h rfl).elim

def Orders (p : C(I,Frame ℂ D D)) (i : Fin (N+N) ↪ Fin L)
    (j : Fin ((k+N)+(k+N)) ↪ Fin J) (h : J ≤ D) (l : k+k+L ≤ D) :=
  ∀ (v : slots k N → ℂ) (a : Fin D),
    (p 1).eval (Function.extend ((separate j).trans (pad h)) v 0) a.val =
      Function.extend ((together k i).trans (pad l)) v 0 a

theorem ordered_rep {p : C(I,Frame ℂ D D)} (H : Action A r p)
    {i : Fin (N+N) ↪ Fin L} {j : Fin ((k+N)+(k+N)) ↪ Fin J}
    {h : J ≤ D} {l : k+k+L ≤ D} (ho : Orders p i j h l)
    {g : β → Std ℂ N} {t u : Std ℂ k} {y : A.level r}
    (hx : Rep A x (fun z : (Std ℂ k × α) × (Std ℂ k × β) =>
      join j (pre k f z.1) (pre k g z.2)) ((t,v),(u,w)))
    (hy : Rep A y (pre k (pre k (fun z : α × β => join i (f z.1) (g z.2))))
      (t,u,v,w)) : H.map (1,x) = y := by
  have l' : k+(k+L) ≤ D := by omega
  refine Rep.congr ((hx.padded h).rotate H 1) (hy.padded l')
    (fun z => (z.1.1,z.2.1,z.1.2,z.2.2)) ?_ rfl ?_
  · rintro ⟨a,b,c,d⟩
    exact ⟨((a,c),(b,d)),rfl⟩
  · rintro ⟨⟨a,c⟩,b,d⟩ n
    apply congrFun _ n
    apply congrArg Models.zeroPad
    funext m
    change (p 1).eval (Function.extend (pad h)
        (join j (Fin.append a (f c)) (Fin.append b (g d))) 0) m.val =
      Function.extend (pad l') (Fin.append a (Fin.append b (join i (f c) (g d)))) 0 m
    rw [separate_eq,together_eq i l l']
    have e := (separate j).injective.extend_comp (pad h).injective
      (values a b (f c) (g d)) (0 : Std ℂ D)
    change Function.extend ((separate j).trans (pad h)) _ _ =
      Function.extend (pad h) (Function.extend (separate j) (values a b (f c) (g d)) 0) 0 at e
    rw [← e]
    exact ho _ _

open JointGeometry.Spectra.Specs OrthogonalSpec
variable (T : Realization B)

def valid (t : Times) (k : ℕ) :=
  ∀ i, i < k → (t i).1 ≠ 0 ∧ (t i).1 ≠ 1 ∧ (t i).2 ≠ 0 ∧ (t i).2 ≠ 1

def lines (t : Times) : (k : ℕ) → Std ℂ k
  | 0 => 0
  | k+1 => Fin.cons (⟨chart (t k).1,chart (t k).2⟩ : ℂ) (lines t k)

theorem add_zero (t : Times) (x : T.A.level r) : addLines T r t x 0 = x := by
  let : T2Space B.Space := B.tower.cw.hausdorff
  exact (universalHomeo B T.A r).apply_symm_apply x

theorem add_pt (t : Times) (r k : ℕ) : addLines T r t (T.A.pt r) k = T.A.pt (r+k) := by
  let : T2Space B.Space := B.tower.cw.hausdorff
  have e := raiseProjection T r t (level (universal B) T.A r).point k
  rw [Motion.raise_point,BasedMap.point_eq,BasedMap.point_eq] at e
  exact e.symm


theorem add_succ [T2Space B.Space] (t : Times) (x : T.A.level r) (k : ℕ)
    (y : level (universal B) T.A (r+k))
    (e : addLines T r t x k = vector (universal B) _ _ y) :
    addLines T r t x (k+1) =
      vector (universal B) _ _ ((T.obj (universal B)).d _ (Block.insert _ (t k).1 (t k).2 y)) := by
  have he : raiseBy (T.obj (universal B)) r t ((universalHomeo B T.A r).symm x) k = y :=
    (universalHomeo B T.A (r+k)).injective e
  unfold addLines
  rw [raiseBy,he]
  rfl

theorem add_invalid (t : Times) (x : T.A.level r) (k : ℕ) (h : ¬ valid t k) :
    addLines T r t x k = T.A.pt _ := by
  let : T2Space B.Space := B.tower.cw.hausdorff
  induction k with
  | zero => exact (h (fun i hi => (Nat.not_lt_zero i hi).elim)).elim
  | succ k ih =>
    let y := raiseBy (T.obj (universal B)) r t ((universalHomeo B T.A r).symm x) k
    have e : Block.insert _ (t k).1 (t k).2 y = (twice _).point := by
      by_cases hv : valid t k
      · by_cases a : (t k).1 = 0
        · exact suspMk_eq_point (.inl a)
        by_cases b : (t k).1 = 1
        · exact suspMk_eq_point (.inr (.inl b))
        apply suspMk_eq_point
        right; right
        apply suspMk_eq_point
        by_cases c : (t k).2 = 0
        · exact .inl c
        by_cases d : (t k).2 = 1
        · exact .inr (.inl d)
        apply False.elim
        apply h
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
        · exact hv i l
        exact ⟨a,b,c,d⟩
      have py : y = (level (universal B) T.A (r+k)).point :=
        (universalHomeo B T.A _).injective ((ih hv).trans (vector (universal B) T.A (r+k)).point_eq.symm)
      exact suspMk_eq_point (.inr (.inr (suspMk_eq_point (.inr (.inr py)))))
    rw [add_succ T t x k y rfl,e,BasedMap.point_eq,BasedMap.point_eq]
    rfl

theorem add_valid {t : Times} (x : T.A.level r) (hx : Rep T.A x f v)
    (k : ℕ) (ht : valid t k) : Rep T.A (addLines T r t x k) (pre k f) (lines t k,v) := by
  let : T2Space B.Space := B.tower.cw.hausdorff
  induction k with
  | zero =>
    rw [add_zero]
    exact hx.prefixZero
  | succ k ih =>
    obtain ⟨a,e,se,h,eq⟩ := ih (fun i hi => ht i (Nat.lt_succ_of_lt hi))
    let z := B.tower.inc (r+k) (extendPlane le_top (spanMap a))
    have ha : At (universal B) z a := rfl
    let y := entry T.A ha (e (lines t k,v))
    obtain ⟨b,hb,hstep⟩ := (T.obj (universal B)).line _ _ a
    obtain ⟨h1,h2,h3,h4⟩ := ht k (Nat.lt_succ_self k)
    obtain ⟨_,he⟩ := hstep z ha _ _ h1 h2 h3 h4 (e (lines t k,v))
      (.inr ⟨_,a,_,ha,rfl⟩)
    rw [add_succ T t x k y eq]
    unfold y entry Block.insert
    rw [he]
    exact prefixSucc a e se h b hb _ _

theorem Rep.changeRank (hx : Rep A x f v) (e : r = s) :
    Rep A (castSpace (congrArg A.level e) x) f v := by
  subst s
  exact hx

theorem Rep.nonpoint (hx : Rep A x f v) : x ≠ A.pt r := by
  obtain ⟨a,e,_,_,rfl⟩ := hx
  exact rep_ne A a _

theorem add_support {q : P.X} {x : T.A.level r} (hx : Supports P T.A r q x)
    (t : Times) (k : ℕ) : Supports P T.A (r+k) q (addLines T r t x k) := by
  let U : Base B := ⟨Unit,.const _ (P.f q)⟩
  let y := ThomFunctorSpec.mk U T.A r () x hx
  have e : vector U _ _ (raiseBy (T.obj U) r t y k) = addLines T r t x k :=
    raiseProjection T r t y k
  rw [← e]
  rcases levelCases (raiseBy (T.obj U) r t y k) with h|⟨u,b,hb,h⟩
  · rw [h,BasedMap.point_eq]
    exact .inl rfl
  rw [h]
  exact hb

theorem cast_support {q : P.X} (hx : Supports P A r q x) (e : r = s) :
    Supports P A s q (castSpace (congrArg A.level e) x) := by
  subst s
  exact hx

theorem same_base {Q : Base B} {q : P.X} {u : Q.X}
    (hx : Supports P A r q x) (hy : Supports Q A r u x) (hn : x ≠ A.pt r) :
    P.f q = Q.f u := by
  obtain ⟨n,a,v,ha,ea⟩ := hx.resolve_left hn
  obtain ⟨m,b,w,hb,eb⟩ := hy.resolve_left hn
  have h := common A (ea.symm.trans eb)
  have eq : extendPlane le_top (spanMap a) = extendPlane le_top (spanMap b) := by
    apply (Plane.mk.injEq ..).mpr
    exact congrArg (fun z : Utotal r (n+m) => z.base.space) h
  exact ha.trans ((congrArg (B.tower.inc r) eq).trans hb.symm)

variable {a b : ℕ} {R : ThomRingSpec.Ring T.A}
  {i : Fin (N+N) ↪ Fin L} {j : Fin ((k+N)+(k+N)) ↪ Fin J}
  {h : J ≤ D} {l : k+k+L ≤ D}

theorem cast_pt (A : Utower) {r s : ℕ} (e : r = s) :
    castSpace (congrArg A.level e) (A.pt r) = A.pt s := by
  subst s
  rfl

theorem product_order (H : Action T.A (b+b) p)
    (hi : ProdRule R a a i) (hj : ProdRule R b b j) (ho : Orders p i j h l)
    (e : a+k = b) (t u : Times) (m n : Frame ℂ a N)
    {q q' : P.X} (hm : At P q m) (hn : At P q' n)
    {x y : T.A.level a} (hx : Supports P T.A a q x) (hy : Supports P T.A a q' y) :
    H.map (1,R.mul b b (castSpace (congrArg T.A.level e) (addLines T a t x k))
      (castSpace (congrArg T.A.level e) (addLines T a u y k))) =
      added T a b k e t u (R.mul a a x y) := by
  unfold added
  by_cases ex : x = T.A.pt a
  · rw [ex,add_pt,cast_pt,R.left,H.fixed,R.left,add_pt,add_pt,cast_pt] <;> omega
  by_cases ey : y = T.A.pt a
  · rw [ey,add_pt,cast_pt,R.right,H.fixed,R.right,add_pt,add_pt,cast_pt] <;> omega
  by_cases ht : valid t k
  · by_cases hu : valid u k
    · obtain ⟨v,rfl⟩ := coords hm hx ex
      obtain ⟨w,rfl⟩ := coords hn hy ey
      have X := basic T.A m v
      have Y := basic T.A n w
      have U := ((add_valid T _ X k ht).changeRank e).prod
        ((add_valid T _ Y k hu).changeRank e) hj
      have V := add_valid T _ (add_valid T _ (X.prod Y hi) k hu) k ht
      exact ordered_rep H ho U (V.changeRank (by omega))
    rw [add_invalid T u _ k hu,cast_pt,R.right,H.fixed,
      add_invalid T u _ k hu,add_pt,cast_pt] <;> omega
  rw [add_invalid T t _ k ht,cast_pt,R.left,H.fixed,
    add_invalid T t _ k ht,cast_pt] <;> omega

theorem finish_orbit (H : Action T.A (b+b) p)
    (hi : ProdRule R a a i) (hj : ProdRule R b b j) (ho : Orders p i j h l)
    (e : a+k = b) {z0 z1 : C(P.X × P.X,B.Space)}
    (old : Placed R P P a a z0) (new : Placed R P P b b z1)
    (hp : Presented (target P P z1) (b+b))
    {q q' : P.X} (m n : Frame ℂ a N) (hm : At P q m) (hn : At P q' n) :
    orbit p hp (1,(q,q')) = z0 (q,q') := by
  let c : I := ⟨1/2,by constructor <;> norm_num⟩
  have c0 : c ≠ 0 := by intro H; have := congrArg Subtype.val H; norm_num [c] at this
  have c1 : c ≠ 1 := by intro H; have := congrArg Subtype.val H; norm_num [c] at this
  let t : Times := fun _ => (c,c)
  have ht : valid t k := fun _ _ => ⟨c0,c1,c0,c1⟩
  have hx : Supports P T.A a q (T.A.rep m 0) := .inr ⟨N,m,0,hm,rfl⟩
  have hy : Supports P T.A a q' (T.A.rep n 0) := .inr ⟨N,n,0,hn,rfl⟩
  have hs := new.compatible q q' _ _ (cast_support (add_support T hx t k) e)
    (cast_support (add_support T hy t k) e)
  let Q := target P P ((orbit p hp).comp (sliceAt _ 1))
  have moved := H.support hp (Q := Q) 1 (y := (q,q')) rfl hs
  rw [product_order T H hi hj ho e t t m n hm hn hx hy] at moved
  have initial := old.compatible q q' _ _ hx hy
  have eq : a+a+k+k = b+b := by omega
  have final := cast_support (add_support T (add_support T initial t k) t k) eq
  have rep := (basic T.A m 0).prod (basic T.A n 0) hi
  have nz := ((add_valid T _ (add_valid T _ rep k ht) k ht).changeRank eq).nonpoint
  exact same_base moved final nz

end IndexGeometry.TOP05.ThomFunctor.Exterior.OrderedSmash.Transition.AmbientAction

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.OrderedSmash.Transition
open AmbientAction Coordinates Block BottSpaceSpec ThomFunctorSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem orderedMotion : orderedMotionSpec := by
  intro B T R P a b hab z0 z1 pres old new hp
  obtain ⟨N,g,hg⟩ := pres
  choose m hm using fun q => Charts.span_surjective (g q)
  have atM (q : P.X) : At P q (m q) := by
    unfold At
    rw [hm,hg]
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hab.le
  obtain ⟨L,i,hi⟩ := R.product a a N N
  obtain ⟨J,j,hj⟩ := R.product b b (k+N) (k+N)
  let D := max J (k+k+L)
  have h : J ≤ D := le_max_left _ _
  have l : k+k+L ≤ D := le_max_right _ _
  obtain ⟨p,start,finish⟩ := orderedPath i j h l
  obtain ⟨H⟩ := action T.A (b+b) p
  have ho : Orders p i j h l := finish
  have last : ∀ q : P.X × P.X, orbit p hp (1,q) = z0 q :=
    fun q => finish_orbit T H (R := R) hi hj ho e.symm old new hp _ _ (atM q.1) (atM q.2)
  let d : ContinuousMap.Homotopy z1 z0 :=
    ⟨orbit p hp,orbit_start hp start,last⟩
  refine ⟨d,H.map,H.fixed,H.initial start,?_,?_⟩
  · intro t q v hv
    exact H.support hp t rfl hv
  · intro k' ek t u q q' x y hx hy
    have : k' = k := by omega
    subst k'
    exact product_order T H (R := R) hi hj ho ek t u _ _ (atM q) (atM q') hx hy

end IndexGeometry.TOP05.ThomFunctor.Exterior.OrderedSmash.Transition
