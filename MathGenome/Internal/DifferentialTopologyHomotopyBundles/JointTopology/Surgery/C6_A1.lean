import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelUpperInstall
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelUpperInstall
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelStepCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SFramedFilling
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelField
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarExit

/-! TOP02-6-A1, geometric cancellation (paper.tex 4739–5081).

The comparison of attachments uses the full disk framing and starts at an
arbitrary collared cobordism. The signed charts and their realization for
one upper step enter through the installation premise of `cancel_conditional`.
-/

noncomputable section
namespace JointTopology.Cancellation
open HandleData SurgeryData Crossing AttachTransport FramedPolar FramedFilling Filter Topology Set
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k (q+1)}

/-- Transport applicable to any collared preceding stage. The parametrization
of the block may change, but the old incoming germ must agree. -/
def Transport (F N : Framing M (k+1) q) : Prop :=
  ∀ {A P : Closed.{u} d} {C : Cobordism A M} {D : Cobordism A P},
    ∀ c : Collared C, ∀ S : Step C.outgoing D.outgoing F,
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    ∃ (R : Closed.{u} d) (E : Cobordism A R) (U : Step C.outgoing E.outgoing N)
      (G : D.W.X → E.W.X) (g : P.X → R.X),
      U.glue.old ∘ C.incoming.map = E.incoming.map ∧
      IsDiffeomorphism D.W.smooth E.W.smooth G ∧ IsDiffeomorphism P.smooth R.smooth g ∧
      G ∘ D.outgoing.map = E.outgoing.map ∘ g ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
        G (S.glue.old (c.left.j (x,s))) = U.glue.old (c.left.j (x,s))

variable {F N U : Framing M (k+1) q}

theorem ofRelative (h : relative F N) : Transport F N := by
  intro A P C D c S hS
  obtain ⟨R,E,T,G,g,ht,hG,hg,ho,_,he⟩ := h c S hS
  exact ⟨R,E,T,G,g,ht,hG,hg,ho,he⟩

theorem Transport.trans (h : Transport F N) (h' : Transport N U) : Transport F U := by
  intro A P C D c S hS
  obtain ⟨R,E,T,G,g,ht,hG,hg,ho,ε,hε,he⟩ := h c S hS
  obtain ⟨Q,Y,V,H,f,hv,hH,hf,ho',δ,hδ,hd⟩ := h' c T ht
  refine ⟨Q,Y,V,H ∘ G,f ∘ g,hv,chain hG hH,chain hg hf,?_,min ε δ,lt_min hε hδ,?_⟩
  · rw [Function.comp_assoc,ho,← Function.comp_assoc,ho',Function.comp_assoc]
  · intro x s hs
    rw [Function.comp_apply,he x s (lt_min_iff.mp hs).1,hd x s (lt_min_iff.mp hs).2]

theorem byMotion {H : unitInterval × M.X → M.X} (hH : IsAmbientIsotopy M.smooth H)
    (R : Change (k+1) q) (h : ∀ p, H (1,F.a p) = N.a (R.foot p)) : Transport F N := by
  intro A P C D c S hS
  obtain ⟨b,χ,t,u,Q,Y,T,G,g,_,_,_,_,_,_,_,_,_,⟨ε,hε,hfix⟩,ht,hG,hg,ho,hb,_⟩ :=
    Surgery.transportAttachment c F N S hS H hH R h
  refine ⟨Q,Y,T,G,g,ht,hG,hg,ho,ε,hε,?_⟩
  intro x s hx
  exact (congrFun hb (c.left.j (x,s))).trans (congrArg T.glue.old (hfix x s hx))

theorem byIsotopy (B : unitInterval → Framing M (k+1) q) (hb : Isotopy B)
    (R : Change (k+1) q) (h : ∀ p, (B 1).a p = N.a (R.foot p)) :
    Transport (B 0) N := by
  obtain ⟨H,_,hH,_,_,_,he⟩ := Surgery.extendAttachment B hb univ isOpen_univ
    (fun _ _ => mem_univ _)
  exact byMotion hH R fun p => (he 1 p).trans (h p)

def inverseChange (R : Change (k+1) q) : Change (k+1) q where
  block := R.block.symm
  foot := R.foot.symm
  blockSmooth := Surgery.Remark.Preserves.inv R.blockSmooth
  footSmooth := Surgery.Remark.Preserves.inv R.footSmooth
  onWall := by
    intro p
    apply R.block.injective
    rw [Homeomorph.apply_symm_apply,R.onWall,Homeomorph.apply_symm_apply]
  onFree := fun p => by simpa using (R.onFree (R.block.symm p)).symm

theorem normalizeTransport {r : ℝ} (hr : RadialPath F (fun _ => r))
    {H} (hH : IsAmbientIsotopy M.smooth H) (R : Change (k+1) q)
    (hR : ∀ p, (R.foot p).2 = p.2)
    (hN : ∀ p, N.a p = H (1,F.a ((R.foot p).1,disk (r • p.2.val)))) :
    Transport F N := by
  obtain ⟨B,hB,h0,he⟩ := hr
  have h : Transport F (B 1) := by
    rw [← h0]
    exact byIsotopy B hB (rotate _ (LinearIsometryEquiv.refl ℝ _)) (fun _ => rfl)
  apply h.trans
  apply byMotion hH (inverseChange R)
  intro p
  obtain ⟨y,hy,hp⟩ := he 1 p
  simp only [show (1 : unitInterval).val = (1 : ℝ) from rfl,sub_self,one_mul,zero_add] at hy
  have hd : disk (r • p.2.val) = y := by rw [← hy,disk,dite_eq_left y.property]
  have ez := hR (R.foot.symm p)
  rw [Homeomorph.apply_symm_apply] at ez
  rw [hp,hN]
  change _ = H (1,F.a ((R.foot (R.foot.symm p)).1,disk (r • (R.foot.symm p).2.val)))
  rw [Homeomorph.apply_symm_apply,← ez,hd]

theorem normalize [NeZero k] [NeZero q] (J : Replacement a M) (h : SingleCrossing J F) :
    ∃ (N : Framing M (k+1) q) (e : Coordinates k) (j : Coordinates q) (r b : ℝ),
      Transport F N ∧ Chart e ∧ Chart j ∧ 0 < r ∧ ProductPatch J N e j r b := by
  obtain ⟨c,b,hc,hb,h0,hi,X,A,hX,hA⟩ := h
  have hx : X 0 = 0 := by
    obtain ⟨y,x,eq,ex⟩ := hX.self_of_nhds
    rw [← ex,show x = disk 0 from congrArg Prod.snd (J.inserted.injective (eq.symm.trans h0))]
    exact Surgery.CrossingProof.disk_zero
  have he : ∀ᶠ u in 𝓝 (0 : V k), ∃ y, F.a (c.symm u,disk 0) = J.insert (y,disk (X u)) := by
    filter_upwards [hX] with u hu
    obtain ⟨y,x,eq,ex⟩ := hu
    exact ⟨y,by rw [← ex,show disk x.val = x by simp [disk,x.property]]; exact eq⟩
  obtain ⟨e,j,r,t,R,H,N,ce,_,cj,_,hr,_,path,ext,ang,_,hn,patch,_⟩ :=
    Surgery.crossingNormalize J F NeZero.one_le NeZero.one_le c b hc hb X hx he h0 hi ⟨A,hA⟩
  exact ⟨N,e,j,r,t,normalizeTransport path ang.1 (R 1) (ext.2.2.1 1) hn,ce,cj,hr,patch⟩

section Finish
open SmoothManifolds

variable {A P : Closed.{u} d} {C : Cobordism A L} {E : Cobordism A P}

lemma liftFace {W Y : Body.{u} (d+1)} (i : Face W L) (j : Face Y P)
    {f : W.X → Y.X} (hf : IsSmooth W.smooth Y.smooth f)
    {g : L.X → P.X} (h : ∀ x, j.map (g x) = f (i.map x)) :
    IsSmooth L.smooth P.smooth g := by
  have hs : IsSmooth L.smooth Y.smooth (j.map ∘ g) := by
    rw [show j.map ∘ g = f ∘ i.map from funext h]
    exact C3_1.compose (C3_1.faceParam i).sm hf
  have hp := C3_1.faceParam j
  have := P.closed.1
  have := Y.smooth.topologicalManifold.hausdorff
  have hc : Continuous j.map := continuous_iff_continuousAt.mpr fun x => (hp.sm x).1
  have cg : Continuous g := (hc.isClosedEmbedding hp.inj).isEmbedding.isInducing.continuous_iff.mpr
    (continuous_iff_continuousAt.mpr fun x => (hs x).1)
  exact SubmanifoldRestrictions.lift_through_immersion L.smooth Y.smooth P.smooth
    j.map g hp.sm hp.imm cg hs

/-- Identify the outgoing diffeomorphism from the image of the top of
the enlarged collar. No smooth parametrization of that image is needed. -/
lemma inverseOnEnds {f : C.W.X → E.W.X} (hf : IsDiffeomorphism C.W.smooth E.W.smooth f)
    (ht : range (f ∘ C.outgoing.map) = range E.outgoing.map) :
    ∃ (G : E.W.X → C.W.X) (g : P.X → L.X),
      IsDiffeomorphism E.W.smooth C.W.smooth G ∧ IsDiffeomorphism P.smooth L.smooth g ∧
      G ∘ E.outgoing.map = C.outgoing.map ∘ g ∧ Function.LeftInverse G f := by
  obtain ⟨sf,G,sG,hl,hr⟩ := hf
  choose u hu using (fun x => ht.subset (mem_range_self (f := f ∘ C.outgoing.map) x))
  choose g hg using (fun y => ht.symm.subset (mem_range_self (f := E.outgoing.map) y))
  have he (y) : C.outgoing.map (g y) = G (E.outgoing.map y) :=
    (hl _).symm.trans (congrArg G (hg y))
  refine ⟨G,g,⟨sG,f,sf,hr,hl⟩,⟨liftFace E.outgoing C.outgoing sG he,
    u,liftFace C.outgoing E.outgoing sf hu,?_,?_⟩,(funext he).symm,hl⟩
  · intro y
    exact (C3_1.faceParam E.outgoing).inj ((hu _).trans (hg y))
  · intro x
    exact (C3_1.faceParam C.outgoing).inj (hl.injective ((hg _).trans (hu x)))

lemma finish (c : Collared C) (i : C.W.X → E.W.X)
    (B : Absorption.Extension (n := d+1) L C.W E.W)
    (base : ∀ x, B.inner.j x 0 = C.outgoing.map x)
    (top : range (fun x => B.full.j x (B.len x)) = range E.outgoing.map)
    (fixed : ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
      c.left.j (x,s) ∈ B.U ∧ B.old (c.left.j (x,s)) = i (c.left.j (x,s))) :
    ∃ (G : E.W.X → C.W.X) (g : P.X → L.X),
      IsDiffeomorphism E.W.smooth C.W.smooth G ∧ IsDiffeomorphism P.smooth L.smooth g ∧
      G ∘ E.outgoing.map = C.outgoing.map ∘ g ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
        G (i (c.left.j (x,s))) = c.left.j (x,s) := by
  obtain ⟨f,ρ,hf,eq,_,_,_,one,formula⟩ := CollarExit.glue (n := d+1) L C.W E.W B
  have ht : f ∘ C.outgoing.map = fun x => B.full.j x (B.len x) := by
    funext x
    have hz := B.pos
    rw [Function.comp_apply,← base,(formula x).2 0 ⟨by linarith,le_rfl⟩,
      one 0 (by linarith),mul_one,zero_add]
  obtain ⟨G,g,hG,hg,ho,hL⟩ := inverseOnEnds (C := C) (E := E) hf (by rw [ht,top])
  obtain ⟨ε,hε,he⟩ := fixed
  refine ⟨G,g,hG,hg,ho,ε,hε,?_⟩
  intro x s hs
  obtain ⟨hm,hx⟩ := he x s hs
  rw [← hx,← eq hm,hL]

end Finish

namespace LocalField
open CancelData
open scoped ContDiff
variable [NeZero k] [NeZero q] (r : DRound.Rounding) (e e' : Width) (δ : Radius)

lemma compact (he : e.val < 1) (he' : e'.val < δ.val^2) :
    IsCompact (patch (k := k) (q := q) e e' δ) := by
  have closed : IsClosed (patch (k := k) (q := q) e e' δ) := by
    have cp : Continuous (@P k q _ _) := by unfold P Y; fun_prop
    have cy : Continuous (@Y k q _ _) := by unfold Y; fun_prop
    have cq : Continuous (@Q k q _ _ δ) := by unfold Q; fun_prop
    exact (isClosed_le continuous_const continuous_snd.fst).inter
      ((isClosed_le continuous_const cp).union ((isClosed_le cy continuous_const).inter
        (isClosed_le continuous_const cq)))
  refine (isCompact_closedBall (0 : Point k q) 5).of_isClosed_subset closed ?_
  intro p hp
  obtain ⟨hh,hp⟩ := hp
  have h : Y p ≤ 5 ∧ ‖p.2.2‖ ≤ 5 := by
    rcases hp with h|⟨h,hq⟩
    · unfold P at h
      constructor
      · nlinarith [sq_nonneg ‖p.2.2‖]
      · nlinarith [sq_nonneg (Y p - 3)]
    · unfold Q at hq
      exact ⟨by linarith,by nlinarith [δ.property.1,δ.property.2]⟩
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,
    abs_of_nonneg hh]
  unfold Y at h
  exact max_le (by nlinarith [h.1]) (max_le (by nlinarith [h.1,sq_nonneg ‖p.1‖]) h.2)

private lemma flatMax (w : Width) {s t : ℝ} (h : w.val < s-t) : CancelData.M r w s t = s :=
  (((r w.val w.property).choose_spec.2.2.2.2 s t).2.2.1
    (h.le.trans (le_abs_self _))).trans (max_eq_left (by linarith [w.property]))

private lemma negative (w : Width) {s t : ℝ} (hs : s < 0) (ht : t < -w.val) :
    CancelData.M r w s t < 0 := by
  by_cases h : w.val < s-t
  · rw [flatMax r w h]; exact hs
  have lip := (r w.val w.property).choose_spec.2.1.dist_le_mul (s-t) w.val
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,
    ((r w.val w.property).choose_spec.2.2.1 w.val).2.2.2
      (le_abs_self _),abs_of_pos w.property,abs_of_nonpos (by linarith : s-t-w.val ≤ 0)] at lip
  unfold CancelData.M DRound.smoothMax
  linarith! [(abs_le.mp lip).2]

lemma unchanged {p : Point k q} (hp : p ∉ patch e e' δ) (hh : 0 ≤ p.2.1)
    (hz : 0 ≤ level r e e' δ p) :
    p.2.1 = 0 ∧ level r e e' δ =ᶠ[𝓝 p] fun x => -x.2.1 := by
  have hP : P p < -e.val := lt_of_not_ge fun h => hp ⟨hh,.inl h⟩
  have hQ (hy : Y p ≤ 3) : Q δ p < -e'.val :=
    lt_of_not_ge fun h => hp ⟨hh,.inr ⟨hy,h⟩⟩
  have z : p.2.1 = 0 := by
    by_contra hn
    have neg : H r e p < 0 := negative r e (neg_neg_of_pos (lt_of_le_of_ne hh (Ne.symm hn))) hP
    unfold level at hz
    split at hz
    · exact hz.not_gt (negative r e' neg (hQ ‹_›))
    · exact hz.not_gt neg
  refine ⟨z,?_⟩
  have a : ∀ᶠ x in 𝓝 p, e.val < -x.2.1 - P x :=
    (show Continuous (fun x : Point k q => -x.2.1 - P x) by unfold P Y; fun_prop).continuousAt.eventually
      (lt_mem_nhds (by change e.val < -p.2.1 - P p; linarith))
  have b : ∀ᶠ x in 𝓝 p, Y x ≤ 3 → e'.val < -x.2.1 - Q δ x := by
    by_cases h : Y p ≤ 3
    · have c := (show Continuous (fun x : Point k q => -x.2.1 - Q δ x) by unfold Q; fun_prop)
      filter_upwards [c.continuousAt.eventually (lt_mem_nhds
        (show e'.val < -p.2.1 - Q δ p by linarith [hQ h]))] with x hx
      exact fun _ => hx
    have c : Continuous (@Y k q _ _) := by unfold Y; fun_prop
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge h))] with x hx
    exact fun he => (not_lt.mpr he hx).elim
  filter_upwards [a,b] with x hx hy
  unfold level H
  rw [flatMax r e hx]
  split
  · exact flatMax r e' (hy ‹_›)
  · rfl

/-- Extend by the unit vertical field across the complement of any open
chart neighborhood of the active region. -/
theorem cutoff (he : e.val < 1) (he' : e'.val < δ.val^2)
    (U : Set (Point k q)) (ho : IsOpen U) (hu : patch e e' δ ⊆ U)
    (lam : ℝ) (hl : 20 / δ.val^2 ≤ lam) :
    ∃ W : Point k q → Point k q, ContDiff ℝ ∞ W ∧
      (∀ p ∈ patch e e' δ, W =ᶠ[𝓝 p] CancelData.V lam) ∧
      (∀ p ∉ U, W =ᶠ[𝓝 p] fun _ => (0,1,0)) ∧
      (∀ p, 0 ≤ p.2.1 → 1 ≤ (W p).2.1) ∧
      ∀ p, 0 ≤ p.2.1 → level r e e' δ p = 0 →
        fderiv ℝ (level r e e' δ) p (W p) < 0 := by
  have hc := (compact (k := k) (q := q) e e' δ he he').isClosed
  obtain ⟨O,hO,hk,hs⟩ := normal_exists_closure_subset hc ho hu
  obtain ⟨D,hD,hd,hdo⟩ := normal_exists_closure_subset hc hO hk
  obtain ⟨χ,hχ,hr,hsp,hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hO isClosed_closure hdo
  let v : Point k q := (0,1,0)
  let W : Point k q → Point k q := fun p => v + χ p • (CancelData.V lam p - v)
  obtain ⟨hv,_,out⟩ := SCancelField.outward (k := k) (q := q) r e e' δ he' lam hl
  have near (p) (hp : p ∈ patch e e' δ) : W =ᶠ[𝓝 p] CancelData.V lam := by
    filter_upwards [hD.eventually_mem (hd hp)] with x hx
    simp [W,(hone x).mp (subset_closure hx)]
  have rising (p : Point k q) (hp : 0 ≤ p.2.1) : 1 ≤ (W p).2.1 := by
    change 1 ≤ 1 + χ p * (p.2.1 + 1 - 1)
    exact le_add_of_nonneg_right (mul_nonneg (hr (mem_range_self p)).1 (by linarith))
  refine ⟨W,contDiff_const.add (hχ.smul (hv.sub contDiff_const)),near,?_,rising,?_⟩
  · intro p hp
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem
      (show p ∈ (closure O)ᶜ from fun h => hp (hs h))] with x hx
    have hx' : x ∉ Function.support χ := by rw [hsp]; exact fun h => hx (subset_closure h)
    simp [W,Function.notMem_support.mp hx',v]
  intro p hh hz
  by_cases hp : p ∈ patch e e' δ
  · rw [(near p hp).self_of_nhds]
    exact ((out p).2.2.2 hz).2
  have flat := (unchanged r e e' δ hp hh hz.ge).2
  let T : Point k q →L[ℝ] ℝ := -(ContinuousLinearMap.fst ℝ ℝ (HandleData.V q)).comp
    (ContinuousLinearMap.snd ℝ (HandleData.V k) (ℝ × HandleData.V q))
  have ht : HasFDerivAt (level r e e' δ) T p :=
    T.hasFDerivAt.congr_of_eventuallyEq flat
  rw [ht.fderiv]
  change -(W p).2.1 < 0
  linarith [rising p hh]

end LocalField

section Labels
open ChartRescale FirstChart FramedExpansion Surgery.CrossingProof Metric
open scoped ContDiff
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

/-- A smooth family of disk embeddings acts on the normal labels of a
framing. Only the disk coordinate needs inverse function estimates. -/
lemma varyLabels (F : Framing M (k+1) q) (b : unitInterval → Disk q → Disk q)
    (smooth : ∀ {n} {s : Set (SmoothManifolds.ModelData.Euclidean n)} {x : s}
      (t : s → unitInterval) (z : s → Disk q), Germ x (fun y => (t y).val) →
      Germ x (fun y => (z y).val) → Germ x (fun y => (b (t y) (z y)).val))
    (emb : ∀ t, IsEmbedding (b t))
    (recover : ∀ t, ∀ {n} {s : Set (SmoothManifolds.ModelData.Euclidean n)} {x : s}
      (z : s → Disk q), ContinuousAt z x →
      Germ x (fun y => (b t (z y)).val) → Germ x (fun y => (z y).val)) :
    ∃ B : unitInterval → Framing M (k+1) q, Isotopy B ∧
      ∀ t p, (B t).a p = F.a (p.1,b t p.2) := by
  let m (t : unitInterval) : Wall (k+1) q → Wall (k+1) q := Prod.map id (b t)
  have me (t) : IsEmbedding (m t) := IsEmbedding.id.prodMap (emb t)
  have test (t) (p) : matchesAt (wallPlots (k+1) q) (wallPlots (k+1) q) (m t) p := by
    intro n s f x _
    constructor
    · intro h
      have g : Germ x (fun y => ((f y).1.val,(f y).2.val)) := h
      exact g.fst.pair (smooth (fun _ => t) (Prod.snd ∘ f)
        ⟨univ,isOpen_univ,mem_univ _,fun _ => t.val,contDiffOn_const,EventuallyEq.rfl⟩ g.snd)
    · intro h
      have g : Germ x (fun y => ((f y).1.val,(b t (f y).2).val)) := h
      exact g.fst.pair (recover t (Prod.snd ∘ f) ((emb t).isInducing.continuousAt_iff.mpr
        (IsInducing.subtypeVal.continuousAt_iff.mpr g.snd.cont)) g.snd)
  let B (t) : Framing M (k+1) q :=
    ⟨F.dim,F.a ∘ m t,F.emb.comp (me t),Surgery.Remark.Preserves.comp F.smooth (test t)⟩
  refine ⟨B,?_,fun _ _ => rfl⟩
  intro n s f x hf
  have g : Germ x (fun y => ((f y).1.val,(f y).2.1.val,(f y).2.2.val)) := hf
  apply (F.smooth _ n s (fun y => m (f y).1 (f y).2) x rfl).mp
  exact g.snd.fst.pair (smooth (fun y => (f y).1) (fun y => (f y).2.2) g.fst g.snd.snd)

lemma deformationTransport (F : Framing M (k+1) q) {J : V q → V q}
    (h : Deformation J 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℝ, 0 < ρ → ρ < r →
      ∃ N : Framing M (k+1) q, Transport F N ∧
        ∀ p, ∃ z : Disk q, z.val = J (ρ • p.2.val) ∧ N.a p = F.a (p.1,z) := by
  obtain ⟨Q,r,H,_,hr,hu,hh,hend,_⟩ := h
  refine ⟨r,hr,?_⟩
  intro ρ hρ hs
  let z (v : Disk q) := ρ • v.val
  have small (v) : z v ∈ ball (0 : V q) r := by
    rw [mem_ball,dist_zero_right]
    unfold z
    rw [norm_smul,Real.norm_of_nonneg hρ.le]
    exact (mul_le_of_le_one_right hρ.le v.property).trans_lt hs
  let t (s : unitInterval) : unitInterval := ⟨1-s.val,sub_nonneg.mpr s.property.2,
    sub_le_self _ s.property.1⟩
  let b (s : unitInterval) (v : Disk q) : Disk q :=
    ⟨H ((t s).val,z v),by
      have hm := ((hh _ (t s).property).2.2 _ (small v)).1
      rw [mem_ball,dist_zero_right] at hm
      exact hm.le⟩
  have inj (s) : Function.Injective (b s) := by
    intro v w e
    exact Subtype.ext (smul_right_injective _ hρ.ne'
      ((hh _ (t s).property).2.1 (small v) (small w) (congrArg Subtype.val e)))
  have emb (s) : IsEmbedding (b s) := by
    have hc : Continuous (b s) := by
      apply IsInducing.subtypeVal.continuous_iff.mpr
      apply continuous_iff_continuousAt.mpr
      intro v
      exact (((hh _ (t s).property).2.2 _ (small v)).2.1.self_of_nhds.continuousAt.comp
        (f := fun w => ((t s).val,z w)) (by unfold z; fun_prop))
    exact (hc.isClosedEmbedding (inj s)).isEmbedding
  obtain ⟨B,hB,eq⟩ := varyLabels F b (by
    intro n S x a v ha hv
    exact onLocal ((ha.map (fun u => 1-u) (contDiff_const.sub contDiff_id)).pair
      (hv.map (fun u => ρ • u) ((contDiff_const (c := ρ)).smul contDiff_id))) H
        ((hh _ (t (a x)).property).2.2 _ (small (v x))).2.1) emb (by
    intro s n S x v hv hb
    have hz : ContinuousAt (z ∘ v) x :=
      (continuousAt_const (y := ρ)).smul (continuousAt_subtype_val.comp hv)
    have hd := ((hh _ (t s).property).2.2 _ (small (v x))).2
    have g := recoverGerm hz (fun w => H ((t s).val,w))
      (((continuousAt_const.prodMk continuousAt_id).eventually hd.1).mono
        fun w hw => hw.comp w (contDiffAt_const.prodMk contDiffAt_id)) hd.2.1 hb
    exact (g.map (fun w => ρ⁻¹ • w) ((contDiff_const (c := ρ⁻¹)).smul contDiff_id)).replace
      (Eventually.of_forall fun y => inv_smul_smul₀ hρ.ne' _))
  refine ⟨B 1,?_,fun p => ⟨b 1 p.2,?_,eq _ _⟩⟩
  · obtain ⟨A,hA,h0,ha⟩ := Surgery.shrinkAttachment F ρ hρ (hs.trans hu).le
    rw [← h0]
    refine Transport.trans (N := B 0) (byIsotopy A hA (rotate _ Q.symm) ?_)
      (byIsotopy B hB (rotate _ (LinearIsometryEquiv.refl ℝ _)) (fun _ => rfl))
    intro p
    obtain ⟨w,hw,hp⟩ := ha 1 p
    rw [hp,eq]
    apply congrArg F.a
    refine Prod.ext rfl (Subtype.ext ?_)
    let v := (rotate (k+1) Q.symm).foot p
    change w.val = H ((t 0).val,z v.2)
    rw [show (t 0).val = 1 by simp [t],(hend _ (small _)).2,hw]
    change (1-(1:ℝ)+1*ρ) • p.2.val = Q (ρ • Q.symm p.2.val)
    simp
  · change H ((t 1).val,z p.2) = _
    rw [show (t 1).val = 0 by simp [t],(hend _ (small _)).1]

theorem normalizeCentral [NeZero k] [NeZero q] (B : Replacement a M) (h : SingleCrossing B F) :
    ∃ (U : Framing M (k+1) q) (e : Coordinates k) (C : Axes q) (ρ b : ℝ),
      Transport F U ∧ Chart e ∧ 0 < ρ ∧ ρ < 1/4 ∧ 0 < b ∧ 2*b < 1 ∧
      (∀ x : Disk k, ‖x.val‖ ≤ 2*b → x.val ∈ e.target) ∧ Central B U e C ρ b := by
  obtain ⟨N,e,j,r,b,tr,ce,cj,hr,patch⟩ := normalize B h
  obtain ⟨C,hC⟩ := orient (j.symm 0) (-1) (by norm_num)
  let f (x : V q) := (-Real.sqrt (1-‖x‖^2),x)
  have pos (x : V q) (hx : x ∈ ball 0 1) : 0 < 1-‖x‖^2 := by
    rw [mem_ball,dist_zero_right] at hx
    nlinarith [norm_nonneg x]
  have sm : NearSmooth f := by
    refine ⟨ball 0 1,isOpen_ball,mem_ball_self one_pos,?_⟩
    exact (((contDiffOn_const.sub (contDiffOn_id.norm_sq ℝ)).sqrt
      (fun x hx => (pos x hx).ne')).neg).prodMk contDiffOn_id
  have sphere : ∀ᶠ x in 𝓝 (0 : V q), energy (f x) = 1 ∧ (f x).2 = x := by
    filter_upwards [ball_mem_nhds (0 : V q) one_pos] with x hx
    exact ⟨by simp [energy,f,Real.sq_sqrt (pos x hx).le],rfl⟩
  obtain ⟨J,_,loc,_,deform,_⟩ := transition cj C f Prod.snd sm contDiffAt_snd
    (by simp [f,hC]) sphere r hr
  obtain ⟨s,hs,localize⟩ := nhds_basis_ball.mem_iff.mp loc
  obtain ⟨t,ht,path⟩ := deformationTransport N (deform 1 one_pos)
  obtain ⟨ρ,hρ,hu⟩ := exists_between (lt_min ht (lt_min hs (by norm_num : (0:ℝ) < 1/4)))
  obtain ⟨ht',hs',hm⟩ := (lt_min_iff.mp hu).imp_right lt_min_iff.mp
  obtain ⟨U,move,expr⟩ := path ρ hρ ht'
  refine ⟨U,e,C,ρ,b,tr.trans move,ce,hρ,hm,patch.1,patch.2.1,fun x hx => (patch.2.2.2 x hx).1,?_⟩
  intro w z x hx y
  have hz : ρ • z.val ∈ ball (0 : V q) s := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hρ.le]
    exact (mul_le_of_le_one_right hρ.le z.property).trans_lt hs'
  obtain ⟨u,hu,eq⟩ := expr (w,z)
  have label : C.split (j.symm (r • u.val)).val = f (ρ • z.val) := by
    rw [hu]
    exact (localize hz).2
  rw [eq,(patch.2.2.2 x hx).2]
  exact and_congr_right fun _ => ⟨fun hy => by rw [hy]; exact label,
    fun hy => Subtype.ext (C.split.injective (hy.trans label.symm))⟩

end Labels

section Margin
open CancelData (Radius Width)
open Radial (longitude)

/-- The final restriction to a positive subradius also transports the
actual second attachment, independently of the trace comparison. -/
lemma restrictMargin {ρ : ℝ} {δ : Radius} (hd : δ.val < ρ)
    (eq : ∀ p : Wall (k+1) q, ∃ z : Disk q, ‖z.val‖ < 1 ∧
      ρ • z.val = δ.val • p.2.val ∧ U.a p = N.a (p.1,z)) : Transport N U := by
  have hp := δ.property.1.trans hd
  obtain ⟨B,hB,h0,hb⟩ := Surgery.shrinkAttachment N (δ.val / ρ)
    (div_pos δ.property.1 hp) ((div_lt_one hp).mpr hd).le
  rw [← h0]
  apply byIsotopy B hB (rotate _ (LinearIsometryEquiv.refl ℝ _))
  intro p
  change (B 1).a p = U.a p
  obtain ⟨z,_,hz,he⟩ := eq p
  obtain ⟨w,hw,hw'⟩ := hb 1 p
  have hzw : w = z := by
    apply Subtype.ext
    apply smul_right_injective (V q) hp.ne'
    simp only [hw,show (1 : unitInterval).val = (1 : ℝ) from rfl,sub_self,one_mul,zero_add,
      smul_smul,mul_div_cancel₀ _ hp.ne',hz]
  rw [hw',hzw,he]

variable [NeZero k] [NeZero q] {r : DRound.Rounding} {w : Width}

/-- Every point of the actual upper wall is assigned its prescribed
boundary point. Beyond the smooth seam the flat coordinates are recovered
by a single open chart even at the rim of the smaller label disk. -/
lemma marginChart (B : Replacement a M) (T : Balls k q r w)
    {ρ : ℝ} {δ : Radius} (hd : δ.val < ρ) (hc : oldChart B N T ρ)
    (eq : ∀ p : Wall (k+1) q, ∃ z : Disk q, ‖z.val‖ < 1 ∧
      ρ • z.val = δ.val • p.2.val ∧ U.a p = N.a (p.1,z)) :
    Transport N U ∧
    ∃ i : band T ρ → complement a,
      openProduct (ambient (flat T ρ)) (charts L.smooth) (Subtype.val ∘ i) ∧
      ∀ p : Wall (k+1) q, edge T δ.val p ∈ frontier (CancelData.B r w (δ.val • p.2.val)) ∧
        (w.val < longitude (δ.val • p.2.val) (edge T δ.val p) →
          ∃ v : band T ρ, B.keep (i v) = U.a p ∧ (i v).val ∉ range a.a ∧
            (edge T δ.val p).2 = 0 ∧ flat T ρ v = ((edge T δ.val p).1,δ.val • p.2.val)) := by
  obtain ⟨_,_,_,i,hi,op⟩ := hc
  refine ⟨restrictMargin hd eq,i,op,?_⟩
  intro p
  have small : ‖δ.val • p.2.val‖ < 1/3 := by
    rw [norm_smul,Real.norm_of_nonneg δ.property.1.le]
    exact (mul_le_of_le_one_right δ.property.1.le p.2.property).trans_lt
      (δ.property.2.trans (by norm_num))
  refine ⟨((T.forward _ small _ p.1.property.le).2.2.2).mp p.1.property,?_⟩
  intro hl
  obtain ⟨z,hz,ez,hp⟩ := eq p
  have ee : edge T ρ (p.1,z) = edge T δ.val p := by simp [edge,ez]
  let v : band T ρ := ⟨(p.1,z),hz,by
    change w.val < longitude (ρ • z.val) (edge T ρ (p.1,z))
    rwa [ez,ee]⟩
  obtain ⟨e,hx,hf⟩ := hi v
  refine ⟨v,e.trans hp.symm,hx,?_,?_⟩
  · rw [← ee]; exact hf
  · change ((edge T ρ (p.1,z)).1,ρ • z.val) = _
    rw [ee,ez]

end Margin
end JointTopology.Cancellation

namespace JointTopology.Cancellation.FlowCollar
open HandleData Absorption CollarExit SmoothManifolds MapData ModelData
  TangentBundleData VectorFieldData MaximalFlowData Set Filter Topology
universe u
variable {d : ℕ} {Z : Type u} [TopologicalSpace Z]
  {S : Manifold (d+1) .euclidean Z} {D : Set Z} {h : Z → ℝ}
  {L : Closed.{u} d} {W : Body.{u} (d+1)}
local notation "ωs" => (⊤ : ℕ∞)

section Germs
variable {X : Body.{u} (d+1)} {x : X.X} {g : X.X → Z} {t : X.X → ℝ}

lemma scalarContinuous (ht : Scalar X t x) : ContinuousAt t x := by
  obtain ⟨e,he,hx⟩ := X.smooth.smoothStructure.property.1.1 x
  obtain ⟨U,o,m,T,c,a⟩ := ht e he hx
  exact ((c.continuousOn.continuousAt (o.mem_nhds m)).comp
    (f := fun y => (e y).val) (continuousAt_subtype_val.comp (e.continuousAt hx))).congr a

lemma pullScalar (hg : InSpace S X g x) {b : Z → ℝ} (hb : ScalarAt S b (g x)) :
    Scalar X (b ∘ g) x := by
  intro e he hx
  obtain ⟨c,hc,hy⟩ := S.smoothStructure.property.1.1 (g x)
  obtain ⟨U,ou,mu,G,cg,eg⟩ := hg.2 e he c hc hx hy
  obtain ⟨V,ov,mv,B,cb,eb⟩ := hb c hc hy
  have hm : G (e x).val ∈ V := by
    rw [show G (e x).val = (c (g x)).val from eg.eq_of_nhds]
    exact mv
  refine ⟨U ∩ G ⁻¹' V,cg.continuousOn.isOpen_inter_preimage ou ov,⟨mu,hm⟩,B ∘ G,
    cb.comp (cg.mono inter_subset_left) (fun _ hy => hy.2),?_⟩
  filter_upwards [eg,hg.1.eventually eb] with y hy hz
  exact (congrArg B hy).trans hz

lemma flowGerm {F : CurveFamily Z} (hg : InSpace S X g x) (ht : Scalar X t x)
    (hf : FlowSmoothAt S F (t x,g x)) :
    InSpace S X (fun y => F.curve (g y) (t y)) x := by
  have ct : ContinuousAt (fun y => (t y,g y)) x := (scalarContinuous ht).prodMk hg.1
  refine ⟨hf.1.comp (f := fun y => (t y,g y)) ct,?_⟩
  intro e he a ha hx hz
  obtain ⟨c,hc,hy⟩ := S.smoothStructure.property.1.1 (g x)
  obtain ⟨U,ou,mu,G,cg,eg⟩ := hg.2 e he c hc hx hy
  obtain ⟨V,ov,mv,T,cs,et⟩ := ht e he hx
  obtain ⟨O,oo,mo,H,ch,eh⟩ := hf.2 c hc a ha hy hz
  let K := fun p => (T p,G p)
  have ck : ContDiffOn ℝ ωs K (V ∩ U) :=
    (cs.mono inter_subset_left).prodMk (cg.mono inter_subset_right)
  have hm : K (e x).val ∈ O := by
    rw [show K (e x).val = (t x,(c (g x)).val) from Prod.ext et.eq_of_nhds eg.eq_of_nhds]
    exact mo
  refine ⟨(V ∩ U) ∩ K ⁻¹' O,ck.continuousOn.isOpen_inter_preimage (ov.inter ou) oo,
    ⟨⟨mv,mu⟩,hm⟩,H ∘ K,ch.comp (ck.mono inter_subset_left) (fun _ h => h.2),?_⟩
  filter_upwards [et,eg,ct.eventually eh] with y ty gy ey
  exact (congrArg H (show K (e y).val = (t y,(c (g y)).val) from Prod.ext ty gy)).trans ey

lemma negate (ht : Scalar X t x) : Scalar X (fun y => -t y) x := by
  intro e he hx
  obtain ⟨U,o,m,T,c,a⟩ := ht e he hx
  exact ⟨U,o,m,fun z => -T z,c.neg,a.mono fun _ h => congrArg Neg.neg h⟩
end Germs

lemma Ground.mem (A : Ground S D h L) (p : L.X) : A.i p ∈ base D h :=
  A.image ▸ mem_range_self p

/-- The open inward end is chosen uniformly inside a wider closed strip.
The inverse function theorem is only needed on that wider strip. -/
structure Tube (S : Manifold (d+1) .euclidean Z) (D : Set Z) (h : Z → ℝ) where
  F : CurveFamily Z
  b : Z → ℝ
  η : ℝ
  width : ℝ
  pos : 0 < width
  lt : width < η
  nonneg : ∀ p ∈ base D h, 0 ≤ b p
  smooth : ∀ p, ScalarAt S b p
  joint : Continuous (MaximalFlowData.flow F)
  zero : ∀ p, F.curve p 0 = p
  coord : CollarExit.Coordinates S D h F η b
  low : ∀ p ∈ base D h, ∀ t ∈ Icc (-η) (b p), h (F.curve p t) ≤ 0 ↔ t ≤ 0
  near : ∀ p ∈ base D h, ∀ t ∈ Ioc (-width) (b p),
    follow F '' strip (base D h) η b ∈ 𝓝[D] (F.curve p t)
  compact : ∀ a : ℝ, IsCompact (strip (base D h) a b)
  baseCompact : IsCompact (base D h)

theorem tubeExists {B : TangentBundleStructure S} {V : Section S}
    (E : Enlargement B D h V) : Nonempty (Tube S D h) := by
  obtain ⟨X,F,A⟩ := CollarExit.extension E
  obtain ⟨m,b,cb,hb⟩ := Extended.smooth_times E A
  obtain ⟨η,pos,hin⟩ := Extended.uniform_inward E A
  have co := Extended.coordinates E A hb hin cb pos
  let C := follow F '' strip (base D h) η b
  let O := interior {z : Z | z ∈ D → z ∈ C}
  have sub : {(0 : ℝ)} ×ˢ base D h ⊆ MaximalFlowData.flow F ⁻¹' O := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    change t = 0 at ht
    subst t
    change F.curve p 0 ∈ O
    rw [(A.maximal p).2.1]
    exact mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp
      (show ∀ᶠ z in 𝓝[D] p, z ∈ C from co.2.2.2.1 p ⟨hp.1,hp.2.ge⟩))
  obtain ⟨T,U,ot,_,ht,hu,hs⟩ := generalized_tube_lemma isCompact_singleton
    (Extended.base_compact E) (isOpen_interior.preimage A.joint) sub
  obtain ⟨l,hl,hs'⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (mem_nhdsWithin_of_mem_nhds (ot.mem_nhds (ht (mem_singleton 0))))
  obtain ⟨w,hw,hle⟩ := exists_between (lt_min pos (neg_pos.mpr hl))
  obtain ⟨hwη,hwl⟩ := lt_min_iff.mp hle
  refine ⟨⟨F,b,η,w,hw,hwη,fun p hp => (hb p hp).1.1,cb,A.joint,
    fun p => (A.maximal p).2.1,co,?_,?_,Extended.compact_strip E A hb,Extended.base_compact E⟩⟩
  · intro p hp t ht
    rcases lt_trichotomy t 0 with hneg|rfl|hpos
    · exact iff_of_true (hin p hp t ⟨ht.1,hneg⟩).2.le hneg.le
    · rw [(A.maximal p).2.1,hp.2]
    · have hh := Extended.positive E A hp hpos
        (fun s hst => (hb p hp).2.2.1 s ⟨hst.1,hst.2.trans ht.2⟩)
      exact iff_of_false hh.not_ge hpos.not_ge
  intro p hp t ht'
  rcases lt_or_ge t 0 with hn|hn
  · have hO : F.curve p t ∈ O := hs (show (t,p) ∈ T ×ˢ U from
      ⟨hs' ⟨by linarith [ht'.1],hn⟩,hu hp⟩)
    exact eventually_nhdsWithin_iff.mpr (mem_interior_iff_mem_nhds.mp hO)
  exact co.2.2.2.1 _ ((hb p hp).2.2.1 t ⟨hn,ht'.2⟩)

namespace Tube
variable (T : Tube S D h) (A : Ground S D h L)

lemma inStrip {p : Z} {t : ℝ} (hp : p ∈ base D h) (ht : t ∈ Ioc (-T.width) (T.b p)) :
    (p,t) ∈ strip (base D h) T.η T.b :=
  ⟨hp,((neg_lt_neg T.lt).trans ht.1).le,ht.2⟩

lemma inside {p : Z} {t : ℝ} (hp : p ∈ base D h) (ht : t ∈ Ioc (-T.width) (T.b p)) :
    T.F.curve p t ∈ D :=
  T.coord.2.1 ⟨(p,t),T.inStrip hp ht,rfl⟩

lemma back {p : Z} {t : ℝ} (hp : p ∈ base D h) (ht : t ∈ Ioc (-T.width) (T.b p))
    {X : Body.{u} (d+1)} {g : X.X → Z} {x : X.X} (hg : InSpace S X g x)
    (gd : ∀ᶠ y in 𝓝 x, g y ∈ D) (eq : g x = T.F.curve p t) :
    ∃ (f : X.X → L.X) (s : X.X → ℝ),
      BaseGerm (n := d+1) L X f x ∧ Scalar X s x ∧
      ∀ᶠ y in 𝓝 x, s y ∈ Ioc (-T.width) (T.b (A.i (f y))) ∧
        g y = T.F.curve (A.i (f y)) (s y) := by
  let C := follow T.F '' strip (base D h) T.η T.b
  have hz := T.inStrip hp ht
  obtain ⟨s,hs,he⟩ := (T.coord.2.2.2.2 _ hz).2.2.2.2
  have sc : Scalar X (s ∘ g) x := pullScalar hg (by rw [eq]; exact hs)
  have gc : ∀ᶠ y in 𝓝 x, g y ∈ C := by
    have a : ∀ᶠ z in 𝓝[D] (g x), z ∈ C := by rw [eq]; exact T.near p hp t ht
    exact gd.mp (hg.1.eventually (eventually_nhdsWithin_iff.mp a))
  have gt : Tendsto g (𝓝 x) (𝓝[C] (follow T.F (p,t))) :=
    tendsto_nhdsWithin_iff.mpr ⟨by rw [← show g x = follow T.F (p,t) from eq]; exact hg.1,gc⟩
  have inv := gt.eventually he
  have i0 := inv.self_of_nhds
  have time : s (g x) = t := congrArg Prod.snd
    (T.coord.1 i0.2.2.1 hz (i0.2.2.2.trans eq))
  have ig := flowGerm hg (negate sc) i0.2.1
  obtain ⟨f,hf,ef⟩ := A.lift X _ x ig (inv.mono fun _ hy => hy.2.2.1.1)
  refine ⟨f,s ∘ g,hf,sc,?_⟩
  have lo : -T.width < (s ∘ g) x := by rw [Function.comp_apply,time]; exact ht.1
  filter_upwards [inv,ef,(scalarContinuous sc).eventually (lt_mem_nhds lo)] with y hy ey ly
  change A.i (f y) = T.F.curve (g y) (-s (g y)) at ey
  rw [ey]
  exact ⟨⟨ly,hy.2.2.1.2.2⟩,hy.2.2.2.symm⟩

/-- A side of the common flow chart. For the original body the upper
limit is zero. For the enlarged one it is the first exit time. -/
structure Side (T : Tube S D h) (W : Body.{u} (d+1)) where
  R : Set Z
  sub : R ⊆ D
  chart : Region S R W
  top : Z → ℝ
  bound : ∀ p ∈ base D h, top p ≤ T.b p
  domain : ∀ p ∈ base D h, ∀ t ∈ Ioc (-T.width) (T.b p),
    T.F.curve p t ∈ R ↔ t ≤ top p
  face : ∀ p ∈ base D h, ∀ t ∈ Ioc (-T.width) (top p),
    chart.put (T.F.curve p t) ∈ boundary W.smooth ↔ t = top p

namespace Side
variable {T : Tube S D h} (J : Side T W)
lemma extend {p : Z} {t : ℝ} (hp : p ∈ base D h) (ht : t ∈ Ioc (-T.width) (J.top p)) :
    t ∈ Ioc (-T.width) (T.b p) := ⟨ht.1,ht.2.trans (J.bound p hp)⟩

lemma mem {p : Z} {t : ℝ} (hp : p ∈ base D h) (ht : t ∈ Ioc (-T.width) (J.top p)) :
    T.F.curve p t ∈ J.R := (J.domain p hp t (J.extend hp ht)).mpr ht.2

def patch (J : Side T W) : Patch (n := d+1) L W T.width (J.top ∘ A.i) where
  j p t := J.chart.put (T.F.curve (A.i p) t)
  inj p t q s ht hs eq := by
    have e := J.chart.inj (J.mem (A.mem p) ht) (J.mem (A.mem q) hs) eq
    have he := T.coord.1 (T.inStrip (A.mem p) (J.extend (A.mem p) ht))
      (T.inStrip (A.mem q) (J.extend (A.mem q) hs)) e
    exact ⟨A.inj (congrArg Prod.fst he),congrArg Prod.snd he⟩
  face p t ht := J.face _ (A.mem p) t ht
  test X f x hx := by
    obtain ⟨p,t,ht,eq⟩ := hx
    rw [J.chart.test X f x _ (J.mem (A.mem p) ht) eq]
    constructor
    · rintro ⟨g,hg,hf⟩
      obtain ⟨q,s,hq,hs,ev⟩ := T.back A (A.mem p) (J.extend (A.mem p) ht) hg
        (hf.mono fun _ hy => J.sub hy.1)
        (J.chart.inj hf.self_of_nhds.1 (J.mem (A.mem p) ht) (hf.self_of_nhds.2.symm.trans eq))
      refine ⟨q,s,hq,hs,?_⟩
      filter_upwards [hf,ev] with y hy ey
      rw [ey.2] at hy
      exact ⟨⟨ey.1.1,(J.domain _ (A.mem _) _ ey.1).mp hy.1⟩,hy.2⟩
    · rintro ⟨q,s,hq,hs,ev⟩
      have hm := J.extend (A.mem _) ev.self_of_nhds.1
      refine ⟨_,flowGerm (A.push X q x hq) hs
        (T.coord.2.2.2.2 _ (T.inStrip (A.mem _) hm)).2.1,?_⟩
      exact ev.mono fun _ hy => ⟨J.mem (A.mem _) hy.1,hy.2⟩
end Side

end Tube
end JointTopology.Cancellation.FlowCollar

namespace JointTopology.Cancellation.FlowCollar
open HandleData Absorption CollarExit SmoothManifolds MapData ModelData
  TangentBundleData VectorFieldData MaximalFlowData Set Filter Topology
universe u
variable {d : ℕ} {Z : Type u} [TopologicalSpace Z]
  {S : Manifold (d+1) .euclidean Z} {D : Set Z} {h : Z → ℝ}
  {L : Closed.{u} d} {W Y : Body.{u} (d+1)}

section ChangeTarget
variable {Y' : Body.{u} (d+1)} {K : Y.X → Y'.X}

private lemma diffeo_bijective (hK : IsDiffeomorphism Y.smooth Y'.smooth K) :
    Function.Bijective K := by
  obtain ⟨_,_,left,right⟩ := hK.2
  exact ⟨left.injective,right.surjective⟩

private lemma germ_postcomp (hK : IsDiffeomorphism Y.smooth Y'.smooth K)
    (X : Body.{u} (d+1)) (f : X.X → Y.X) (x : X.X) :
    Germ X Y f x ↔ Germ X Y' (K ∘ f) x := by
  constructor
  · intro hf
    exact manifoldContDiffAt_comp Y.smooth.smoothStructure.property.1.1 hf (hK.1 _)
  · intro hf
    obtain ⟨J,hJ,left,_⟩ := hK.2
    exact manifoldContDiffAt_congr
      (manifoldContDiffAt_comp Y'.smooth.smoothStructure.property.1.1 hf (hJ _))
      (Eventually.of_forall fun y => left (f y))

/-- Transport a region's chart test using the smooth inverse on the target. -/
def Region.postcomp (R : Region S D Y) (hK : IsDiffeomorphism Y.smooth Y'.smooth K) :
    Region S D Y' where
  put := K ∘ R.put
  inj := (diffeo_bijective hK).1.comp_injOn R.inj
  cont := (continuous_iff_continuousAt.mpr fun y => (hK.1 y).1).comp_continuousOn R.cont
  test X f x z hz eq := by
    obtain ⟨J,sJ,left,right⟩ := hK.2
    have hJ : IsDiffeomorphism Y'.smooth Y.smooth J := ⟨sJ,K,hK.1,right,left⟩
    have ex : (J ∘ f) x = R.put z := (congrArg J eq).trans (left _)
    rw [germ_postcomp hJ X f x, R.test X _ x z hz ex]
    refine exists_congr fun g => and_congr_right fun _ => eventually_congr ?_
    exact Eventually.of_forall fun y => and_congr_right fun _ =>
      right.injective.eq_iff' (left (R.put (g y)))

/-- Change only the final body, carrying the upper chart and the old inclusion
together. All ambient height and lower chart data stay fixed. -/
def Realization.postcomp (R : Realization S D h L W Y)
    (hK : IsDiffeomorphism Y.smooth Y'.smooth K)
    (bd : ∀ y, K y ∈ boundary Y'.smooth ↔ y ∈ boundary Y.smooth) :
    Realization S D h L W Y' where
  ground := R.ground
  lower := R.lower
  upper := R.upper.postcomp hK
  lowerBoundary := R.lowerBoundary
  upperBoundary z hz := (bd _).trans (R.upperBoundary z hz)
  old := K ∘ R.old
  inj := (diffeo_bijective hK).1.comp R.inj
  same z hz := congrArg K (R.same z hz)
  meet z hz hm := by
    obtain ⟨w,e⟩ := hm
    exact R.meet z hz ⟨w,(diffeo_bijective hK).1 e⟩
  cover y := by
    obtain ⟨v,rfl⟩ := (diffeo_bijective hK).2 y
    rcases R.cover v with ⟨w,rfl⟩ | ⟨z,hz,rfl⟩
    · exact Or.inl ⟨w,rfl⟩
    · exact Or.inr ⟨z,hz,rfl⟩
  unchanged X f x hx := (R.unchanged X f x hx).trans (germ_postcomp hK X _ x)

end ChangeTarget

namespace Realization
variable (R : Realization S D h L W Y) (T : Tube S D h)

def lowerSide : Tube.Side T W where
  R := below D h
  sub := fun _ h => h.1
  chart := R.lower
  top := fun _ => 0
  bound := T.nonneg
  domain p hp t ht := by
    have low := T.low p hp t (T.inStrip hp ht).2
    exact ⟨fun h => low.mp h.2,fun h => ⟨T.inside hp ht,low.mpr h⟩⟩
  face p hp t ht := by
    have ht' : t ∈ Ioc (-T.width) (T.b p) := ⟨ht.1,ht.2.trans (T.nonneg p hp)⟩
    have hz := T.inStrip hp ht'
    have lo := (T.low p hp t hz.2).mpr ht.2
    rw [R.lowerBoundary _ ⟨T.inside hp ht',lo⟩]
    have sign : h (T.F.curve p t) < 0 ↔ t < 0 := (T.coord.2.2.2.2 _ hz).2.2.1
    exact ⟨fun e => ht.2.eq_or_lt.resolve_right (fun l => (sign.mpr l).ne e),
      fun e => by rw [e,T.zero]; exact hp.2⟩

def upperSide : Tube.Side T Y where
  R := D
  sub := Subset.rfl
  chart := R.upper
  top := T.b
  bound _ _ := le_rfl
  domain _ hp _ ht := iff_of_true (T.inside hp ht) ht.2
  face _ hp _ ht := (R.upperBoundary _ (T.inside hp ht)).trans
    (T.coord.2.2.2.2 _ (T.inStrip hp ht)).2.2.2.1

def inner : Patch (n := d+1) L W T.width (fun _ => 0) :=
  Tube.Side.patch R.ground (R.lowerSide T)

def full : Patch (n := d+1) L Y T.width (T.b ∘ R.ground.i) :=
  Tube.Side.patch R.ground (R.upperSide T)

lemma along (p : L.X) (t : ℝ) (ht : t ∈ Ioc (-T.width) 0) :
    R.old ((R.inner T).j p t) = (R.full T).j p t :=
  R.same _ ((R.lowerSide T).mem (R.ground.mem p) ht)

lemma follows : Continuous (follow T.F) :=
  T.joint.comp (continuous_snd.prodMk continuous_fst)

/-- Remove the closed half-strip. Compactness gives an open complement
on each body, independently of whether the exit time vanishes. -/
def coreOld := R.lower.put '' (follow T.F '' (base D h ×ˢ Icc (-T.width/2) 0))
def coreNew := R.upper.put '' (follow T.F '' strip (base D h) (T.width/2) T.b)

lemma half_lt : -T.width < -T.width/2 := by linarith [T.pos]

lemma oldClosed : IsClosed (R.coreOld T) := by
  have := W.smooth.topologicalManifold.hausdorff
  apply IsCompact.isClosed
  refine ((T.baseCompact.prod isCompact_Icc).image (follows T)).image_of_continuousOn
    (R.lower.cont.mono ?_)
  rintro _ ⟨⟨p,t⟩,⟨hp,ht⟩,rfl⟩
  exact (R.lowerSide T).mem hp ⟨(half_lt T).trans_le ht.1,ht.2⟩

lemma newClosed : IsClosed (R.coreNew T) := by
  have := Y.smooth.topologicalManifold.hausdorff
  apply IsCompact.isClosed
  refine ((T.compact _).image (follows T)).image_of_continuousOn (R.upper.cont.mono ?_)
  rintro _ ⟨⟨p,t⟩,⟨hp,ht⟩,rfl⟩
  exact T.inside hp ⟨(half_lt T).trans_le (by rw [neg_div]; exact ht.1),ht.2⟩

lemma addedCore : R.upper.put '' added D h ⊆ R.coreNew T := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨p,hp,e⟩ := T.coord.2.2.1 hz
  have lo : 0 ≤ p.2 := le_of_not_gt fun ht =>
    hz.2.not_gt (e ▸ (T.coord.2.2.2.2 p hp).2.2.1.mpr ht)
  exact ⟨z,⟨p,⟨hp.1,(neg_nonpos.mpr (half_pos T.pos).le).trans lo,hp.2.2⟩,e⟩,rfl⟩

lemma oldIff (x : W.X) : R.old x ∈ R.coreNew T ↔ x ∈ R.coreOld T := by
  constructor
  · rintro ⟨z,⟨⟨p,t⟩,⟨hp,ht⟩,rfl⟩,e⟩
    have lo : -T.width/2 ≤ t := by rw [neg_div]; exact ht.1
    have hs : t ∈ Ioc (-T.width) (T.b p) := ⟨(half_lt T).trans_le lo,ht.2⟩
    have hd := T.inside hp hs
    have hl := R.meet _ hd ⟨x,e.symm⟩
    have ht0 := (T.low p hp t (T.inStrip hp hs).2).mp hl
    exact ⟨_,⟨(p,t),⟨hp,lo,ht0⟩,rfl⟩,R.inj ((R.same _ ⟨hd,hl⟩).trans e)⟩
  · rintro ⟨z,⟨⟨p,t⟩,⟨hp,ht⟩,rfl⟩,rfl⟩
    have hs : t ∈ Ioc (-T.width) 0 := ⟨(half_lt T).trans_le ht.1,ht.2⟩
    exact ⟨_,⟨(p,t),⟨hp,by rw [← neg_div]; exact ht.1,ht.2.trans (T.nonneg p hp)⟩,rfl⟩,
      (R.same _ ((R.lowerSide T).mem hp hs)).symm⟩

lemma complement : R.old '' (R.coreOld T)ᶜ = (R.coreNew T)ᶜ := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact fun hy => hx ((R.oldIff T x).mp hy)
  · intro hy
    obtain ⟨x,rfl⟩ := (R.cover y).resolve_right fun h => hy (R.addedCore T h)
    exact ⟨x,fun hx => hy ((R.oldIff T x).mpr hx),rfl⟩

lemma oldCover {x : W.X} (hx : x ∈ R.coreOld T) :
    ∃ p t, t ∈ Icc (-T.width/2) 0 ∧ x = (R.inner T).j p t := by
  obtain ⟨_,⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩,rfl⟩ := hx
  obtain ⟨p,rfl⟩ := R.ground.image.symm.subset hz
  exact ⟨p,t,ht,rfl⟩

lemma newCover {y : Y.X} (hy : y ∈ R.coreNew T) :
    ∃ p t, t ∈ Icc (-T.width/2) (T.b (R.ground.i p)) ∧ y = (R.full T).j p t := by
  obtain ⟨_,⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩,rfl⟩ := hy
  obtain ⟨p,rfl⟩ := R.ground.image.symm.subset hz
  exact ⟨p,t,⟨by rw [neg_div]; exact ht.1,ht.2⟩,rfl⟩

lemma newDeep (p : L.X) (t : ℝ) (ht : t ∈ Ioc (-T.width) (T.b (R.ground.i p))) :
    (R.full T).j p t ∉ R.coreNew T ↔ t < -T.width/2 := by
  constructor
  · intro h
    by_contra! ge
    exact h ⟨_,⟨(R.ground.i p,t),⟨R.ground.mem p,by rw [← neg_div]; exact ge,ht.2⟩,rfl⟩,rfl⟩
  · intro lt hm
    obtain ⟨q,s,hs,e⟩ := R.newCover T hm
    have eq := ((R.full T).inj p t q s ht ⟨(half_lt T).trans_le hs.1,hs.2⟩ e).2
    exact lt.not_ge (eq.symm ▸ hs.1)

lemma groundCore : R.lower.put '' base D h ⊆ R.coreOld T := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,⟨(z,0),⟨hz,by linarith [T.pos],le_rfl⟩,T.zero z⟩,rfl⟩

def extension : Absorption.Extension (n := d+1) L W Y where
  d := T.width
  pos := T.pos
  len := T.b ∘ R.ground.i
  nonneg p := T.nonneg _ (R.ground.mem p)
  smooth X f x hg := pullScalar (R.ground.push X f x hg) (T.smooth _)
  inner := R.inner T
  full := R.full T
  old := R.old
  injective := R.inj
  glue := R.along T
  U := (R.coreOld T)ᶜ
  opened := (R.oldClosed T).isOpen_compl
  imageOpen := by rw [R.complement T]; exact (R.newClosed T).isOpen_compl
  unchanged X f x hx := R.unchanged X f x (fun h => hx (R.groundCore T h))
  deep p t ht := by
    have ht' : t ∈ Ioc (-T.width) (T.b (R.ground.i p)) :=
      ⟨ht.1,ht.2.trans (T.nonneg _ (R.ground.mem p))⟩
    rw [mem_compl_iff,← R.oldIff T,R.along T p t ht]
    exact R.newDeep T p t ht'
  overlap p t ht hm := by
    rw [R.complement T] at hm
    exact (R.newDeep T p t ht).mp hm
  cover x := by
    by_cases hx : x ∈ R.coreOld T
    · obtain ⟨p,t,ht,e⟩ := R.oldCover T hx
      exact .inr ⟨p,t,⟨(half_lt T).trans_le ht.1,ht.2⟩,e⟩
    exact .inl hx
  enlarged y := by
    rw [R.complement T]
    by_cases hy : y ∈ R.coreNew T
    · obtain ⟨p,t,ht,e⟩ := R.newCover T hy
      exact .inr ⟨p,t,⟨(half_lt T).trans_le ht.1,ht.2⟩,e⟩
    exact .inl hy

lemma base_eq (p : L.X) :
    (R.extension T).inner.j p 0 = R.lower.put (R.ground.i p) := congrArg _ (T.zero _)

lemma top_eq : range (fun p => (R.extension T).full.j p ((R.extension T).len p)) =
    R.upper.put '' (added D h ∩ frontier D) := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    have hp := R.ground.mem p
    have ht := T.inStrip hp (right_mem_Ioc.mpr ((neg_lt_zero.mpr T.pos).trans_le
      (T.nonneg _ hp)))
    have hs := T.coord.2.2.2.2 _ ht
    exact ⟨_,⟨⟨T.coord.2.1 ⟨_,ht,rfl⟩,le_of_not_gt (fun hl =>
      (T.nonneg _ hp).not_gt (hs.2.2.1.mp hl))⟩,hs.2.2.2.1.mpr rfl⟩,rfl⟩
  · rintro ⟨z,⟨hz,hf⟩,rfl⟩
    obtain ⟨⟨p,t⟩,hp,rfl⟩ := T.coord.2.2.1 hz
    have he : t = T.b p := (T.coord.2.2.2.2 _ hp).2.2.2.1.mp hf
    obtain ⟨a,rfl⟩ := R.ground.image.symm.subset hp.1
    subst t
    exact ⟨a,rfl⟩

end Realization
end JointTopology.Cancellation.FlowCollar

namespace JointTopology.Cancellation.FlowCollar
open HandleData Absorption CollarExit SmoothManifolds TangentBundleData VectorFieldData
  Set Filter Topology
universe u
variable {d : ℕ} {A L P : Closed.{u} d} {C : Cobordism A L} {E : Cobordism A P}

/-- The geometric data sought in the rounded model. There are no time
coordinates in these hypotheses. The old inclusion may be reparametrized
at both seams but must retain the given marking near the incoming end. -/
def Realized (C : Cobordism A L) (E : Cobordism A P) (i : C.W.X → E.W.X) : Prop :=
  ∃ (Z : Type u) (_ : TopologicalSpace Z) (S : Manifold (d+1) .euclidean Z)
    (D : Set Z) (h : Z → ℝ) (R : Realization S D h L C.W E.W)
    (B : TangentBundleStructure S) (V : Section S),
    Enlargement B D h V ∧
    (∀ p, R.lower.put (R.ground.i p) = C.outgoing.map p) ∧
    R.upper.put '' (added D h ∩ frontier D) = range E.outgoing.map ∧
    ∀ x, R.old =ᶠ[𝓝 (C.incoming.map x)] i

theorem marked (c : Collared C) (i : C.W.X → E.W.X) (m : Realized C E i) :
    ∃ B : Absorption.Extension (n := d+1) L C.W E.W,
      (∀ p, B.inner.j p 0 = C.outgoing.map p) ∧
      range (fun p => B.full.j p (B.len p)) = range E.outgoing.map ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
        c.left.j (x,s) ∈ B.U ∧ B.old (c.left.j (x,s)) = i (c.left.j (x,s)) := by
  obtain ⟨Z,top,S,D,h,R,B,V,en,bot,out,fix⟩ := m
  obtain ⟨T⟩ := tubeExists en
  let J := R.extension T
  have j0 (p) : J.inner.j p 0 = C.outgoing.map p := (R.base_eq T p).trans (bot p)
  refine ⟨J,j0,(R.top_eq T).trans out,?_⟩
  let O := J.U ∩ interior {y | R.old y = i y}
  have sub : range C.incoming.map ⊆ O := by
    rintro _ ⟨x,rfl⟩
    refine ⟨?_,mem_interior_iff_mem_nhds.mpr (fix x)⟩
    change C.incoming.map x ∉ R.coreOld T
    intro hm
    obtain ⟨p,t,ht,eq⟩ := R.oldCover T hm
    have hb : (R.inner T).j p t ∈ boundary C.W.smooth := eq ▸ (C.incoming.incl x).property
    have et := ((R.inner T).face p t ⟨(Realization.half_lt T).trans_le ht.1,ht.2⟩).mp hb
    change t = 0 at et
    subst t
    exact disjoint_left.mp C.separate (mem_range_self x)
      ⟨p,Subtype.ext ((j0 p).symm.trans eq.symm)⟩
  have := A.closed.1
  obtain ⟨ε,hε,hk⟩ := DCollar.shorten (X := A.toBody) c.left
    (J.opened.inter isOpen_interior) sub
  obtain ⟨K,hK,hs,hj⟩ := hk ε hε le_rfl
  refine ⟨ε,hε,?_⟩
  intro x s ht
  let p : A.X × Ico (0:ℝ) K.width := (x,⟨s.val,s.property.1,ht.trans_eq hK.symm⟩)
  obtain ⟨v,ev,eq⟩ := hj p
  have hh : K.j p = c.left.j (x,s) := by rw [eq,show v = s from Subtype.ext ev]
  have hm : c.left.j (x,s) ∈ O := hh ▸ hs (mem_range_self p)
  have hh' : c.left.j (x,s) ∈ {y | R.old y = i y} := interior_subset hm.2
  exact ⟨hm.1,hh'⟩
end JointTopology.Cancellation.FlowCollar

namespace JointTopology.Cancellation
open HandleData SurgeryData Crossing FramedFilling FramedPolar Set Topology
open CancelData (Width Radius)
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {F : Framing M (k+1) q}

/-- Normalize the crossing, extend the first chart and restrict the expanded
framing to a disk with room for the second rounding. -/
theorem prepare (J : Replacement a M) (cross : SingleCrossing J F) :
    ∃ U : Framing M (k+1) q, Transport F U ∧ Nonempty (Prepared J U) := by
  obtain ⟨G,e,C,ρ,h,tr,ce,hρ,hu,hh,h2,inside,cen⟩ := normalizeCentral J cross
  obtain ⟨R,hR,foot,hf,hfe,_⟩ := FirstChart.collarChart a C
  obtain ⟨b,hb,j,c,hj,hje,hc,choose⟩ := filling J G e C ρ h ce hρ hu hh h2 cen
  have hbound : (0:ℝ) < min (1/4) (min c (min (R^2 - 1) (b^2 - 1))) :=
    lt_min (by norm_num) (lt_min hc (lt_min (by nlinarith) (by nlinarith)))
  obtain ⟨σ,hσ,hlim⟩ := exists_between hbound
  simp only [lt_min_iff] at hlim
  let w : Width := ⟨σ/16,by positivity⟩
  have hw : 8*w.val < σ := by change 8*(σ/16) < σ; linarith
  obtain ⟨T,N,D,l,m,move,old,sm,large,hl,gap,hm,mid,out,shrink⟩ :=
    choose SCancelModel.rounding w σ (by linarith [w.property]) hlim.1 hlim.2.1
  let δ : Radius := ⟨ρ/2,by constructor <;> linarith⟩
  have hd : δ.val < ρ := half_lt_self hρ
  obtain ⟨U,_,eq⟩ := shrink δ hd
  let w' : Width := ⟨δ.val^2 / 8,by have := δ.property.1; positivity⟩
  have thin : w'.val < δ.val^2/4 := by
    change δ.val^2/8 < δ.val^2/4
    nlinarith [δ.property.1]
  have room : δ.val^2 + 2*w'.val < ρ^2 := by
    change (ρ/2)^2 + 2*((ρ/2)^2/8) < ρ^2
    nlinarith
  refine ⟨U,tr.trans (Transport.trans (ofRelative move) (restrictMargin hd eq)),?_⟩
  exact ⟨⟨C,e,ce,R,hR,foot,hf,hfe,b,hb,j,hj,hje,SCancelModel.rounding,σ,w,hw,hlim.1,
    hlim.2.2.1,hlim.2.2.2,ρ,hu,δ,hd,w',thin,room,T,N,old,eq,D,sm,large,l,m,hl,gap,
    hm.trans h2,(fun x hx => inside x (hx.trans hm.le)),mid,out⟩⟩

/-- The marked realization needed before choosing flow time. -/
def RoundedRealization : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A L M P : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {E : Cobordism A P},
    Collared C → ∀ {a : Framing L k (q+1)} {N : Framing M (k+1) q}
    (S : Step C.outgoing D.outgoing a) (T : Step D.outgoing E.outgoing N),
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    T.glue.old ∘ D.incoming.map = E.incoming.map →
    Prepared S.endMap N → FlowCollar.Realized C E (T.glue.old ∘ S.glue.old)

/-- Transport the prepared comparison back to the original attachments.
Pulling back the intermediate strip gives a common width on the given collar. -/
theorem reduceToRounded (model : RoundedRealization.{u}) : cancellationType.{u} := by
  intro d k q _ _ A L M P C D E c a F S T hS hT cross
  obtain ⟨N,tr,⟨data⟩⟩ := prepare S.endMap cross
  obtain ⟨l,w,_⟩ := DCollar.disjoint D.incoming D.outgoing D.separate
  obtain ⟨Q,Y,U,H,h,hU,hH,hh,hout,δ,hδ,hfix⟩ := tr ⟨l,w⟩ T hT
  obtain ⟨B,base,top,hB⟩ := FlowCollar.marked c _ (model c S U hS hU data)
  obtain ⟨G,g,hG,hg,ho,ε,hε,he⟩ := finish (E := Y) c (U.glue.old ∘ S.glue.old) B base top hB
  refine ⟨G ∘ H,g ∘ h,chain hH hG,chain hh hg,?_,?_⟩
  · rw [Function.comp_assoc,hout,← Function.comp_assoc,ho,Function.comp_assoc]
  have := A.closed.1
  let V := S.glue.old ⁻¹' (l.j '' {p | p.2.val < δ})
  have op : IsOpen V := (l.product.1.isOpenMap _ (isOpen_lt
    (continuous_subtype_val.comp continuous_snd) continuous_const)).preimage
      S.glue.oldEmb.continuous
  have sub : range C.incoming.map ⊆ V := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,⟨0,le_rfl,l.pos⟩),hδ,(l.base x).trans (congrFun hS x).symm⟩
  obtain ⟨t,ht,hs⟩ := DCollar.shorten (X := A.toBody) c.left op sub
  obtain ⟨K,hK,hv,hk⟩ := hs t ht le_rfl
  refine ⟨min t ε,lt_min ht hε,?_⟩
  intro x s sm
  obtain ⟨st,se⟩ := lt_min_iff.mp sm
  let p : A.X × Ico (0:ℝ) K.width := (x,⟨s.val,s.property.1,st.trans_eq hK.symm⟩)
  obtain ⟨v,ev,eq⟩ := hk p
  have ex : K.j p = c.left.j (x,s) := by rw [eq,show v = s from Subtype.ext ev]
  have hm := hv (mem_range_self (f := K.j) p)
  rw [ex] at hm
  obtain ⟨⟨y,u⟩,hu,eu⟩ := hm
  change l.j (y,u) = S.glue.old (c.left.j (x,s)) at eu
  rw [Function.comp_apply,← eu,hfix y u hu,eu]
  exact he x s se

end JointTopology.Cancellation

namespace JointTopology.Cancellation.FlowCollar
open HandleData CollarExit SmoothManifolds ModelData TangentBundleData VectorFieldData
  Set Filter Topology
open CancelData (Point Width Radius)
open scoped ContDiff
universe u
variable {d k q : ℕ} {Z : Type u} [TopologicalSpace Z]
  {S : Manifold (d+1) .euclidean Z} {D : Set Z} {h : Z → ℝ}
local notation "ℰ" => ModelData.Euclidean (d+1)

lemma chartScalar {e : ModelData.ModelChart (d+1) .euclidean Z} (he : e ∈ S.smoothStructure.val)
    {p : Z} (hp : p ∈ e.source) {f : ℰ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a : Z → ℝ} (eq : (fun y => f (e y).val) =ᶠ[𝓝 p] a) : ScalarAt S a p := by
  intro c hc hx
  obtain ⟨U,o,m,G,s,r⟩ := chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 c hc e he) hx hp
  exact ⟨U,o,m,f ∘ G,hf.comp_contDiffOn s,
    EventuallyEq.trans (r.mono fun y hy => congrArg f hy) eq⟩

lemma commonVelocity (B : TangentBundleStructure S)
    {e c : ModelData.ModelChart (d+1) .euclidean Z} (he : e ∈ S.smoothStructure.val)
    (hc : c ∈ S.smoothStructure.val) {p : Z} (hp : p ∈ e.source) (hq : p ∈ c.source)
    {v w : ℰ} {γ : ℝ → Z} (hγ : ContinuousAt γ 0) (hz : γ 0 = p)
    (a : HasDerivAt (fun t => (e (γ t)).val) v 0)
    (b : HasDerivAt (fun t => (c (γ t)).val) w 0) :
    B.fiberCoordinates.equiv c hc p hq ((B.fiberCoordinates.equiv e he p hp).symm v) = w := by
  obtain ⟨U,o,m,G,s,r⟩ := chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 e he c hc) hp hq
  rw [TangentBundle.transition_jacobian S B.fiberCoordinates e c he hc
    p hp hq U G o m s r _, LinearEquiv.apply_symm_apply]
  have hg := ((s.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt
  rw [← hz] at hg r ⊢
  exact ((hg.comp_hasDerivAt 0 a).congr_of_eventuallyEq
    (r.comp_tendsto hγ).symm).unique b

namespace HeightAtlas
variable [NeZero k] [NeZero q] {r : DRound.Rounding} {w w' : Width} {δ : Radius}
  (A : HeightAtlas (k := k) (q := q) S D h r w w' δ)

def coord (i x : Z) := A.decode (A.e i x).val
def velocity (W : Point k q → Point k q) (i : Z) (p : Point k q) :=
  if A.main i then W p else (0,1,0)
def coeff (W : Point k q → Point k q) (i : Z) (p : ℰ) :=
  A.decode.symm (A.velocity W i (A.decode p))

def field (B : TangentBundleStructure S) (W : Point k q → Point k q) : Section S :=
  fun x => (B.fiberCoordinates.equiv (A.e x) (A.valid x) x (A.covers x)).symm
    (A.coeff W x (A.e x x).val)

variable (B : TangentBundleStructure S) {W : Point k q → Point k q}
  (off : ∀ p ∉ A.U, W p = (0,1,0))

include off in
lemma overlap (i j x : Z) (hi : x ∈ (A.e i).source) (hj : x ∈ (A.e j).source)
    (hm : A.main i = false ∨ A.main j = false) :
    A.coeff W i (A.e i x).val = A.decode.symm (0,1,0) := by
  unfold coeff velocity
  split
  · rename_i hmi
    rw [off _ (A.apart i j x hi hj hmi (hm.resolve_left (by simp [hmi])))]
  · rfl

include off in
lemma reads (i x : Z) (hi : x ∈ (A.e i).source) :
    B.fiberCoordinates.equiv (A.e i) (A.valid i) x hi (A.field B W x) =
      A.coeff W i (A.e i x).val := by
  unfold field
  by_cases hm : A.main x = false ∨ A.main i = false
  · obtain ⟨γ,c,z,v,u⟩ := A.vertical x i x (A.covers x) hi hm
    rw [A.overlap off x i x (A.covers x) hi hm,A.overlap off i x x hi (A.covers x) hm.symm]
    exact commonVelocity B (A.valid x) (A.valid i) (A.covers x) hi c z v u
  push Not at hm
  have hx := Bool.eq_true_of_not_eq_false hm.1
  have hi' := Bool.eq_true_of_not_eq_false hm.2
  have eq : A.coeff W x = A.coeff W i := by
    funext p
    simp [coeff,velocity,hx,hi']
  rw [eq]
  have sameChart (e c : ModelData.ModelChart (d+1) .euclidean Z)
      (he : e ∈ S.smoothStructure.val) (hc : c ∈ S.smoothStructure.val)
      (hp : x ∈ e.source) (hq : x ∈ c.source) (h : e = c) :
      B.fiberCoordinates.equiv c hc x hq ((B.fiberCoordinates.equiv e he x hp).symm
        (A.coeff W i (e x).val)) = A.coeff W i (c x).val := by
    subst c
    exact LinearEquiv.apply_symm_apply _ _
  exact sameChart _ _ _ _ _ _ (A.same x i hx hi')

include off in
lemma smoothField (hs : ContDiff ℝ ∞ W) :
    ∃ X : SmoothField B, X.val = A.field B W := by
  refine ⟨⟨A.field B W,?_⟩,rfl⟩
  let := B.topology
  intro p
  have cp : ContDiff ℝ ∞ (A.coeff W p) := by
    have hv : ContDiff ℝ ∞ (A.velocity W p) := by
      unfold velocity
      cases h : A.main p <;> simp [hs,contDiff_const]
    exact A.decode.symm.contDiff.comp (hv.comp A.decode.contDiff)
  apply VectorFields.section_smoothAt_of_coordinates S B (A.field B W) p (A.e p) (A.valid p)
    (A.covers p) (A.e p).source (A.e p).open_source (A.covers p) (Subset.refl _)
    (fun y => A.coeff W p (A.e p y).val)
  · apply TangentBundle.euclidean_smoothAt_of_chart S _ p (A.e p) (A.valid p) (A.covers p)
    exact ⟨univ,isOpen_univ,mem_univ _,_,cp.contDiffOn,EventuallyEq.rfl⟩
  · exact fun y hy => (A.reads B off p y hy).symm

def defining (i : Z) (p : Point k q) : ℝ :=
  if A.main i then CancelData.level r w w' δ p else -p.2.1

lemma smoothDef (hw : w'.val < δ.val^2) (i : Z) : ContDiff ℝ ∞ (A.defining i) := by
  unfold defining
  cases h : A.main i
  · exact contDiff_snd.fst.neg
  exact (SCancelField.outward (k := k) (q := q) r w w' δ hw _ le_rfl).2.1

lemma side (hw : w'.val < δ.val^2) {i x : Z} (hx : x ∈ (A.e i).source) :
    x ∈ D ↔ 0 ≤ A.defining i (A.coord i x) := by
  unfold defining
  split
  · rename_i hi
    exact (A.model i x hx hi).trans
      ((SCancelField.outward r w w' δ hw _ le_rfl).2.2 (A.coord i x)).1
  · rename_i hi
    rw [A.flat i x hx (by simpa using hi),A.height i x hx,neg_nonneg]
    rfl

lemma scalar (i : Z) (f : Point k q → ℝ) (hf : ContDiff ℝ ∞ f) {x : Z}
    (hx : x ∈ (A.e i).source) :
    ScalarAt S (f ∘ A.coord i) x :=
  chartScalar (A.valid i) hx (hf.comp A.decode.contDiff) EventuallyEq.rfl

lemma lower (i : Z) (p : Point k q) : -p.2.1 ≤ A.defining i p := by
  have lo : -p.2.1 ≤ CancelData.H r w p :=
    (le_max_left _ _).trans ((r w.val w.property).choose_spec.2.2.2.2 _ _).1
  unfold defining
  split
  · unfold CancelData.level
    split
    · exact lo.trans ((le_max_left _ _).trans
        ((r w'.val w'.property).choose_spec.2.2.2.2 _ _).1)
    exact lo
  exact le_rfl

include A in
lemma closed (hw : w'.val < δ.val^2) : IsClosed D := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have g := (A.scalar x _ (A.smoothDef hw x) (A.covers x)).cont
  have neg : (A.defining x ∘ A.coord x) x < 0 :=
    lt_of_not_ge fun h => hx ((A.side hw (A.covers x)).mpr h)
  filter_upwards [(A.e x).open_source.eventually_mem (A.covers x),
    g.eventually (gt_mem_nhds neg)] with y hy hn
  exact fun hm => not_lt.mpr ((A.side hw hy).mp hm) hn

include off in
lemma inCoordinates (i : Z) {x : Z} (hx : x ∈ (A.e i).source)
    {γ : ℝ → Z} {t : ℝ} (eq : γ t = x)
    (hd : ∀ e, ∀ he : e ∈ S.smoothStructure.val, ∀ hy : γ t ∈ e.source,
      HasDerivAt (fun s => (e (γ s)).val)
        (B.fiberCoordinates.equiv e he (γ t) hy (A.field B W (γ t))) t) :
    HasDerivAt (A.coord i ∘ γ) (A.velocity W i (A.coord i x)) t := by
  subst x
  have h := hd _ (A.valid i) hx
  rw [A.reads B off i _ hx] at h
  have der := A.decode.hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (A.coord i ∘ γ) (A.decode (A.coeff W i (A.e i (γ t)).val)) t at der
  simpa only [coord,coeff,ContinuousLinearEquiv.apply_symm_apply] using! der

omit [NeZero k] [NeZero q] in
lemma projectHeight {a : ℝ → Point k q} {p : Point k q} {t : ℝ}
    (hd : HasDerivAt a p t) : HasDerivAt (fun s => (a s).2.1) p.2.1 t := by
  let l := (ContinuousLinearMap.fst ℝ ℝ (V q)).comp
    (ContinuousLinearMap.snd ℝ (V k) (ℝ × V q))
  exact l.hasFDerivAt.comp_hasDerivAt t hd

include off in
lemma rise (up : ∀ p, 0 ≤ p.2.1 → 1 ≤ (W p).2.1) (x : Z) (hx : x ∈ added D h) :
    ∃ a, 1 ≤ a ∧ Rate B (A.field B W) h x a := by
  refine ⟨(A.velocity W x (A.coord x x)).2.1,?_,?_⟩
  · unfold velocity
    split
    · exact up _ ((A.height x x (A.covers x)) ▸ hx.2)
    exact le_rfl
  intro γ t eq ct hd
  have der := projectHeight (A.inCoordinates B off x (A.covers x) eq hd)
  apply der.congr_of_eventuallyEq
  filter_upwards [ct.eventually ((A.e x).open_source.eventually_mem
    (show γ t ∈ (A.e x).source by rw [eq]; exact A.covers x))] with s hs
  exact A.height x _ hs

include off in
lemma out (hw : w'.val < δ.val^2)
    (neg : ∀ p, 0 ≤ p.2.1 → CancelData.level r w w' δ p = 0 →
      fderiv ℝ (CancelData.level r w w' δ) p (W p) < 0)
    (x : Z) (hx : x ∈ added D h) (bd : x ∈ frontier D) :
    ∃ f : Z → ℝ, ScalarAt S f x ∧ f x = 0 ∧ (∀ᶠ y in 𝓝 x, y ∈ D ↔ f y ≤ 0) ∧
      ∃ a, 0 < a ∧ Rate B (A.field B W) f x a := by
  let p := A.coord x x
  have sm := A.smoothDef hw x
  have op := (A.e x).open_source.eventually_mem (A.covers x)
  have hz : A.defining x p = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => bd.2 (mem_interior_iff_mem_nhds.mpr ?_))
      ((A.side hw (A.covers x)).mp hx.1)
    have cont := (A.scalar x _ sm (A.covers x)).cont
    filter_upwards [op,cont.eventually (lt_mem_nhds hpos)] with y hy h
    exact (A.side hw hy).mpr (le_of_lt h)
  refine ⟨(fun z => -A.defining x z) ∘ A.coord x,A.scalar _ _ sm.neg (A.covers x),
    neg_eq_zero.mpr hz,?_,?_⟩
  · filter_upwards [op] with y hy
    simp only [Function.comp_apply,neg_nonpos,A.side hw hy]
  by_cases main : A.main x = true
  · have hl : CancelData.level r w w' δ p = 0 := by simpa [defining,main] using hz
    have hh : 0 ≤ p.2.1 := (A.height x x (A.covers x)) ▸ hx.2
    refine ⟨_,neg_pos.mpr (neg p hh hl),?_⟩
    intro γ t eq _ hd
    have der := A.inCoordinates B off x (A.covers x) eq hd
    simp only [velocity,main,ite_true] at der
    have sl := (SCancelField.outward (k := k) (q := q) r w w' δ hw _ le_rfl).2.1
    have dh := (sl.differentiable (by simp) p).hasFDerivAt
    have ep : p = (A.coord x ∘ γ) t := by rw [Function.comp_apply,eq]
    rw [ep] at dh
    have a := (dh.comp_hasDerivAt t der).neg
    rw [← ep] at a
    simpa only [Function.comp_def,defining,main,ite_true,Pi.neg_apply,p] using! a
  · refine ⟨1,one_pos,?_⟩
    intro γ t eq _ hd
    have der := projectHeight (A.inCoordinates B off x (A.covers x) eq hd)
    simpa [Function.comp_def,defining,velocity,main] using! der

include A in
/-- Assemble the marked model's outward field in the ambient tangent bundle. -/
theorem enlargement (he : w.val < 1) (hw : w'.val < δ.val^2)
    (hc : IsCompact (added D h)) :
    ∃ (B : TangentBundleStructure S) (V : Section S), Enlargement B D h V := by
  obtain ⟨B⟩ := TangentBundle.exists_bundle S
  obtain ⟨W,hs,_,hout,rise,neg⟩ :=
    LocalField.cutoff r w w' δ he hw A.U A.opened A.contains _ le_rfl
  have away : ∀ p ∉ A.U, W p = (0,1,0) := fun p hp => (hout p hp).eq_of_nhds
  obtain ⟨X,hX⟩ := A.smoothField B away hs
  refine ⟨B,A.field B W,A.closed hw,hc,?_,?_,?_,A.rise B away rise,A.out B away hw neg⟩
  · intro p _
    apply chartScalar (A.valid p) (A.covers p) A.decode.contDiff.snd.fst
    exact ((A.e p).open_source.eventually_mem (A.covers p)).mono fun y hy => (A.height p y hy).symm
  · intro p _
    filter_upwards [(A.e p).open_source.eventually_mem (A.covers p)] with y hy h
    apply (A.side hw hy).mpr
    apply le_trans _ (A.lower p _)
    rw [neg_nonneg]
    exact (A.height p y hy) ▸ h
  intro p _ e hv hp
  obtain ⟨U,o,m,G,s,g⟩ := VectorFields.field_local_coordinates S B X p e hv hp
  refine ⟨U,o,m,G,s,?_⟩
  rw [← hX]
  filter_upwards [g.filter_mono nhdsWithin_le_nhds] with y hy _
  exact hy.choose_spec

end HeightAtlas
end JointTopology.Cancellation.FlowCollar

namespace JointTopology.Cancellation
open HandleData SurgeryData Filter Topology Set
universe u

/-- The installation already supplies the signed model. Compare its second
step with the prescribed step over the same full framed wall, then absorb
the enlargement relative to the original incoming collar. -/
theorem cancel_conditional (hInstall : installType.{u}) : cancellationType.{u} := by
  apply reduceToRounded
  intro d k q _ _ A L M P C D E c a N S T hS hT p
  obtain ⟨m,Q,E₀,T₀,hT₀,R,ground,outgoing,incoming⟩ := hInstall c S hS p
  obtain ⟨l,r,_⟩ := DCollar.disjoint D.incoming D.outgoing D.separate
  obtain ⟨K,hK,hout,hbd,hfix⟩ := StepCompare.compare (D := D) (E₁ := E₀) (E₂ := E)
    ⟨l,r⟩ N T₀ T hT₀ hT
  have hw : p.w.val < 1 := by linarith only [p.cut,p.small]
  have hw' : p.w'.val < p.δ.val^2 := by linarith only [p.thin,p.w'.property]
  obtain ⟨B,V,en⟩ := m.atlas.enlargement hw hw' m.compact
  refine ⟨m.Z,m.top,m.S₀,m.D₂,m.h,R.postcomp hK hbd,B,V,en,ground,?_,?_⟩
  · change (K ∘ R.upper.put) '' (CollarExit.added m.D₂ m.h ∩ frontier m.D₂) = _
    rw [image_comp,outgoing,hout]
  · intro x
    have hs : Tendsto S.glue.old (𝓝 (C.incoming.map x)) (𝓝 (D.incoming.map x)) := by
      rw [← congrFun hS x]
      exact S.glue.oldEmb.continuous.continuousAt
    exact ((incoming x).fun_comp K).trans ((hfix x).comp_tendsto hs)

end JointTopology.Cancellation

section
universe manual_level0
theorem _root_.«JointTopology».«Cancellation».«cancel» : _root_.«JointTopology».«Cancellation».«cancellationType».{manual_level0} :=
  @_root_.«JointTopology».«Cancellation».«cancel_conditional».{manual_level0} (@_root_.«JointTopology».«Cancellation».«install».{manual_level0})
end
