import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PairedUpperGlue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairedLowerLinks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairedRelativePeel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairedStripInterchange

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace IndexGeometry.TOP08.PairedUpperGlue
open Geometry JointTopology Set PairedLowerSpec PairedUpperSpec
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.SpheresDisks JointTopology.ReorderData.Lower
open Handles.Position Filter MeasureTheory Topology

variable {d k q l n : ℕ} {L N : HandleData.Closed.{0} d}
  {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y N}
open scoped ContDiff Manifold Topology
def regularAt (x : Surface k) (f : Surface k → V k) : Prop :=
  ∃ (g : V k → Surface k) (y : V k), g y = x ∧
    ContMDiff 𝓘(ℝ,V k) 𝓘(ℝ,V k) ∞ (PairedSignSpec.round k ∘ g) ∧
    Function.Surjective (fderiv ℝ (f ∘ g) y)

/-- Before attaching, move all upper feet by a single smooth level isotopy.
The readouts are specified even far from the zero section. -/
theorem position (P : HandleLayer F G k q) (lo : Fin n ≃ {m // m ∈ P.marks})
    (a : Fin n → Framing N (k+1) l) :
    ∃ (φ : LevelPath N) (R : Fin n → N.X → V k),
      (∀ j y w, P.outgoing.map y = (lo j).val.2 w → R j y = w.1.val) ∧
      ∀ i j x, P.outgoing.map (φ.act 1 (att (a i) x)) ∈ (lo j).val.2 '' belt k q →
        regularAt x (R j ∘ φ.act 1 ∘ att (a i)) := by
  classical
  have mark := (LayerRetract.batchMotion P.handles).1
  choose T eq using fun i => tubeExists P.handles (lo i)
  have dis : Pairwise fun i j => Disjoint (T i).region (T j).region := by
    intro i j ne
    let : Std.Symm (fun u v : Mark L P.cut k q =>
        Disjoint (range u.2) (range v.2)) := ⟨fun _ _ h => h.symm⟩
    have h := mark.2.2.forall (lo i).property (lo j).property
      (fun e => ne (lo.injective (Subtype.ext e)))
    apply Set.disjoint_left.mpr
    rintro y ⟨w,_,rfl⟩ ⟨z,_,hz⟩
    exact Set.disjoint_left.mp h ⟨_,(eq i w).symm⟩
      ⟨_,(eq j z).symm.trans (congrArg P.outgoing.map hz)⟩
  obtain ⟨C,good,cover⟩ := chartsExist k
  let f := fun p : Fin n × Fin n × Bool => (T p.1).proj ∘ att (a p.2.1) ∘ (C p.2.2).symm
  have ev := (simultaneous T dis univ isOpen_univ (fun _ => mem_univ _)).and
    (isOpen_lt (continuous_norm (E := V k)) (continuous_const (y := (1/4:ℝ))) |>.mem_nhds
      (show ‖(0:V k)‖ < 1/4 by norm_num))
  obtain ⟨v,⟨⟨e,h,φ,_,act⟩,hv⟩,reg⟩ :=
    (frequently_ae_mem_iff.mpr
      (Measure.measure_pos_of_mem_nhds (Measure.addHaar : Measure (V k)) ev).ne').and_eventually
        (Handles.Position.regular f) |>.exists
  let : Nonempty (Handle k q) := ⟨(⟨0,by simp⟩,⟨0,by simp⟩)⟩
  let R := fun j y => (Function.invFun (lo j).val.2 (P.outgoing.map y)).1.val
  have read (j y w) (hw : P.outgoing.map y = (lo j).val.2 w) : R j y = w.1.val := by
    unfold R
    rw [hw,Function.leftInverse_invFun (mark.2.1 _ (lo j).property).1.injective w]
  refine ⟨φ,R,read,?_⟩
  rintro i j x ⟨w,hw,he⟩
  let z : Wall q k := (⟨w.2.val,hw.2⟩,w.1)
  have hit : φ.act 1 (att (a i) x) = (T j).i z := by
    apply Subtype.val_injective.comp P.outgoing.embedding.2.1
    exact he.symm.trans (eq j z).symm
  obtain ⟨b,xb⟩ := cover x
  have pr (w) := read j _ _ (eq j w)
  obtain ⟨mem,pv,_⟩ := (T j).preimage h φ (act j) hv _ z hw.1 hit
  let y := C b x
  have ex : (C b).symm y = x := (C b).left_inv xb
  refine ⟨(C b).symm,y,ex,?_,?_⟩
  · let : Fact (Module.finrank ℝ (V (k+1)) = k + 1) := ⟨by simp [V]⟩
    exact (good b).2.contMDiff.codRestrict_sphere
      (fun w => (PairedSignSpec.round k ((C b).symm w)).property)
  let g := f (j,i,b)
  have df : ContDiffAt ℝ 1 g y := (T j).diff (a i) (C b) (good b) y (ex.symm ▸ mem)
  have gv : g y = v := by
    change (T j).proj (att (a i) ((C b).symm y)) = v
    rw [ex,pv]
  have ca : ContinuousAt (att (a i) ∘ (C b).symm) y :=
    (attachCont (a i)).continuousAt.comp ((C b).continuousAt_symm ((C b).map_source xb))
  have eg : (R j ∘ φ.act 1 ∘ att (a i)) ∘ (C b).symm =ᶠ[𝓝 y] fun w => g w - v := by
    have cm : (att (a i) ∘ (C b).symm) y ∈ (T j).region := by
      rw [Function.comp_apply,ex]
      exact mem
    filter_upwards [ca.preimage_mem_nhds ((T j).op.mem_nhds cm),
      df.continuousAt.norm.eventually (gt_mem_nhds (show ‖g y‖ < 1/4 by rwa [gv]))] with w h₁ h₂
    exact (T j).translation h φ (act j) (R j) pr _ h₁ h₂
  rw [(((df.differentiableAt one_ne_zero).hasFDerivAt.sub_const v).congr_of_eventuallyEq eg).fderiv]
  exact reg (j,i,b) y df gv


theorem pathContinuous (φ : LevelPath N) :
    Continuous (fun z : ℝ × N.X => φ.act z.1 z.2) := by
  simpa only [Function.comp_def,φ.eval] using continuous_snd.comp φ.track.continuous

def moved (φ : LevelPath N) (a : Framing N k q) : Framing N k q where
  dim := a.dim
  a := φ.act 1 ∘ a.a
  emb := by
    have h : IsEmbedding (fun x : N.X => ((1:ℝ),x)) :=
      isEmbedding_prodMkRight 1
    have he := φ.track.isEmbedding.comp h
    rw [show φ.track ∘ (fun x : N.X => ((1:ℝ),x)) =
      (fun x : N.X => ((1:ℝ),x)) ∘ φ.act 1 from funext fun x => φ.eval (1,x)] at he
    exact (h.of_comp_iff.mp he).comp a.emb
  smooth := by
    intro z m s f x hx
    let g := fun y => ((1:ℝ),a.a (f y))
    have c : ambient (id : ℝ → ℝ) s (fun _ => 1) x :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => 1,contDiffOn_const,EventuallyEq.rfl⟩
    have h := φ.product.2 (g x) m s g x rfl
    rw [show φ.track ∘ g = fun y => ((1:ℝ),φ.act 1 (a.a (f y))) from
      funext fun y => φ.eval (g y)] at h
    exact (a.smooth z m s f x hx).trans
      ⟨fun e => (h.mp ⟨c,e⟩).2,fun e => (h.mpr ⟨c,e⟩).2⟩

theorem movedApart (φ : LevelPath N) (a : Fin n → Framing N k q)
    (h : Pairwise fun i j => Disjoint (range (a i).a) (range (a j).a)) :
    Pairwise fun i j => Disjoint (range (moved φ (a i)).a) (range (moved φ (a j)).a) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  exact Set.disjoint_left.mp (h ne) (mem_range_self x) ⟨y,actInjective φ 1 hy⟩

theorem motion {B : IncomingManifold} (P : LowerData B n) (φ : LevelPath P.N)
    (b : Surgery.Datum P.M 2 (B.M.dim-3)) (a : Framing P.N 3 q)
    (eq : ∀ x, P.level (Surgery.core b (P202.SpheresDisks.diskBoundaryHomeomorph 3 x)) = att a x) :
    ∃ H : C(unitInterval × Surgery.S 2,P.M),
      (∀ u, H (0,u) = Surgery.core b u) ∧
      ∀ x, H (1,P202.SpheresDisks.diskBoundaryHomeomorph 3 x) =
        P.level.symm (att (moved φ a) x) := by
  have hc : Continuous (Surgery.core b) :=
    b.embedding.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨⟨fun z => P.level.symm (φ.act z.1.val (P.level (Surgery.core b z.2))),
    P.level.symm.continuous.comp ((pathContinuous φ).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (P.level.continuous.comp (hc.comp continuous_snd))))⟩,?_,?_⟩
  · intro u
    change P.level.symm (φ.act 0 _) = _
    rw [φ.zero,id_eq,P.level.symm_apply_apply]
  · intro x
    change P.level.symm (φ.act 1 (P.level _)) = _
    rw [eq]
    rfl

theorem stripEnds {H : Face W L} {K : Face Y L} {j}
    (ext : Extension H K j) (x : L.X) :
    Cocore.level ext x 0 = j (H.map x) ∧ Cocore.level ext x 1 = K.map x := by
  cases ext with
  | skip => exact ⟨rfl,rfl⟩
  | strip _ s bot top =>
    exact ⟨(s.bottom x).trans (congrArg s.old (bot x)),top x⟩


/-- Parameterize the belt by its second disk's boundary. -/
def beltHomeo (k q : ℕ) : Surface k ≃ₜ belt q (k+1) where
  toFun x := ⟨free (⟨x.val.val,x.property⟩,⟨0,by simp⟩),rfl,x.property⟩
  invFun y := ⟨⟨y.val.2.val,mem_closedBall_zero_iff.mpr y.val.2.property⟩,y.property.2⟩
  left_inv x := rfl
  right_inv y := Subtype.ext (Prod.ext (Subtype.ext y.property.1.symm) rfl)
  continuous_toFun := by
    unfold free wall
    fun_prop
  continuous_invFun := by fun_prop

def beltMap {p : ℕ} (q : ℕ) (h : k+1 = p) : Surface k ≃ₜ belt q p :=
  h ▸ beltHomeo k q

theorem beltMap_val {p : ℕ} (h : k+1 = p) (x : Surface k) :
    (beltMap q h x).val =
      free (sphereCast h ⟨x.val.val,x.property⟩,⟨0,by simp⟩) := by
  subst p
  rfl

theorem beltAtCut {p r : ℕ} (h : k+1 = p) (e : r = q)
    (a : Framing L (k+1) r) (g : L.X → N.X) (u : Handle q p → Y.X)
    (wallEq : ∀ z, G.map (g (a.a z)) = u (free (sphereCast h z.1,diskCast e z.2)))
    (x : Surface k) :
    G.map (g (att a x)) = u (beltMap q h x).val := by
  rw [beltMap_val]
  subst r
  exact wallEq _

theorem throughExtension (P : HandleLayer F G k q)
    (lo : Fin n ≃ {m // m ∈ P.marks}) (order : Order P lo)
    (i : Fin n) (y : N.X) (z : Handle k q) (hz : P.outgoing.map y = (lo i).val.2 z) :
    Cocore.level P.extension y 0 = (order.hi i).val.2 z ∧
    Cocore.level P.extension y 1 = G.map y := by
  rw [order.push,(stripEnds P.extension y).1,hz]
  exact ⟨rfl,(stripEnds P.extension y).2⟩

theorem atMiddle {B : IncomingManifold} {P : LowerData B n} (E : BodyData P) (x : B.M) :
    E.upper.old (P.f (P.D.incoming.incl x)) = E.f (E.D.incoming.incl x) := by
  rw [show P.f (P.D.incoming.incl x) = _ from congrFun P.incoming x,
    show E.f (E.D.incoming.incl x) = _ from congrFun E.incoming x]
  exact congrFun E.base (P.a x)

private theorem wallImage (P : HandleLayer F G k q) (cp : CompactSpace W.X)
    (m : {m // m ∈ blocks P}) (z : Wall k q) :
    P.old (F.map (m.val.1.a z)) = m.val.2 (wall z) :=
  (((LayerRetract.layerMotion P (.inl cp)).1.2.1 _ m.property).2 _ _).mpr ⟨z,rfl,rfl⟩

private theorem cutPath {C : Cobordism L N} (T : TwoLayer C k)
    {a : T.middle.X} {p : T.lower.cut.X} {w : C.W.X}
    (h : T.lower.outgoing.map a = p)
    (e : T.upper.old (T.intermediate.outgoing.map a) = w) :
    let γ := T.upper.old ∘ Cocore.level T.lower.extension a
    Continuous γ ∧ γ 0 = T.upper.old (T.lower.afterStrip p) ∧ γ 1 = w := by
  have cont {X Z : Body.{0} (d+1)} {M : HandleData.Closed.{0} d}
      {H : Face X M} {K : Face Z M} {j}
      (ext : Extension H K j) (x : M.X) : Continuous (Cocore.level ext x) := by
    cases ext with
    | skip => exact continuous_const
    | strip _ s _ _ => exact s.stripEmb.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨zero,one⟩ := stripEnds T.lower.extension a
  rw [h] at zero
  exact ⟨(LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.continuous.comp
    (cont T.lower.extension a),congrArg T.upper.old zero,(congrArg T.upper.old one).trans e⟩

section
variable {B : IncomingManifold} {P : LowerData B n} {hd : 5 ≤ B.M.dim}
  {b : Fin n → Surgery.Datum P.M 2 (B.M.dim-3)} (Q : Data P hd b)

/-- The reverse lower free face reaches the forward attaching wall along
the specified reverse extension, including when the extension is skipped. -/
theorem forwardWall (i : Fin n) (z : Wall 3 (B.M.dim-2)) :
    let a := Q.level.symm (P.level.symm ((Q.hi i).val.1.a z))
    let γ := Q.U.upper.old ∘ Cocore.level Q.U.lower.extension a
    Continuous γ ∧ γ 0 = Q.U.upper.old (Q.U.lower.afterStrip ((Q.loR i).val.2
      (free (sphereCast (show 3 = B.M.dim+1-(B.M.dim-2) by omega) z.1,z.2)))) ∧
    γ 1 = (Q.hi i).val.2 (wall z) := by
  refine cutPath Q.U (Q.wallA i z) ?_
  rw [← Q.common,P.level.apply_symm_apply]
  exact wallImage Q.upper P.C.compact (Q.hi i) z

/-- The original lower free face reaches the reverse attaching wall
along the given forward extension. -/
theorem reverseWall (j : Fin n) (z : Wall (B.M.dim-2+1) (B.M.dim-(B.M.dim-2))) :
    let a := P.level (Q.level ((Q.hiR j).val.1.a z))
    let γ := Q.upper.old ∘ Cocore.level P.P.extension a
    Continuous γ ∧ γ 0 = Q.upper.old (P.P.afterStrip ((P.lo j).val.2
      (free (sphereCast (show B.M.dim-2+1 = B.M.dim+1-2 by omega) z.1,
        diskCast (show B.M.dim-(B.M.dim-2) = 2 by omega) z.2)))) ∧
    γ 1 = (Q.hiR j).val.2 (wall z) := by
  refine cutPath Q.toBodyData.T (Q.wallB j z) ?_
  change Q.upper.old (P.C.outgoing.map (P.level (Q.level ((Q.hiR j).val.1.a z)))) = _
  rw [Q.common,Q.level.symm_apply_apply]
  exact wallImage Q.U.upper Q.U.intermediate.compact (Q.hiR j) z
end


def wallFoot (p q : ℕ) : Wall (p+1) (q+1) ≃ₜ Surgery.Foot p q where
  toFun x := (⟨x.1.val,mem_sphere_zero_iff_norm.mpr x.1.property⟩,x.2)
  invFun x := (⟨x.1.val,mem_sphere_zero_iff_norm.mp x.1.property⟩,x.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem framings {M : Space} (e : M ≃ₜ N.X) (he : IsDiffeomorphism M.presentation N.smooth e)
    {r : ℕ} (hr : q+1 = r) (hd : 3+r = d+1)
    (b : Fin n → Surgery.Datum M 2 q)
    (hb : Pairwise fun i j => Disjoint (range (b i).a) (range (b j).a)) :
    ∃ a : Fin n → Framing N 3 r,
      (Pairwise fun i j => Disjoint (range (a i).a) (range (a j).a)) ∧
      ∀ i x, e (Surgery.core (b i) (P202.SpheresDisks.diskBoundaryHomeomorph 3 x)) =
        att (a i) x := by
  subst r
  let a : Fin n → Framing N 3 (q+1) := fun i =>
    { dim := hd
      a := e ∘ (b i).a ∘ wallFoot 2 q
      emb := e.isEmbedding.comp ((b i).embedding.comp (wallFoot 2 q).isEmbedding)
      smooth := by
        intro z m s f x hx
        exact (Rounding.attaching_plots (b i) _ m s (wallFoot 2 q ∘ f) x rfl).trans
          (DGlue.diffeoPlots he _ x) }
  refine ⟨a,?_,fun _ _ => rfl⟩
  intro i j h
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  exact Set.disjoint_left.mp (hb h) (mem_range_self (wallFoot 2 q x))
    ⟨wallFoot 2 q y,e.injective hy⟩

theorem prepare {B : IncomingManifold} (P : LowerData B n) (hd : 5 ≤ B.M.dim)
    (b : Fin n → Surgery.Datum P.M 2 (B.M.dim-3))
    (hb : Pairwise fun i j => Disjoint (range (b i).a) (range (b j).a)) :
    ∃ (a : Fin n → Framing P.N 3 (B.M.dim-2)) (R : Fin n → P.N.X → V 2),
      (Pairwise fun i j => Disjoint (range (a i).a) (range (a j).a)) ∧
      (∀ i, ∃ H : C(unitInterval × Surgery.S 2,P.M),
        (∀ u, H (0,u) = Surgery.core (b i) u) ∧
        ∀ x, H (1,P202.SpheresDisks.diskBoundaryHomeomorph 3 x) =
          P.level.symm (att (a i) x)) ∧
      (∀ j y w, P.P.outgoing.map y = (P.lo j).val.2 w → R j y = w.1.val) ∧
      ∀ i j x, P.P.outgoing.map (att (a i) x) ∈ (P.lo j).val.2 '' belt 2 (B.M.dim+1-2) →
        regularAt x (R j ∘ att (a i)) := by
  obtain ⟨a,dis,eq⟩ := framings (r := B.M.dim-2) P.level P.smoothLevel
    (by omega) (by omega) b hb
  obtain ⟨φ,R,read,tr⟩ := position P.P P.lo a
  exact ⟨fun i => moved φ (a i),R,movedApart φ a dis,
    fun i => motion P φ (b i) (a i) (eq i),read,tr⟩


section Normal
open scoped Manifold ContDiff Topology
open PairedLowerLinks.Foot
open PairedSignSpec (round deriv)
variable {M : Space} {cl : ClosedSpace M} {p : ℕ}
  (a : Framing (closedModel M cl) (p+1) (q+1)) (R : M → V (q+1))
  (read : ∀ z, R (a.a z) = z.2.val)


theorem inverseWall (z : Wall (p+1) (q+1)) :
    wallPoint ((wallFoot p q z).1,z.2.val) = z := by
  simp only [wallPoint,dite_eq_left z.2.property]
  rfl

include read in
theorem projSmooth (u : Surgery.S p) :
    ContMDiffAt M.model 𝓘(ℝ,V (q+1)) ∞ R (a.a (wallPoint (u,0))) := by
  let z : Wall (p+1) (q+1) := wallPoint (u,0)
  have hz : z.2.val = 0 := by simp [z,wallPoint]
  have mem : range a.a ∈ 𝓝 (a.a z) :=
    mem_of_superset ((JointTopology.Surgery.open_foot a).mem_nhds
      ⟨z,by simp [hz],rfl⟩) (image_subset_range _ _)
  obtain ⟨g,dg,eg⟩ := backward a (u,0) (by simp)
  apply dg.snd.congr_of_eventuallyEq
  rw [← a.emb.map_nhds_of_mem z mem]
  let j : Wall (p+1) (q+1) → Rounding.domain p q := fun w => ((wallFoot p q w).1,w.2.val)
  have cj : Continuous j := by unfold j; fun_prop
  have ez : j z = (u,0) := Prod.ext rfl hz
  have t : Tendsto j (𝓝 z) (𝓝 (u,0)) := ez ▸ cj.tendsto z
  apply eventually_map.mpr
  filter_upwards [t.eventually eg] with w hw
  change g (a.a (wallPoint ((wallFoot p q w).1,w.2.val))) = j w at hw
  rw [inverseWall] at hw
  rw [hw,read]

include read in
theorem projDeriv (u : Surgery.S p) (v : V p × V (q+1)) :
    mfderiv M.model 𝓘(ℝ,V (q+1)) R (a.a (wallPoint (u,0)))
      (mfderiv (Surgery.model p q) M.model (a.a ∘ wallPoint) (u,0) v) = v.2 := by
  have eq : R ∘ (a.a ∘ wallPoint) =ᶠ[𝓝 (u,(0 : V (q+1)))] Prod.snd := by
    filter_upwards [continuous_snd.continuousAt.norm.eventually
      (gt_mem_nhds (show ‖(0 : V (q+1))‖ < 1 by simp))] with y hy
    simp only [Function.comp_apply,read,wallPoint,dite_eq_left (le_of_lt hy)]
  have e := eq.mfderiv_eq (I := Surgery.model p q) (I' := 𝓘(ℝ,V (q+1)))
  rw [mfderiv_comp (u,0) ((projSmooth a R read u).mdifferentiableAt (by simp))
    ((forward a (u,0) (by simp)).mdifferentiableAt (by simp)),mfderiv_snd] at e
  exact DFunLike.congr_fun e v

theorem attRound : att a ∘ (round p).symm =
    (a.a ∘ wallPoint) ∘ (fun u : Surgery.S p => (u,(0 : V (q+1)))) := by
  funext u
  simp only [Function.comp_apply,wallPoint,dite_eq_left (show ‖(0 : V (q+1))‖ ≤ 1 by simp)]
  rfl

theorem attDeriv (x : Surface p) (v : V p) :
    deriv (M := M) (att a) x v =
      mfderiv (Surgery.model p q) M.model (a.a ∘ wallPoint) (round p x,0) (v,0) := by
  have hi : MDifferentiableAt 𝓘(ℝ,V p) (Surgery.model p q)
      (fun u : Surgery.S p => (u,(0 : V (q+1)))) (round p x) :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  unfold PairedSignSpec.deriv
  rw [attRound,mfderiv_comp (f := fun u : Surgery.S p => (u,(0 : V (q+1)))) (round p x) ((forward a (round p x,0) (by simp)).mdifferentiableAt
    (by simp)) hi,mfderiv_prod_left]
  rfl

def normal (read : ∀ z, R (a.a z) = z.2.val) : PairedSignSpec.Normal (M := M) (att a) (q+1) where
  emb := by
    let : CompactSpace (Surface p) := (round p).symm.compactSpace
    refine ((attachCont a).isClosedEmbedding ?_).isEmbedding
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun w : Wall (p+1) (q+1) => w.1.val)
      (a.emb.injective h)))
  smooth := by
    rw [attRound]
    intro u
    exact (forward a (u,0) (by simp)).comp u (contMDiffAt_id.prodMk contMDiffAt_const)
  inj := by
    intro x u v h
    rw [attDeriv,attDeriv] at h
    exact congrArg Prod.fst ((PairedLowerLinks.Foot.regular a (round p x,0) (by simp)).1 h)
  proj := R
  zero := fun x => read (⟨x.val.val,x.property⟩,⟨0,by simp⟩)
  regular := by
    intro x
    have he : att a x = a.a (wallPoint (round p x,0)) := by
      simp only [wallPoint,dite_eq_left (show ‖(0 : V (q+1))‖ ≤ 1 by simp)]
      rfl
    rw [he]
    exact projSmooth a R read _
  onto := by
    intro x v
    have he : att a x = a.a (wallPoint (round p x,0)) := by
      simp only [wallPoint,dite_eq_left (show ‖(0 : V (q+1))‖ ≤ 1 by simp)]
      rfl
    rw [he]
    exact ⟨_,projDeriv a R read (round p x) (0,v)⟩
  ker := by
    intro x
    have he : att a x = a.a (wallPoint (round p x,0)) := by
      simp only [wallPoint,dite_eq_left (show ‖(0 : V (q+1))‖ ≤ 1 by simp)]
      rfl
    ext v
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    simp only [ContinuousLinearMap.coe_coe]
    rw [he]
    constructor
    · intro h
      obtain ⟨⟨u,w⟩,rfl⟩ := (PairedLowerLinks.Foot.regular a (round p x,0) (by simp)).2 v
      rw [projDeriv a R read] at h
      change w = 0 at h
      exact ⟨u,by rw [h]; exact attDeriv a x u⟩
    · rintro ⟨u,rfl⟩
      refine Eq.trans (congrArg (fun w : Fin M.dim → ℝ => mfderiv M.model 𝓘(ℝ,V (q+1)) R (a.a (wallPoint (round p x,0))) w) (attDeriv a x u)) ?_
      exact projDeriv a R read (round p x) (u,0)
end Normal
open PairedSignSpec (Normal round)
theorem span {M : Space} {a : Surface k → M} {b : Surface l → M}
    (A : Normal a l) (B : Normal b k) {x : Surface k} {y : Surface l}
    (hit : a x = b y) (reg : regularAt x (B.proj ∘ a)) :
    LinearMap.range (PairedSignSpec.deriv a x).toLinearMap ⊔
      LinearMap.range (PairedSignSpec.deriv b y).toLinearMap = ⊤ := by
  obtain ⟨g,t,rfl,dg,sur⟩ := reg
  let u := round k ∘ g
  let s := a ∘ (round k).symm
  have hs : s (u t) = b y := by simp [s,u,hit]
  have hp : MDifferentiableAt M.model 𝓘(ℝ,V k) B.proj (s (u t)) :=
    hs.symm ▸ (B.regular y).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt 𝓘(ℝ,V k) M.model s (u t) :=
    (A.smooth _).mdifferentiableAt (by simp)
  have du : MDifferentiableAt 𝓘(ℝ,V k) 𝓘(ℝ,V k) u t := (dg t).mdifferentiableAt (by simp)
  have eq : (B.proj ∘ a) ∘ g = (B.proj ∘ s) ∘ u := by
    funext z
    simp [s,u]
  rw [eq] at sur
  have chain : fderiv ℝ ((B.proj ∘ s) ∘ u) t =
      ((mfderiv M.model 𝓘(ℝ,V k) B.proj (s (u t))).comp
        (mfderiv 𝓘(ℝ,V k) M.model s (u t))).comp (mfderiv 𝓘(ℝ,V k) 𝓘(ℝ,V k) u t) := by
    have c := mfderiv_comp t (hp.comp (u t) hd) du
    rw [mfderiv_comp (u t) hp hd,mfderiv_eq_fderiv] at c
    exact c
  rw [chain] at sur
  rw [← B.ker y,← hs]
  apply top_unique
  intro v _
  obtain ⟨w,hw⟩ := sur (mfderiv M.model 𝓘(ℝ,V k) B.proj (s (u t)) v)
  let z := mfderiv 𝓘(ℝ,V k) 𝓘(ℝ,V k) u t w
  let m : Fin M.dim → ℝ := mfderiv 𝓘(ℝ,V k) M.model s (u t) z
  refine Submodule.mem_sup.mpr ⟨m,⟨z,rfl⟩,(show Fin M.dim → ℝ from v)-m,?_,by abel⟩
  rw [LinearMap.mem_ker,map_sub]
  exact sub_eq_zero.mpr hw.symm
open PairedLowerLinks.Foot (closedModel)
theorem normalOfLevel {M : Space} (cl : ClosedSpace M) (dim : M.dim = d)
    (e : L.X ≃ₜ M) (he : ∀ z, matchesAt (charts L.smooth) (charts M.presentation) e z)
    (a : Framing L (k+1) q) (h : q = l) (hl : 0 < l) (R : M → V l)
    (read : ∀ z, R (e (a.a z)) = (diskCast h z.2).val) :
    ∃ D : Normal (M := M) (e ∘ att a) l, D.proj = R := by
  subst q
  cases l with
  | zero => omega
  | succ l =>
    let b : Framing (closedModel M cl) (k+1) (l+1) :=
      { dim := by rw [dim]; exact a.dim
        a := e ∘ a.a
        emb := e.isEmbedding.comp a.emb
        smooth := fun z m s f x hx => (a.smooth z m s f x hx).trans
          (he _ m s (a.a ∘ f) x rfl) }
    exact ⟨normal b R read,rfl⟩

theorem reversePlots {M : Space} (e : M ≃ₜ L.X)
    (he : IsDiffeomorphism M.presentation L.smooth e) (z) :
    matchesAt (charts L.smooth) (charts M.presentation) e.symm z := by
  intro m s f x _
  have h := DGlue.diffeoPlots he (e.symm ∘ f) x
  rw [show e ∘ e.symm ∘ f = f from funext fun y => e.apply_symm_apply _] at h
  exact h.symm

theorem readout (P : HandleLayer F G k q) (lo : Fin n ≃ {m // m ∈ P.marks}) :
    ∃ R : Fin n → N.X → V k, ∀ i y z, P.outgoing.map y = (lo i).val.2 z → R i y = z.1.val := by
  classical
  let : Nonempty (Handle k q) := ⟨(⟨0,by simp⟩,⟨0,by simp⟩)⟩
  refine ⟨fun i y => (Function.invFun (lo i).val.2 (P.outgoing.map y)).1.val,?_⟩
  intro i y z h
  dsimp only
  rw [h,Function.leftInverse_invFun
    ((LayerRetract.batchMotion P.handles).1.2.1 _ (lo i).property).1.injective z]
variable {B : IncomingManifold} (P : LowerData B n)

/-- The remaining construction, independent of the choice of regular value. -/
structure Glued (hd : 5 ≤ B.M.dim) (a : Fin n → Framing P.N 3 (B.M.dim-2))
    extends BodyData P where
  hi : Fin n ≃ {m // m ∈ blocks upper}
  foot : ∀ i, (hi i).val.1 = a i
  loR : Fin n ≃ {m // m ∈ U.lower.marks}
  hiR : Fin n ≃ {m // m ∈ blocks U.upper}
  wallA : ∀ i z, U.lower.outgoing.map (level.symm (P.level.symm ((hi i).val.1.a z))) =
    (loR i).val.2 (free (sphereCast (show 3 = B.M.dim+1-(B.M.dim-2) by omega) z.1,z.2))
  wallB : ∀ j z, P.P.outgoing.map (P.level (level ((hiR j).val.1.a z))) =
    (P.lo j).val.2 (free (sphereCast (show B.M.dim-2+1 = B.M.dim+1-2 by omega) z.1,
      diskCast (show B.M.dim-(B.M.dim-2) = 2 by omega) z.2))

def Gluing : Prop := ∀ {B : IncomingManifold} {n : ℕ} (P : LowerData B n)
    (hd : 5 ≤ B.M.dim) (a : Fin n → Framing P.N 3 (B.M.dim-2)),
  Pairwise (fun i j => Disjoint (range (a i).a) (range (a j).a)) →
  Nonempty (Glued P hd a)

theorem attachFor {B : IncomingManifold} {n : ℕ} (P : LowerData B n) (hd : 5 ≤ B.M.dim)
    (glue : ∀ a : Fin n → Framing P.N 3 (B.M.dim-2),
      Pairwise (fun i j => Disjoint (range (a i).a) (range (a j).a)) →
        Nonempty (Glued P hd a))
    (b : Fin n → Surgery.Datum P.M 2 (B.M.dim-3))
    (hb : Pairwise fun i j => Disjoint (range (b i).a) (range (b j).a)) :
    Nonempty (Data P hd b) := by
  obtain ⟨a,R,dis,mot,read,reg⟩ := prepare P hd b hb
  obtain ⟨Z⟩ := glue a dis
  obtain ⟨S,readS⟩ := readout Z.U.lower Z.loR
  have ha : 3 = B.M.dim+1-(B.M.dim-2) := by omega
  have hb' : B.M.dim-2+1 = B.M.dim+1-2 := by omega
  have hq : B.M.dim-(B.M.dim-2) = 2 := by omega
  have fa (i) := beltAtCut ha rfl (Z.hi i).val.1 (Z.level.symm ∘ P.level.symm)
    (G := Z.U.lower.outgoing) (Z.loR i).val.2 (Z.wallA i)
  have fb (j) := beltAtCut hb' hq (Z.hiR j).val.1 (P.level ∘ Z.level)
    (G := P.P.outgoing) (P.lo j).val.2 (Z.wallB j)
  choose A pa using fun i => normalOfLevel P.D.closed₁ P.dim P.level.symm
    (reversePlots P.level P.smoothLevel) (Z.hi i).val.1 rfl (by omega)
    (S i ∘ Z.level.symm) (fun z => readS i _ _ (Z.wallA i z))
  choose D pd using fun j => normalOfLevel P.D.closed₁ P.dim Z.level
    (fun _ _ _ f x _ => DGlue.diffeoPlots Z.smoothLevel f x) (Z.hiR j).val.1 hq (by omega)
    (R j ∘ P.level) (fun z => read j _ _ (Z.wallB j z))
  refine ⟨⟨Z.toBodyData,Z.hi,Z.loR,Z.hiR,Z.wallA,Z.wallB,
    fun _ => beltMap _ ha,fun _ => beltMap _ hb',fa,fb,?_,
    fun i j => R j ∘ att (Z.hi i).val.1,fun j i => S i ∘ att (Z.hiR j).val.1,
    fun _ j _ _ h => read j _ _ h,fun _ i _ _ h => readS i _ _ h,
    ⟨A,D,?_,?_,?_⟩⟩⟩
  · intro i
    rw [Z.foot]
    exact mot i
  · intro i j x y h
    apply span (A i) (D j) h
    have hit : att (Z.hi i).val.1 x = (P.level ∘ Z.level) (att (Z.hiR j).val.1 y) := by
      exact (P.level.apply_symm_apply _).symm.trans (congrArg P.level h)
    rw [pd,show (R j ∘ P.level) ∘ P.level.symm ∘ att (Z.hi i).val.1 =
      R j ∘ att (Z.hi i).val.1 from funext fun t => by simp,Z.foot]
    apply reg
    refine ⟨_,(beltMap _ hb' y).property,?_⟩
    rw [← Z.foot,hit]
    exact (fb j y).symm
  · intro i j x y _
    rw [pd]
    exact Eventually.of_forall fun z => by simp
  · intro j i y x _
    rw [pa]
    exact Eventually.of_forall fun z => by simp

theorem attachOfGluing (glue : Gluing) : PairedUpperSpec.statement := by
  intro B n P hd
  exact attachFor P hd (glue P hd)

namespace Orient
open PairedLowerLinks PairedLowerLinks.Signs
open Surgery.Rounding.BoundarySigns
open SmoothManifolds.OrientationCoverData SmoothManifolds.OrientationCover
open private JointTopology.LayerLift.diskConvex from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerLift
open private JointTopology.LayerRetract.paste JointTopology.LayerRetract.compactCut
  JointTopology.LayerRetract.collar from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerRetract

variable {X : Geometry.Space}

theorem fillWall (hk : 2 ≤ k) (f : Handle k q → X) (hf : Continuous f)
    (u : Wall k q → CoverSpace X) (hu : Over (f ∘ wall) u) : Extend wall f u := by
  let : ContractibleSpace (Disk k) := (JointTopology.LayerLift.diskConvex k).contractibleSpace ⟨0,by simp⟩
  let : ContractibleSpace (Disk q) := (JointTopology.LayerLift.diskConvex q).contractibleSpace ⟨0,by simp⟩
  let : LocallyPathConnectedSpace (Disk k) := Convex.locallyPathConnectedSpace _ (JointTopology.LayerLift.diskConvex k)
  let : LocallyPathConnectedSpace (Disk q) := Convex.locallyPathConnectedSpace _ (JointTopology.LayerLift.diskConvex q)
  let : PreconnectedSpace (HandleData.Sphere k) := by
    apply isPreconnected_iff_preconnectedSpace.mp
    have h : 1 < Module.finrank ℝ (V k) := by simp [V]; omega
    simpa [Metric.sphere] using! isPreconnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank h) (0 : V k) 1
  let z : Wall k q := (⟨EuclideanSpace.single ⟨0,by omega⟩ 1,by simp⟩,⟨0,by simp⟩)
  have cov := isCovering_projection (S := X.presentation)
  obtain ⟨v,⟨vz,pv⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    ⟨f,hf⟩ (wall z) (u z) (hu.2 z)
  refine ⟨v,⟨v.continuous,congrFun pv⟩,?_⟩
  have cw : Continuous (@wall k q) := by unfold wall; fun_prop
  exact congrFun (cov.eq_of_comp_eq (v.continuous.comp cw) hu.1
    (funext fun w => (congrFun pv (wall w)).trans (hu.2 w).symm) z vz)

theorem pasteOver {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    {f : A → D} {g : B → D} (hf : Function.Injective f) (hg : Function.Injective g)
    (hq : IsQuotientMap (Sum.elim f g)) (j : D → X)
    {u : A → CoverSpace X} {v : B → CoverSpace X}
    (hu : Over (j ∘ f) u) (hv : Over (j ∘ g) v)
    (eq : ∀ a b, f a = g b → u a = v b) : Extend f j u := by
  obtain ⟨H,hH,l,r⟩ := JointTopology.LayerRetract.paste hf hg hq (hu.1.comp continuous_snd)
    (hv.1.comp continuous_snd) (fun _ => eq)
  refine ⟨fun t => H (0,t),⟨hH.comp (continuous_const.prodMk continuous_id),?_⟩,l 0⟩
  intro t
  obtain ⟨a,rfl⟩ := hq.surjective t
  cases a with
  | inl a => exact (congrArg (projection X.presentation) (l 0 a)).trans (hu.2 a)
  | inr b => exact (congrArg (projection X.presentation) (r 0 b)).trans (hv.2 b)

theorem overStep {a : Wall k q → W.X} (hk : 2 ≤ k) (P : Pushout W Y a)
    (ca : Continuous a) (j : Y.X → X) (cj : Continuous j)
    (u : W.X → CoverSpace X) (hu : Over (j ∘ P.old) u) : Extend P.old j u := by
  obtain ⟨v,hv,ev⟩ := fillWall hk (j ∘ P.block) (cj.comp P.blockEmb.continuous)
    (u ∘ a) ⟨hu.1.comp ca,fun z => (hu.2 _).trans
      (congrArg j ((P.meet _ _).mpr ⟨z,rfl,rfl⟩))⟩
  apply pasteOver P.oldEmb.injective P.blockEmb.injective P.quotientMap j hu hv
  intro x y e
  obtain ⟨z,rfl,rfl⟩ := (P.meet _ _).mp e
  exact (ev z).symm

theorem overBatch {f ms} (hk : 2 ≤ k) (batch : Batch F k q G f ms)
    (j : Y.X → X) (cj : Continuous j) (u : W.X → CoverSpace X)
    (hu : Over (j ∘ f) u) : Extend f j u := by
  induction batch with
  | start G f hf _ =>
    obtain ⟨_,g,hg,left,right⟩ := hf
    refine ⟨u ∘ g,⟨hu.1.comp (continuous_iff_continuousAt.mpr fun x => (hg x).1),
      fun y => (hu.2 _).trans (congrArg j (right y))⟩,fun x => congrArg u (left x)⟩
  | add _ _ _ S _ _ _ ih =>
    obtain ⟨v,hv,ev⟩ := ih _ (cj.comp S.glue.oldEmb.continuous) hu
    obtain ⟨w,hw,ew⟩ := overStep hk S.glue.toPushout S.glue.foot.2.2.1.continuous j cj v hv
    exact ⟨w,hw,fun x => (ew _).trans (ev x)⟩

theorem alongRetract {A D : Type} [TopologicalSpace A] [TopologicalSpace D]
    {i : A → D} (hi : IsEmbedding i) {H} (h : CoreData.Strong (range i) H)
    (j : D → X) (cj : Continuous j) (u : A → CoverSpace X) (hu : Over (j ∘ i) u) :
    Extend i j u := by
  let r := fun x : D => hi.toHomeomorph.symm ⟨H (1,x),h.2.2.1 x⟩
  have cr : Continuous r := hi.toHomeomorph.symm.continuous.comp
    ((h.1.comp (continuous_const.prodMk continuous_id)).subtype_mk _)
  have er (x) : i (r x) = H (1,x) := congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply _)
  let K : C(unitInterval × D,X) := ⟨fun p => j (H (unitInterval.symm p.1,p.2)),
    cj.comp (h.1.comp (by fun_prop :
      Continuous (fun p : unitInterval × D => (unitInterval.symm p.1,p.2))))⟩
  let a : C(D,CoverSpace X) := ⟨u ∘ r,hu.1.comp cr⟩
  have init (x) : K (0,x) = projection X.presentation (a x) := by
    change j (H (unitInterval.symm 0,x)) = projection X.presentation (u (r x))
    rw [unitInterval.symm_zero,hu.2,Function.comp_apply,er]
  have cov := isCovering_projection (S := X.presentation)
  let V := cov.liftHomotopy K a init
  refine ⟨fun x => V (1,x),⟨V.continuous.comp (continuous_const.prodMk continuous_id),?_⟩,?_⟩
  · intro x
    refine (congrFun (cov.liftHomotopy_lifts K a init) (1,x)).trans ?_
    change j (H (unitInterval.symm 1,x)) = j x
    rw [unitInterval.symm_one,h.2.1]
  · intro x
    have stay (t) := h.2.2.2 t (i x) (mem_range_self x)
    have zero : V (0,i x) = u x := (cov.liftHomotopy_zero K a init _).trans
      (congrArg u (hi.injective ((er _).trans (stay 1))))
    refine congrFun (cov.eq_of_comp_eq (V.continuous.comp (continuous_id.prodMk
      (continuous_const (y := i x)))) (continuous_const (y := u x)) ?_ 0 zero) 1
    funext t
    refine (congrFun (cov.liftHomotopy_lifts K a init) (t,i x)).trans ?_
    exact (congrArg j (stay _)).trans (hu.2 x).symm

theorem overLayer (hk : 2 ≤ k) (cw : CompactSpace W.X) (P : HandleLayer F G k q)
    (j : Y.X → X) (cj : Continuous j) (u : W.X → CoverSpace X)
    (hu : Over (j ∘ P.old) u) : Extend P.old j u := by
  obtain ⟨hi,H,hH⟩ := JointTopology.LayerRetract.collar P.extension (.inl (JointTopology.LayerRetract.compactCut P.handles cw))
  obtain ⟨v,hv,ev⟩ := overBatch hk P.handles _ (cj.comp hi.continuous) u hu
  obtain ⟨w,hw,ew⟩ := alongRetract hi.isEmbedding hH j cj v hv
  exact ⟨w,hw,fun x => (ew _).trans (ev x)⟩

end Orient

namespace Orient
open PairedLowerLinks PairedLowerLinks.Signs PairedLowerLinks.Models
open JointTopology.C3_1

variable {P : LowerData B n} {Z : HandleData.Closed.{0} B.M.dim} {C : Cobordism P.L Z}

/-- Reparametrize just the incoming face using the smooth marking supplied
with the lower layer. Both images in the body remain fixed. -/
theorem remark (P : LowerData B n) (C : Cobordism P.L Z) :
    ∃ E : Cobordism (Charts.base B) Z, ∃ f : E.W.X ≃ₜ C.W.X,
      IsDiffeomorphism E.W.smooth C.W.smooth f ∧
      f ∘ E.incoming.map = C.incoming.map ∘ P.a ∧ f ∘ E.outgoing.map = C.outgoing.map := by
  have pa := paramEmb (DGlue.embeddingOfMatches P.a.isEmbedding P.smoothA.1
    (fun _ _ _ g x _ => DGlue.diffeoPlots P.smoothA g x))
  have bd : JointTopology.boundary C.W.smooth =
      range (C.incoming.map ∘ P.a) ∪ range C.outgoing.map := by
    rw [range_comp, P.a.surjective.range_eq, image_univ]
    unfold Face.map
    rw [range_comp,range_comp,← image_union,C.cover,image_univ,Subtype.range_coe]
  obtain ⟨F,G,hF,hG,dis,cov⟩ := makeEnds (A := Charts.base B) (B := Z) C.W _ _
    (pa.comp (faceParam C.incoming)) (faceParam C.outgoing)
    (fun x y h => Set.disjoint_left.mp C.separate (mem_range_self (P.a x))
      ⟨y,Subtype.ext h.symm⟩) bd
  exact ⟨⟨C.W,C.compact,F,G,dis,cov⟩,Homeomorph.refl _,identityDiffeo _,hF,hG⟩

theorem extendsIn (upper : HandleLayer P.C.outgoing C.outgoing 3 (B.M.dim-2))
    (base : upper.old ∘ P.C.incoming.map = C.incoming.map)
    {E : Cobordism (Charts.base B) Z} (f : E.W.X ≃ₜ C.W.X)
    (eq : f ∘ E.incoming.map = C.incoming.map ∘ P.a) : Extends (leftMark E) := by
  intro u cu pu
  let X := space E.W (Nat.succ_pos _)
  let j : C.W.X → X := f.symm
  have cj : Continuous j := f.symm.continuous
  have upperCont := (LayerRetract.layerMotion upper (.inl P.C.compact)).1.1.continuous
  have lowerCont := (LayerRetract.layerMotion P.P (.inl P.initial.compact)).1.1.continuous
  let t := (j ∘ upper.old) ∘ P.P.old
  have et (x) : t (P.initial.incoming.map x) = (leftMark E).incl (P.a.symm x) := by
    apply f.injective
    change f (f.symm (upper.old ((P.P.old ∘ P.initial.incoming.map) x))) =
      (f ∘ E.incoming.map) (P.a.symm x)
    rw [f.apply_symm_apply,P.lowerBase,eq,Function.comp_apply,P.a.apply_symm_apply]
    exact congrFun base x
  obtain ⟨v,hv,ev⟩ := Signs.cylinder (W := X) P.cylinder t
    ((cj.comp upperCont).comp lowerCont) (u ∘ P.a.symm)
    ⟨cu.comp P.a.symm.continuous,fun x => (pu _).trans (et x).symm⟩
  obtain ⟨w,hw,ew⟩ := overLayer (X := X) le_rfl P.initial.compact P.P
    (j ∘ upper.old) (cj.comp upperCont) v hv
  obtain ⟨r,hr,er⟩ := overLayer (X := X) (by decide) P.C.compact upper j cj w hw
  refine ⟨r ∘ f,hr.1.comp f.continuous,fun x => (hr.2 _).trans (f.symm_apply_apply x),?_⟩
  intro x
  change r ((f ∘ E.incoming.map) x) = _
  rw [eq,← base,← P.lowerBase]
  simp only [Function.comp_apply,er,ew,ev,P.a.symm_apply_apply]

theorem marked (hd : 5 ≤ B.M.dim)
    (upper : HandleLayer P.C.outgoing C.outgoing 3 (B.M.dim-2))
    (base : upper.old ∘ P.C.incoming.map = C.incoming.map) :
    ∃ (D : MarkedCobordism B) (b : D.M₁ ≃ₜ Z.X) (g : D.W ≃ₜ C.W.X),
      IsDiffeomorphism D.M₁.presentation Z.smooth b ∧
      IsDiffeomorphism D.W.presentation C.W.smooth g ∧
      g ∘ D.incoming.incl = C.incoming.map ∘ P.a ∧
      g ∘ D.outgoing.incl = C.outgoing.map ∘ b := by
  have hp : 0 < B.M.dim := by omega
  obtain ⟨E,f,hf,eq,top⟩ := remark P C
  obtain ⟨w,o,left,right⟩ := Signs.orientations (leftMark E) (rightMark E hp)
    B.orientation (extendsIn upper base f eq)
  obtain ⟨l,r,_⟩ := DCollar.disjoint E.incoming E.outgoing E.separate
  let lc := Collars.chart (B := B.M) (Y := E.W) (i := leftMark E) l
  let rc := Collars.chart (B := space Z.toBody hp) (Y := E.W) (i := rightMark E hp) r
  let D : MarkedCobordism B :=
    ⟨space E.W (Nat.succ_pos _),E.compact,w,space Z.toBody hp,Models.closed Z hp,o,
      leftMark E,rightMark E hp,Models.separate (cl := B.closed) E,
      Models.cover (cl := B.closed) E,⟨_,mem_range_self lc⟩,⟨_,mem_range_self rc⟩,left,right⟩
  exact ⟨D,Homeomorph.refl _,f,identityDiffeo Z.toBody,hf,eq,top⟩
end Orient
/-- Propagate the actual cylinder parameter through two batches. -/
theorem collars {A M : HandleData.Closed.{0} d} {C : Cobordism L N}
    {I : Cobordism L A} {J : Cobordism L M}
    (c : Cylinder I) (lower : HandleLayer I.outgoing J.outgoing k q)
    (upper : HandleLayer J.outgoing C.outgoing (k+1) l)
    (bot : lower.old ∘ I.incoming.map = J.incoming.map)
    (base : upper.old ∘ J.incoming.map = C.incoming.map) :
    ∃ K : Collared C, ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < K.left.width ∧
      ∀ a (t : unitInterval) (s : Ico (0 : ℝ) K.left.width), t.val ≤ δ →
      s.val = r * t.val → upper.old (lower.old (c.j (a,t))) = K.left.j (a,s) := by
  obtain ⟨b,_,eb⟩ := cylinderCollar c
  obtain ⟨m,hm,em⟩ := carryCollar b lower.old bot (regularLayer lower)
  obtain ⟨u,hu,eu⟩ := carryCollar m upper.old base (regularLayer upper)
  obtain ⟨_,v,_⟩ := DCollar.disjoint C.incoming C.outgoing C.separate
  refine ⟨⟨u,v⟩,1,min 1 (u.width/2),one_pos,lt_min one_pos (half_pos u.pos),
    min_le_left ..,?_,?_⟩
  · rw [one_mul]
    exact lt_of_le_of_lt (min_le_right ..) (half_lt_self u.pos)
  intro a t s _ he
  let x : Ico (0:ℝ) m.width := ⟨s.val,s.property.1,s.property.2.trans_le hu⟩
  let y : Ico (0:ℝ) b.width := ⟨x.val,x.property.1,x.property.2.trans_le hm⟩
  rw [← eb a y t (show s.val = t.val by simpa using he),em a y x rfl]
  exact eu a x s rfl

/-- The geometric step left after removing the orientation, smooth normal
and collar constructions. Both directions use the very same level N. -/
structure PairedLayers (hd : 5 ≤ B.M.dim) (a : Fin n → Framing P.N 3 (B.M.dim-2)) where
  Z : HandleData.Closed.{0} B.M.dim
  C : Cobordism P.L Z
  upper : HandleLayer P.C.outgoing C.outgoing 3 (B.M.dim-2)
  base : upper.old ∘ P.C.incoming.map = C.incoming.map
  A : HandleData.Closed.{0} B.M.dim
  I : Cobordism Z A
  c : Cylinder I
  J : Cobordism Z P.N
  lowerR : HandleLayer I.outgoing J.outgoing (B.M.dim-2) (B.M.dim+1-(B.M.dim-2))
  upperR : HandleLayer J.outgoing C.incoming (B.M.dim-2+1) (B.M.dim-(B.M.dim-2))
  botR : lowerR.old ∘ I.incoming.map = J.incoming.map
  baseR : upperR.old ∘ J.incoming.map = C.outgoing.map
  common : ∀ x, upper.old (P.C.outgoing.map x) = upperR.old (J.outgoing.map x)
  hi : Fin n ≃ {m // m ∈ blocks upper}
  foot : ∀ i, (hi i).val.1 = a i
  loR : Fin n ≃ {m // m ∈ lowerR.marks}
  hiR : Fin n ≃ {m // m ∈ blocks upperR}
  wallA : ∀ i z, lowerR.outgoing.map ((a i).a z) =
    (loR i).val.2 (free (sphereCast (show 3 = B.M.dim+1-(B.M.dim-2) by omega) z.1,z.2))
  wallB : ∀ j z, (hiR j).val.1.a z =
    (P.back j).val.1.a (sphereCast (show B.M.dim-2+1 = B.M.dim+1-2 by omega) z.1,
      diskCast (show B.M.dim-(B.M.dim-2) = 2 by omega) z.2)

theorem assembled {P : LowerData B n} {hd : 5 ≤ B.M.dim}
    {a : Fin n → Framing P.N 3 (B.M.dim-2)} (Q : PairedLayers P hd a) :
    Nonempty (Glued P hd a) := by
  obtain ⟨D,b,f,hb,hf,inc,out⟩ := Orient.marked (P := P) (C := Q.C) hd Q.upper Q.base
  obtain ⟨K,hK⟩ := collars (C := Q.C) (J := P.C) (I := P.initial)
    P.cylinder P.P Q.upper P.lowerBase Q.base
  obtain ⟨V,hV⟩ := collars (C := DualData.turn Q.C) (J := Q.J) (I := Q.I)
    Q.c Q.lowerR Q.upperR Q.botR Q.baseR
  let U : TwoLayer (DualData.turn Q.C) (B.M.dim-2) :=
    ⟨V,Q.A,P.N,Q.I,Q.c,Q.J,Q.lowerR,Q.upperR,Q.botR,Q.baseR,hV⟩
  have sm : IsDiffeomorphism P.N.smooth P.M.presentation P.level.symm :=
    by
      obtain ⟨ha,g,hg,hl,hr⟩ := P.smoothLevel
      rw [show ⇑P.level.symm = g from funext fun x => P.level.injective
        ((P.level.apply_symm_apply x).trans (hr x).symm)]
      exact ⟨hg,P.level,ha,hr,hl⟩
  let E : BodyData P := ⟨D,Q.Z,Q.C,b,f,hb,hf,inc,out,K,Q.upper,Q.base,hK,U,
    P.level.symm,sm,fun x => Q.common (P.level x)⟩
  refine ⟨⟨E,Q.hi,Q.foot,Q.loR,Q.hiR,?_,?_⟩⟩
  · intro i z
    change Q.lowerR.outgoing.map (P.level (P.level.symm ((Q.hi i).val.1.a z))) = _
    rw [P.level.apply_symm_apply,Q.foot]
    exact Q.wallA i z
  · intro j z
    change P.P.outgoing.map (P.level (P.level.symm ((Q.hiR j).val.1.a z))) = _
    rw [P.level.apply_symm_apply,Q.wallB,P.exchange]

theorem attachOfLayers
    (build : ∀ {B : IncomingManifold} {n : ℕ} (P : LowerData B n)
      (hd : 5 ≤ B.M.dim) (a : Fin n → Framing P.N 3 (B.M.dim-2)),
      Pairwise (fun i j => Disjoint (range (a i).a) (range (a j).a)) →
      Nonempty (PairedLayers P hd a)) : PairedUpperSpec.statement := by
  apply attachOfGluing
  intro B n P hd a dis
  obtain ⟨Q⟩ := build P hd a dis
  exact assembled Q


namespace BatchPair
open LowerBatchPair DualData QuadraticTransport
variable {M : HandleData.Closed.{0} d} {x : Framing L k q}
  {a : Fin n → Framing L k q} {b : Fin n → Framing N q k}

/-- Transport through a replacement, allowing arbitrary dimensions
for the footprint being transported. -/
def pass {s t : ℕ} (R : Replacement x M) (v : Framing L s t)
    (h : Disjoint (range x.a) (range v.a)) : Framing M s t :=
  pushFraming v (oldOpen R).smooth (fun _ hv => Set.disjoint_right.mp h hv)

theorem passThrough {s t : ℕ} (R : Replacement x M) (v : Framing L s t)
    (h : Disjoint (range x.a) (range v.a)) (z) :
    Through R (v.a z) ((pass R v h).a z) :=
  ⟨⟨_,by rintro ⟨w,_,hw⟩; exact Set.disjoint_left.mp h ⟨w,hw⟩ (mem_range_self z)⟩,rfl,rfl⟩

theorem passApart {s t u r : ℕ} (R : Replacement x M) {v : Framing L s t}
    {w : Framing L u r} (hv : Disjoint (range x.a) (range v.a))
    (hw : Disjoint (range x.a) (range w.a))
    (h : Disjoint (range v.a) (range w.a)) :
    Disjoint (range (pass R v hv).a) (range (pass R w hw).a) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,rfl⟩ ⟨p,eq⟩
  obtain ⟨i,hi,ei⟩ := passThrough R v hv z
  obtain ⟨j,hj,ej⟩ := passThrough R w hw p
  have e := R.kept.injective (ej.trans (eq.trans ei.symm))
  exact Set.disjoint_left.mp h (mem_range_self z)
    ⟨p,hj.symm.trans ((congrArg Subtype.val e).trans hi)⟩

theorem avoidsInsert {s t : ℕ} (R : Replacement x M) (v : Framing L s t)
    (h : Disjoint (range x.a) (range v.a)) :
    Disjoint (range (exchanged R).a) (range (pass R v h).a) := by
  apply Set.disjoint_right.mpr
  rintro _ ⟨z,rfl⟩
  obtain ⟨i,hi,ei⟩ := passThrough R v h z
  rw [← ei]
  exact (offFoot R i).mpr (Set.disjoint_right.mp h ⟨z,hi.symm⟩)

theorem undo (R : Replacement x M) (S : Replacement (exchanged R) L)
    (e : Restores R S) (v : Framing L k q) (h : Disjoint (range x.a) (range v.a)) :
    carry S (pass R v h) (avoidsInsert R v h) = v := by
  have eq : (carry S (pass R v h) (avoidsInsert R v h)).a = v.a := by
    funext z
    obtain ⟨i,hi,ei⟩ := passThrough R v h z
    obtain ⟨j,hj,ej⟩ := passThrough S (pass R v h) (avoidsInsert R v h) z
    obtain ⟨h',eq⟩ := e.2 i
    exact ej.symm.trans ((congrArg S.keep (Subtype.ext (hj.trans ei.symm))).trans
      (eq.trans hi))
  generalize carry S (pass R v h) (avoidsInsert R v h) = w at eq ⊢
  cases v; cases w; congr

/-- A reverse presentation remembers how untouched walls lift from
its final level back to its initial cylinder. -/
def Exterior {C : Cobordism N L} (P : Presented C b a) : Prop :=
  ∀ v : Framing L q k, (∀ i, Disjoint (range v.a) (range (a i).a)) →
    ∃ w : Framing N q k, C.outgoing.map ∘ v.a = P.j ∘ P.I.outgoing.map ∘ w.a ∧
      ∀ i, Disjoint (range w.a) (range (b i).a)

def TracePair (a : Fin n → Framing L k q) : Prop :=
  ∃ (N : HandleData.Closed.{0} d) (C : Cobordism L N) (r : L.X → N.X → Prop)
    (b : Fin n → Framing N q k) (P : Presented (turn C) b a), Run C a r ∧ Exterior P

theorem descend {C : Cobordism N M} {b : Fin n → Framing N q k}
    (R : Replacement x M) (S : Replacement (exchanged R) L) (rest : Restores R S)
    (h : ∀ i, Disjoint (range x.a) (range (a i).a))
    (P : Presented C b (fun i => pass R (a i) (h i))) (ex : Exterior P)
    {v : Framing N q k} (ev : C.outgoing.map ∘ (exchanged R).a = P.j ∘ P.I.outgoing.map ∘ v.a)
    {D : Cobordism N L} (Q : Presented D (Fin.cons v b) (Fin.cons x a))
    (agree : ∀ r, Agrees P r → Agrees Q (nextRel r S)) : Exterior Q := by
  intro u hu
  have h0 : Disjoint (range x.a) (range u.a) := by simpa using (hu 0).symm
  obtain ⟨w,ew,dis⟩ := ex (pass R u h0) (fun i =>
    passApart R h0 (h i) (by simpa using hu i.succ))
  refine ⟨w,funext fun z => ?_,?_⟩
  · obtain ⟨y,hy,ey⟩ := passThrough R u h0 z
    obtain ⟨mem,eq⟩ := rest.2 y
    let r := fun a m => C.outgoing.map m = P.j (P.I.outgoing.map a)
    exact agree r (fun _ _ he => he) _ _ ⟨⟨_,mem⟩,
      (congrArg C.outgoing.map ey).trans (congrFun ew z),eq.trans hy⟩
  · intro i
    cases i using Fin.cases with
    | succ i => simpa using dis i
    | zero =>
      rw [Fin.cons_zero]
      apply Set.disjoint_left.mpr
      rintro _ ⟨z,rfl⟩ ⟨t,et⟩
      have e := (congrFun ev t).trans ((congrArg (P.j ∘ P.I.outgoing.map) et).trans
        (congrFun ew z).symm)
      exact Set.disjoint_left.mp (avoidsInsert R u h0) (mem_range_self t)
        ⟨z,(Subtype.val_injective.comp C.outgoing.embedding.2.1 e).symm⟩

theorem framingEq (v w : Framing L k q) (e : v.a = w.a) : v = w := by cases v; cases w; congr


theorem trivialPair (a : Fin 0 → Framing L k q) (z : Wall q k) : TracePair a := by
  obtain ⟨I,c,top⟩ := LowerBatchPair.initial L
  let b : Fin 0 → Framing L q k := Fin.elim0
  obtain ⟨v,P,h⟩ := (Run.start c top b).realize z
  have hv : v = a := funext fun i => i.elim0
  subst v
  let e := (Homeomorph.refl L.X).prodCongr unitInterval.symmHomeomorph
  let f := c.j ∘ e
  have first (x) : f (x,0) = I.outgoing.map x := by
    simpa [f,e] using top x
  have last (x) : f (x,1) = I.incoming.map x := by
    simpa [f,e] using c.base x
  have product : initialProduct L (turn I).W f := by
    refine ⟨⟨c.product.1.1.comp e.isOpenEmbedding,?_⟩,c.product.2.comp e.surjective⟩
    intro _ m s g y _
    exact (and_congr Iff.rfl (JointTopology.Surgery.TraceCharts.goodOneSub
      (f := fun t => (g t).2.val)).symm).trans (c.product.1.2 _ m s (e ∘ g) y rfl)
  let r : Cylinder (turn I) := ⟨f,product,first,congrArg range (funext last)⟩
  exact ⟨L,turn I,Eq,b,P,Run.start r last a,fun u _ =>
    ⟨u,funext (fun w => h _ _ rfl),fun i => i.elim0⟩⟩

theorem addFirst (x : Framing L k q) (a : Fin n → Framing L k q) (z : Wall q k)
    (h : ∀ i, Disjoint (range x.a) (range (a i).a))
    (dis : Pairwise fun i j => Disjoint (range (a i).a) (range (a j).a))
    (ih : ∀ {M : HandleData.Closed.{0} d} (c : Fin n → Framing M k q),
      Pairwise (fun i j => Disjoint (range (c i).a) (range (c j).a)) → TracePair c) :
    TracePair (Fin.cons x a) := by
  obtain ⟨M,D,col,I,K,c,u,S,T,tc,tu,es,et,_,rest⟩ := LowerBatchPair.paired x
  let a' := fun i => pass S.endMap (a i) (h i)
  obtain ⟨N,C,r,b,P,run,ex⟩ := ih a' (fun i j ne => passApart _ _ _ (dis ne))
  obtain ⟨v,ev,hv⟩ := ex (exchanged S.endMap) (fun i => avoidsInsert _ _ _)
  obtain ⟨l,_,_⟩ := DCollar.disjoint C.incoming C.outgoing C.separate
  obtain ⟨Z,J,_,_⟩ := joinAt D C col.right l
  obtain ⟨s,front,_⟩ := run.prepend c tc S es J a h (fun i => passThrough _ _ _)
  obtain ⟨Y,H,U,rep,bot⟩ := J.reverse.peel (V := K) T et
  obtain ⟨g,hg,eg,fix⟩ := H.absorb u tu
  let := C.compact
  obtain ⟨A,old,_,_,eq⟩ := changeSource (F := C.incoming) U g hg eg
  have base : A.glue.old ∘ (turn C).incoming.map = (turn Z).incoming.map := by
    rw [old,Function.comp_assoc,fix,bot]
  have back := P.append v z hv ev (fun i => avoidsInsert _ _ _) (D := turn Z) A base
  rw [eq.trans rep] at back
  have hx : exchanged T.endMap = x := by
    exact framingEq _ _ rest.1
  have ha : (fun i => carry T.endMap (a' i) (avoidsInsert S.endMap (a i) (h i))) = a :=
    funext fun i => undo _ _ rest _ _
  rw [hx,ha] at back
  obtain ⟨Q,ag⟩ := back
  exact ⟨N,Z,s,_,Q,front,descend _ _ rest h P ex ev Q ag⟩

theorem realize (z : Wall q k) (a : Fin n → Framing L k q)
    (dis : Pairwise fun i j => Disjoint (range (a i).a) (range (a j).a)) : TracePair a := by
  induction n generalizing L with
  | zero => exact trivialPair a z
  | succ n ih =>
    have h := addFirst (a 0) (Fin.tail a) z (fun i => dis (Ne.symm i.succ_ne_zero))
      (fun i j e => dis ((Fin.succ_injective _).ne e)) ih
    rwa [Fin.cons_self_tail] at h
end BatchPair

/-- Translate only the numerical labels of a batch. The level readout
is still at the cut, before any extension. -/
theorem cutLayer {m : ℕ} (h : m = q) {f ms} (batch : Batch F k q G f ms)
    (hd : k + q = d+1) (lo : Fin n ≃ {z // z ∈ ms})
    (a : Fin n → Framing N q k)
    (eq : ∀ i z, G.map ((a i).a z) = (lo i).val.2 (free z)) :
    ∃ (R : HandleLayer F G k m) (ix : Fin n ≃ {z // z ∈ R.marks}),
      R.old = f ∧ ∀ i z, R.outgoing.map ((a i).a z) =
        (ix i).val.2 (free (sphereCast h.symm z.1,z.2)) := by
  subst m
  exact ⟨⟨hd,Y,G,f,ms,batch,id,.skip⟩,lo,rfl,eq⟩

theorem reindexUpper {s t : ℕ} (hs : s = k) (ht : t = q) (R : HandleLayer F G k q)
    (ix : Fin n ≃ {z // z ∈ blocks R}) :
    ∃ (U : HandleLayer F G s t) (iy : Fin n ≃ {z // z ∈ blocks U}),
      U.old = R.old ∧ ∀ i z, (iy i).val.1.a z =
        (ix i).val.1.a (sphereCast hs z.1,diskCast ht z.2) := by
  subst s
  subst t
  exact ⟨R,ix,rfl,fun _ _ => rfl⟩

/-- Glue two one-layer bodies with fixed exterior markings. The level
equation is on their common embedded copy, not just on its homotopy class. -/
structure Seam {Z : HandleData.Closed.{0} B.M.dim} (J : Cobordism P.N Z)
    (a : Fin n → Framing P.N 3 (B.M.dim-2)) where
  C : Cobordism P.L Z
  U : HandleLayer P.C.outgoing C.outgoing 3 (B.M.dim-2)
  V : HandleLayer J.incoming C.incoming (B.M.dim+1-2) 2
  bottom : U.old ∘ P.C.incoming.map = C.incoming.map
  top : V.old ∘ J.outgoing.map = C.outgoing.map
  level : ∀ x, U.old (P.C.outgoing.map x) = V.old (J.incoming.map x)
  front : Fin n ≃ {z // z ∈ blocks U}
  back : Fin n ≃ {z // z ∈ blocks V}
  feet : ∀ i, (front i).val.1 = a i
  belts : ∀ j, (back j).val.1 = (P.back j).val.1

open LowerBatchPair DualData

theorem seamToLayers {P : LowerData B n} (hd : 5 ≤ B.M.dim)
    {Z : HandleData.Closed.{0} B.M.dim} {J : Cobordism P.N Z}
    {a : Fin n → Framing P.N 3 (B.M.dim-2)}
    {b : Fin n → Framing Z (B.M.dim-2) 3}
    (D : Presented (turn J) b a) (S : Seam P J a) :
    Nonempty (PairedLayers P hd a) := by
  obtain ⟨R,lo,old,eq⟩ := cutLayer (show B.M.dim+1-(B.M.dim-2) = 3 by omega)
    D.batch (by omega) D.labels a D.freeEq
  obtain ⟨V,ix,hV,he⟩ := reindexUpper
    (show B.M.dim-2+1 = B.M.dim+1-2 by omega)
    (show B.M.dim-(B.M.dim-2) = 2 by omega) S.V S.back
  refine ⟨⟨Z,S.C,S.U,S.bottom,Z,D.I,D.c,turn J,R,V,?_,?_,?_,
    S.front,S.feet,lo,ix,eq,?_⟩⟩
  · rw [old]; exact D.base
  · rw [hV]; exact S.top
  · rw [hV]; exact S.level
  · intro j z
    rw [he,S.belts]

theorem attachOfSeam
    (glue : ∀ {B : IncomingManifold} {n : ℕ} (P : LowerData B n),
      5 ≤ B.M.dim → ∀ {Z : HandleData.Closed.{0} B.M.dim}
        (J : Cobordism P.N Z) (a : Fin n → Framing P.N 3 (B.M.dim-2))
        {r : P.N.X → Z.X → Prop}, Run J a r → Nonempty (Seam P J a)) :
    PairedUpperSpec.statement := by
  apply attachOfLayers
  intro B n P hd a dis
  let z : Wall (B.M.dim-2) 3 :=
    (⟨EuclideanSpace.single ⟨0,by omega⟩ 1,by simp⟩,⟨0,by simp⟩)
  obtain ⟨Z,J,r,b,D,run,_⟩ := BatchPair.realize z a dis
  obtain ⟨S⟩ := glue P hd J a run
  exact seamToLayers hd D S


namespace Prefix
open private IndexGeometry.TOP08.LowerBatchPair.consLabels from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LowerBatchPair
open private JointTopology.LayerLift.diskCompact from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerLift

variable {A M : HandleData.Closed.{0} d} {I : Cobordism A L}
  {C : Cobordism A N} {D : Cobordism A M} {a : Fin n → Framing L k q}
  {r : L.X → N.X → Prop}

/-- Realize an ordered run on an arbitrary incoming body, tracking all
unchanged level coordinates as the later handles are attached. -/
structure Built (I : Cobordism A L) (C : Cobordism A N) (a : Fin n → Framing L k q)
    (r : L.X → N.X → Prop) where
  j : I.W.X → C.W.X
  ms : List (Mark L C.W k q)
  batch : Batch I.outgoing k q C.outgoing j ms
  base : j ∘ I.incoming.map = C.incoming.map
  labels : Fin n ≃ {m // m ∈ ms}
  foot : ∀ i, (labels i).val.1 = a i
  keep : ∀ x y, r x y → C.outgoing.map y = j (I.outgoing.map x)

theorem extend (B : Built I C a r) (w : Wall k q) (x : Framing L k q)
    (hx : ∀ i, Disjoint (range x.a) (range (a i).a))
    {y : Framing N k q} (hy : ∀ z, r (x.a z) (y.a z)) (S : Step C.outgoing D.outgoing y)
    (bot : S.glue.old ∘ C.incoming.map = D.incoming.map) :
    Nonempty (Built I D (Fin.cons x a) (nextRel r S.endMap)) := by
  let := C.compact
  let := JointTopology.LayerLift.diskCompact k
  let := JointTopology.LayerLift.diskCompact q
  have ap : ∀ m ∈ B.ms, Disjoint (range x.a) (range m.1.a) := by
    intro m hm
    obtain ⟨i,ei⟩ := B.labels.surjective ⟨m,hm⟩
    have eq := B.foot i
    rw [ei] at eq
    change m.1 = a i at eq
    rw [eq]
    exact hx i
  have tr : C.outgoing.map ∘ y.a = B.j ∘ I.outgoing.map ∘ x.a :=
    funext fun z => B.keep _ _ (hy z)
  let K := ⋃ m : {m // m ∈ B.ms}, range m.val.2
  let : Finite {m // m ∈ B.ms} := B.ms.finite_toSet
  have cp : IsCompact K := isCompact_iUnion fun m =>
    isCompact_range (batchMark B.batch _ m.property).1.continuous
  have miss : Disjoint K (range (C.outgoing.map ∘ y.a)) := by
    apply Set.disjoint_left.mpr
    intro z hz
    obtain ⟨m,p,rfl⟩ := mem_iUnion.mp hz
    rintro ⟨t,ht⟩
    exact blockMissesFoot B.batch _ m.property x (ap _ m.property) t p
      ((congrFun tr t).symm.trans ht)
  obtain ⟨T,_,rep,_,_,zone,away,fix,_⟩ := ReorderData.Mixed.smallMixed S K cp miss
  have loc : ∀ m ∈ B.ms, Disjoint (range (T.glue.old ∘ m.2)) T.glue.rounding.zone := by
    intro m hm
    apply away.mono
    · rintro _ ⟨p,rfl⟩
      exact ⟨_,mem_iUnion.mpr ⟨⟨m,hm⟩,mem_range_self p⟩,rfl⟩
    · exact image_subset_range _ _ |>.trans zone
  let push := fun m : Mark L C.W k q => (m.1,T.glue.old ∘ m.2)
  have inj : Function.Injective push := by
    intro s t e
    have first := congrArg Prod.fst e
    exact Prod.ext first
      (funext fun z => T.glue.oldEmb.injective (congrFun (congrArg Prod.snd e) z))
  have fresh (m) (hm : m ∈ B.ms) : (x,T.glue.block) ≠ push m := by
    intro e
    exact Set.disjoint_left.mp (ap _ hm) (mem_range_self w)
      ⟨w,congrArg (fun z : Framing L k q => z.a w) (congrArg Prod.fst e).symm⟩
  obtain ⟨ix,zero,succ⟩ := IndexGeometry.TOP08.LowerBatchPair.consLabels B.labels _ push inj fresh
  refine ⟨⟨_,_,.add B.batch x y T tr ap loc,?_,ix,?_,?_⟩⟩
  · rw [Function.comp_assoc,B.base,← bot]
    exact funext fun z => fix _ (C.incoming.incl z).property (separateEnds C z)
  · intro i
    cases i using Fin.cases with
    | zero => rw [zero,Fin.cons_zero]
    | succ j => rw [succ,Fin.cons_succ]; exact B.foot j
  · rintro z _ ⟨t,hz,rfl⟩
    rw [← rep,T.oldEnd,B.keep _ _ hz]
    rfl

theorem build {V : Cobordism L N} (R : Run V a r) (w : Wall k q) (J : Join I V C) :
    Nonempty (Built I C a r) := by
  induction R with
  | start c top a =>
    obtain ⟨f,hf,out,bot⟩ := J.absorb c top
    let e : Fin 0 ≃ {m // m ∈ ([] : List (Mark L C.W k q))} :=
      ⟨Fin.elim0,fun m => False.elim (by simpa using m.property),fun i => i.elim0,
        fun m => False.elim (by simpa using m.property)⟩
    refine ⟨⟨f,[],.start _ _ hf (congrArg range out.symm),bot,e,fun i => i.elim0,?_⟩⟩
    rintro z _ rfl
    exact (congrFun out z).symm
  | step prev x hx hy S base ih =>
    obtain ⟨_,K,T,eq,bot⟩ := J.peel S base
    obtain ⟨B⟩ := ih K
    rw [← eq]
    exact extend B w x hx hy T bot
  | reorder prev e ih =>
    obtain ⟨B⟩ := ih J
    exact ⟨⟨_,_,B.batch,B.base,e.trans B.labels,fun i => B.foot (e i),B.keep⟩⟩


theorem forward {P : LowerData B n} (hd : 5 ≤ B.M.dim)
    {Z : HandleData.Closed.{0} B.M.dim} {J : Cobordism P.N Z}
    {a : Fin n → Framing P.N 3 (B.M.dim-2)} {r : P.N.X → Z.X → Prop}
    (p : Run J a r) :
    ∃ (C : Cobordism P.L Z)
      (U : HandleLayer P.C.outgoing C.outgoing 3 (B.M.dim-2))
      (hi : Fin n ≃ {m // m ∈ blocks U}),
      U.old ∘ P.C.incoming.map = C.incoming.map ∧
      (∀ i, (hi i).val.1 = a i) ∧ Nonempty (Strip U) := by
  obtain ⟨l,_,_⟩ := DCollar.disjoint P.C.outgoing P.C.incoming P.C.separate.symm
  obtain ⟨v,_,_⟩ := DCollar.disjoint J.incoming J.outgoing J.separate
  obtain ⟨D,H,_,_⟩ := joinAt P.C J l v
  let w : Wall 3 (B.M.dim-2) := (⟨EuclideanSpace.single 0 1,by simp⟩,⟨0,by simp⟩)
  obtain ⟨A⟩ := build p w H
  obtain ⟨C,s,bot,top,fix⟩ := PairedLowerLinks.Stages.extend D
  let U := PairedLowerLinks.Stages.withStrip (C := D) (D := C) (I := P.C)
    (by omega) A.batch s bot top
  obtain ⟨order⟩ := PairedLowerLinks.orderExists U A.labels
  refine ⟨C,U,order.hi,?_,?_,⟨⟨s,rfl,bot,top⟩⟩⟩
  · change s.old ∘ (A.j ∘ P.C.incoming.map) = _
    rw [A.base,fix]
  · intro i
    rw [order.push]
    exact A.foot i

private theorem retop (C : Cobordism A N) (g : L.X → C.W.X)
    (eg : IsEmbedding g)
    (pg : ∀ z, matchesAt (charts L.smooth) (charts C.W.smooth) g z)
    (rg : range g = range C.outgoing.map) :
    ∃ H : Face C.W L, H.map = g ∧ Disjoint (range C.incoming.incl) (range H.incl) ∧
      range C.incoming.incl ∪ range H.incl = univ := by
  have ex (x) : g x ∈ range C.outgoing.map := rg ▸ mem_range_self x
  obtain ⟨H,e,s,t⟩ := ReorderData.Upper.completeFace C.incoming g eg (by
    intro x
    obtain ⟨y,hy⟩ := ex x
    rw [← hy]
    exact (C.outgoing.incl y).property) pg (by
    rintro x ⟨u,hu⟩
    exact separateEnds C u (hu.symm ▸ ex x)) (by
    intro z hz h
    rw [rg]
    have m : (⟨z,hz⟩ : JointTopology.boundary C.W.smooth) ∈
        range C.incoming.incl ∪ range C.outgoing.incl := C.cover.symm ▸ mem_univ _
    rcases m with ⟨u,e⟩|⟨u,e⟩
    · exact (h ⟨u,congrArg Subtype.val e⟩).elim
    · exact ⟨u,congrArg Subtype.val e⟩)
  exact ⟨H,e,s.symm,(union_comm _ _).trans t⟩

theorem absorbStart {K : Cobordism L L} (c : Cylinder K)
    (top : ∀ x, c.j (x,1) = K.outgoing.map x)
    {V : Cobordism L N} (J : Join I V C)
    {f : K.W.X → V.W.X} (hf : IsDiffeomorphism K.W.smooth V.W.smooth f)
    (hr : range V.outgoing.map = range (f ∘ K.outgoing.map))
    (base : f ∘ K.incoming.map = V.incoming.map) :
    ∃ g, IsDiffeomorphism I.W.smooth C.W.smooth g ∧
      g ∘ I.outgoing.map = J.j ∘ f ∘ K.outgoing.map ∧
      g ∘ I.incoming.map = C.incoming.map := by
  obtain ⟨⟨emb,pl⟩,sur⟩ := diffeoProduct (Y := K.W) (Z := V.W) hf
  let g := f ∘ K.outgoing.map
  have eg : IsEmbedding g := emb.isEmbedding.comp (faceEmbedding K.outgoing)
  have pg : ∀ z, matchesAt (charts L.smooth) (charts V.W.smooth) g z := by
    intro z m s p t ht
    exact (facePlots K.outgoing z m s p t ht).trans (pl _ m s _ t (congrArg K.outgoing.map ht))
  obtain ⟨H,e,u,v⟩ := retop V g eg pg hr.symm
  obtain ⟨G,h,r,s⟩ := retop C (J.j ∘ g) (J.emb.comp eg) (by
    intro z m s p t ht
    exact (pg z m s p t ht).trans (J.jp _ m s _ t (congrArg g ht))) (by
    rw [J.top,range_comp,range_comp J.j V.outgoing.map,hr])
  let V' : Cobordism L L := ⟨V.W,V.compact,V.incoming,H,u,v⟩
  let C' : Cobordism A L := ⟨C.W,C.compact,C.incoming,G,r,s⟩
  have eq : G.map = J.j ∘ H.map := by rw [h,e]
  let Q : Join I V' C' := ⟨J.i,J.j,J.left,J.right,J.ip,J.jp,J.bot,eq,J.meet,J.sur,
    J.l,J.r,J.seam,J.prod,J.neg,J.pos⟩
  have one (x) : (f ∘ c.j) (x,1) = H.map x := by rw [Function.comp_apply,top,e]; rfl
  let b : Cylinder V' := ⟨f ∘ c.j,⟨⟨emb.comp c.product.1.1,by
    intro z m a p t ht
    exact (c.product.1.2 z m a p t ht).trans (pl _ m a _ t (congrArg c.j ht))⟩,
    sur.comp c.product.2⟩,fun x => (congrArg f (c.base x)).trans (congrFun base x),
    congrArg range (funext one)⟩
  obtain ⟨j,hj,out,bot⟩ := Q.absorb b one
  exact ⟨j,hj,out.trans h,bot⟩


/-- Lift a batch along a join, allowing an arbitrary initial diffeomorphism
and an independently parametrized final face. -/
theorem buildBatch {K : Cobordism L L} (c : Cylinder K)
    (top : ∀ x, c.j (x,1) = K.outgoing.map x)
    (hd : k + q = d + 1) (w : Wall k q)
    {f : K.W.X → Y.X} {ms : List (Mark L Y k q)}
    (batch : Batch K.outgoing k q G f ms) :
    ∀ (cp : CompactSpace Y.X) (H : Face Y L)
      (sep : Disjoint (range H.incl) (range G.incl))
      (cov : range H.incl ∪ range G.incl = univ),
      f ∘ K.incoming.map = H.map →
      ∀ {D : Cobordism A N}, Join I ⟨Y,cp,H,G,sep,cov⟩ D →
      ∃ (n : ℕ) (ix : Fin n ≃ {m // m ∈ ms}),
        Nonempty (Built I D (fun i => (ix i).val.1)
          (fun x y => (∀ m ∈ ms, x ∉ range m.1.a) ∧ G.map y = f (K.outgoing.map x))) := by
  induction batch with
  | @start Y N G f hf hr =>
    intro cp H sep cov base D J
    obtain ⟨j,hj,out,bot⟩ := absorbStart c top J hf hr base
    let e (X : Body.{0} (d+1)) : Fin 0 ≃ {m // m ∈ ([] : List (Mark L X k q))} :=
      ⟨Fin.elim0,fun m => False.elim (by simpa using m.property),fun i => i.elim0,
        fun m => False.elim (by simpa using m.property)⟩
    refine ⟨0,e Y,⟨⟨j,[],.start _ _ hj ?_,bot,e D.W,fun i => i.elim0,?_⟩⟩⟩
    · rw [out,J.top,range_comp,range_comp J.j (f ∘ K.outgoing.map)]
      exact congrArg (Set.image J.j) hr
    · rintro x y ⟨_,hy⟩
      exact (congrFun J.top y).trans ((congrArg J.j hy).trans (congrFun out x).symm)
  | @add X M H g ms prev Y N G a b S tr apart loc ih =>
    intro cp R sep cov base D J
    let V : Cobordism L N := ⟨Y,cp,R,G,sep,cov⟩
    let U : HandleLayer K.outgoing H k q := ⟨hd,X,H,g,ms,prev,id,.skip⟩
    obtain ⟨E,e,dis,all⟩ := cutFace (C := K) (D := V) (f := g) (g := S.glue.old)
      (layerEnds U) (stepEnds S) base
    let := K.compact
    let T : Cobordism L M := ⟨X,batchCompact prev,E,H,dis,all⟩
    have bot : S.glue.old ∘ E.map = R.map := by rw [e]; exact base
    obtain ⟨Z,Q,F,eq,fix⟩ := J.peel (V := T) S bot
    obtain ⟨n,ix,⟨B⟩⟩ := ih T.compact E dis all e.symm Q
    obtain ⟨B'⟩ := extend B w a (fun i => apart _ (ix i).property) (y := b)
      (fun z => ⟨fun m hm => Set.disjoint_left.mp (apart m hm) (mem_range_self z),
        congrFun tr z⟩) F fix
    let push := fun m : Mark L X k q => (m.1,S.glue.old ∘ m.2)
    have inj : Function.Injective push := by
      intro s t h
      have first := congrArg Prod.fst h
      exact Prod.ext first
        (funext fun z => S.glue.oldEmb.injective (congrFun (congrArg Prod.snd h) z))
    have fresh (m) (hm : m ∈ ms) : (a,S.glue.block) ≠ push m := by
      intro h
      exact Set.disjoint_left.mp (apart _ hm) (mem_range_self w)
        ⟨w,congrArg (fun z : Framing L k q => z.a w) (congrArg Prod.fst h).symm⟩
    obtain ⟨iy,zero,succ⟩ := IndexGeometry.TOP08.LowerBatchPair.consLabels ix _ push inj fresh
    refine ⟨n+1,iy,⟨⟨_,_,B'.batch,B'.base,B'.labels,?_,?_⟩⟩⟩
    · intro i
      rw [B'.foot]
      cases i using Fin.cases with
      | zero => rw [zero,Fin.cons_zero]
      | succ j => rw [succ,Fin.cons_succ]
    · rintro x y ⟨off,h⟩
      have away (m) (hm : m ∈ ms) : x ∉ range m.1.a :=
        off (push m) (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))
      obtain ⟨z,hz⟩ := oldSurvives prev x (fun m hm h =>
        away m hm (image_subset_range _ _ h))
      have safe : z ∈ SurgeryData.complement b := by
        rintro ⟨t,_,ht⟩
        have he := (congrFun tr t).symm.trans ((congrArg H.map ht).trans hz)
        exact off _ List.mem_cons_self ⟨t,faceInj K.outgoing (batchInj prev he)⟩
      apply B'.keep
      rw [eq]
      refine ⟨⟨z,safe⟩,⟨away,hz⟩,faceInj G ?_⟩
      rw [S.oldEnd,h]
      exact congrArg S.glue.old hz


/-- Remove the final extension while retaining the prescribed labels and base. -/
theorem unpad {K : Cobordism L L} {V : Cobordism L N}
    (P : HandleLayer K.outgoing V.outgoing k q)
    (base : P.old ∘ K.incoming.map = V.incoming.map)
    (order : Fin n ≃ {m // m ∈ P.marks}) :
    Nonempty (Built K V (fun i => (order i).val.1) (fun _ _ => False)) := by
  let := K.compact
  let := batchCompact P.handles
  obtain ⟨g,hg,out,fix⟩ := JointTopology.Surgery.Strip.absorb
    JointTopology.Surgery.Strip.signedExistence P.extension
  obtain ⟨f,ms,b,rfl,rfl,_⟩ := retargetBatch P.handles hg out
  have bot : (g ∘ P.beforeStrip) ∘ K.incoming.map = V.incoming.map := by
    funext x
    have e := congrFun base x
    change P.afterStrip (P.beforeStrip (K.incoming.map x)) = V.incoming.map x at e
    exact (fix _ (e.symm ▸ (V.incoming.incl x).property)).trans e
  let push : Mark L P.cut k q → Mark L V.W k q := fun m => (m.1,g ∘ m.2)
  let lift : {m // m ∈ P.marks} → {m // m ∈ P.marks.map push} :=
    fun m => ⟨push m.val,List.mem_map.mpr ⟨m.val,m.property,rfl⟩⟩
  have bij : Function.Bijective lift := by
    constructor
    · intro x y h
      have e : push x.val = push y.val := congrArg Subtype.val h
      have first := congrArg Prod.fst e
      exact Subtype.ext (Prod.ext first (funext fun z =>
        (diffeoProduct (Y := P.cut) (Z := V.W) hg).1.1.injective
          (congrFun (congrArg Prod.snd e) z)))
    · intro x
      obtain ⟨m,hm,e⟩ := List.mem_map.mp x.property
      exact ⟨⟨m,hm⟩,Subtype.ext e⟩
  exact ⟨⟨_,_,b,bot,order.trans (Equiv.ofBijective lift bij),fun _ => rfl,fun _ _ h => h.elim⟩⟩

/-- Absorb the terminal extension of an arbitrary presentation before
lifting it. The absorption fixes the exterior marking. -/
theorem liftLayer {K : Cobordism L L} (c : Cylinder K)
    (top : ∀ x, c.j (x,1) = K.outgoing.map x)
    (w : Wall k q) {V : Cobordism L N} (J : Join I V C)
    (P : HandleLayer K.outgoing V.outgoing k q)
    (base : P.old ∘ K.incoming.map = V.incoming.map)
    (order : Fin n ≃ {m // m ∈ P.marks}) :
    Nonempty (Built I C (fun i => (order i).val.1) (fun _ _ => False)) := by
  obtain ⟨T⟩ := unpad (K := K) (V := V) P base order
  obtain ⟨l,ix,⟨B⟩⟩ := buildBatch (I := I) c top P.dim w T.batch V.compact V.incoming
    V.separate V.cover T.base J
  let u := T.labels
  refine ⟨⟨_,_,B.batch,B.base,(u.trans ix.symm).trans B.labels,?_,fun _ _ h => h.elim⟩⟩
  intro i
  change (B.labels (ix.symm (u i))).val.1 = _
  rw [B.foot,ix.apply_symm_apply]
  exact T.foot i


theorem finishLayer (B : Built I C a r) (hd : k + q = d+1) :
    ∃ (U : HandleLayer I.outgoing C.outgoing k q)
      (ix : Fin n ≃ {m // m ∈ blocks U}),
      U.old ∘ I.incoming.map = C.incoming.map ∧ (∀ i, (ix i).val.1 = a i) ∧
      (Nonempty N.X → Nonempty (Strip U)) := by
  by_cases h : Nonempty N.X
  · obtain ⟨y⟩ := h
    obtain ⟨s,bot,top,fix⟩ := PairedLowerLinks.Stages.padding C y
    let U := PairedLowerLinks.Stages.withStrip (C := C) (D := C) (I := I)
      hd B.batch s bot top
    obtain ⟨order⟩ := PairedLowerLinks.orderExists U B.labels
    refine ⟨U,order.hi,?_,?_,fun _ => ⟨⟨s,rfl,bot,top⟩⟩⟩
    · change s.old ∘ (B.j ∘ I.incoming.map) = _
      rw [B.base,fix]
    · intro i
      rw [order.push]
      exact B.foot i
  · let U : HandleLayer I.outgoing C.outgoing k q :=
      ⟨hd,C.W,C.outgoing,B.j,B.ms,B.batch,id,.skip⟩
    obtain ⟨order⟩ := PairedLowerLinks.orderExists U B.labels
    refine ⟨U,order.hi,B.base,?_,fun t => (h t).elim⟩
    intro i
    rw [order.push]
    exact B.foot i

/-- Both batches can be built on the same joined body with the specified
outer markings and labels. This does not identify the two interior levels. -/
theorem paired {P : LowerData B n} (hd : 5 ≤ B.M.dim)
    {Z : HandleData.Closed.{0} B.M.dim} {J : Cobordism P.N Z}
    {a : Fin n → Framing P.N 3 (B.M.dim-2)} {r : P.N.X → Z.X → Prop}
    (p : Run J a r) {D : Cobordism P.L Z} (H : Join P.C J D) :
    ∃ (U : HandleLayer P.C.outgoing D.outgoing 3 (B.M.dim-2))
      (V : HandleLayer J.incoming D.incoming (B.M.dim+1-2) 2)
      (front : Fin n ≃ {m // m ∈ blocks U})
      (back : Fin n ≃ {m // m ∈ blocks V}),
      U.old ∘ P.C.incoming.map = D.incoming.map ∧
      V.old ∘ J.outgoing.map = D.outgoing.map ∧
      (∀ i, (front i).val.1 = a i) ∧
      (∀ i, (back i).val.1 = (P.back i).val.1) ∧
      (Nonempty Z.X → Nonempty (Strip U)) ∧
      (Nonempty P.L.X → Nonempty (Strip V)) := by
  let w : Wall 3 (B.M.dim-2) := (⟨EuclideanSpace.single 0 1,by simp⟩,⟨0,by simp⟩)
  let z : Wall (B.M.dim+1-2) 2 :=
    (⟨EuclideanSpace.single ⟨0,by omega⟩ 1,by simp⟩,⟨0,by simp⟩)
  obtain ⟨X⟩ := build p w H
  obtain ⟨Y⟩ := liftLayer P.reverseCylinder P.reverseTop z H.reverse P.rev P.reverseBase P.back
  obtain ⟨U,front,bot,f,s⟩ := finishLayer X (by omega)
  obtain ⟨V,back,top,b,t⟩ := finishLayer Y P.rev.dim
  exact ⟨U,V,front,back,bot,top,f,b,s,t⟩

/-- One-sided relative version of lifting a batch. The outgoing end of the
old body must stay on the specified joint slice. -/
def RelativeLiftAt (n : ℕ) : Prop :=
  ∀ {d k q : ℕ} {A L N : HandleData.Closed.{0} d}
    {I : Cobordism A L} {K : Cobordism L L} {V : Cobordism L N} {C : Cobordism A N}
    {a : Fin n → Framing L k q},
    5 ≤ d → 2 ≤ k → 2 ≤ q → k + q = d+1 →
    ∀ (c : Cylinder K), (∀ x, c.j (x,1) = K.outgoing.map x) →
    Built K V a (fun _ _ => False) → ∀ J : Join I V C,
    ∃ (U : HandleLayer I.outgoing C.outgoing k q)
      (ix : Fin n ≃ {m // m ∈ blocks U}),
      U.old ∘ I.incoming.map = C.incoming.map ∧
      (∀ i, (ix i).val.1 = a i) ∧
      ∀ x, U.old (I.outgoing.map x) = J.i (I.outgoing.map x)

def RelativeLift : Prop := ∀ {n : ℕ}, RelativeLiftAt n

theorem seamOfRelativeLift (lift : RelativeLiftAt n) {B : IncomingManifold}
    (P : LowerData B n) (hd : 5 ≤ B.M.dim) {Z : HandleData.Closed.{0} B.M.dim}
    (J : Cobordism P.N Z) (a : Fin n → Framing P.N 3 (B.M.dim-2))
    {r : P.N.X → Z.X → Prop} (run : Run J a r) : Nonempty (Seam P J a) := by
  obtain ⟨l,_,_⟩ := DCollar.disjoint P.C.outgoing P.C.incoming P.C.separate.symm
  obtain ⟨v,_,_⟩ := DCollar.disjoint J.incoming J.outgoing J.separate
  obtain ⟨D,H,_,_⟩ := joinAt P.C J l v
  let w : Wall 3 (B.M.dim-2) := (⟨EuclideanSpace.single 0 1,by simp⟩,⟨0,by simp⟩)
  obtain ⟨b,T,_⟩ := run.realize w
  let X : Built T.I J a (fun _ _ => False) :=
    ⟨_,_,T.batch,T.base,T.labels,T.foot,fun _ _ h => h.elim⟩
  obtain ⟨Y⟩ := unpad (K := P.reverseInitial) (V := turn P.C) P.rev P.reverseBase P.back
  obtain ⟨U,i,bot,f,eu⟩ := lift hd (by omega) (by omega) (by omega) T.c T.top X H
  obtain ⟨V,j,top,g,ev⟩ := lift hd (by omega) (by omega) P.rev.dim
    P.reverseCylinder P.reverseTop Y H.reverse
  refine ⟨⟨D,U,V,bot,top,?_,i,j,f,g⟩⟩
  intro x
  exact (eu x).trans (((H.meet _ _).mpr ⟨x,rfl,rfl⟩).trans (ev x).symm)


theorem attachOfRelativeLift (lift : RelativeLift) : PairedUpperSpec.statement := by
  apply attachOfSeam
  intro B n P hd Z J a r run
  exact seamOfRelativeLift lift P hd J a run

/-- The initial cylinder itself supplies the extension. Use the final
parametrization on the entire strip, including its foot in the old body. -/
theorem initialStrip {K : Cobordism L L} (c : Cylinder K)
    (top : ∀ x, c.j (x,1) = K.outgoing.map x)
    {V : Cobordism L N} (J : Join I V C)
    {f : K.W.X → V.W.X} (hf : IsDiffeomorphism K.W.smooth V.W.smooth f)
    (hr : range V.outgoing.map = range (f ∘ K.outgoing.map))
    (base : f ∘ K.incoming.map = V.incoming.map) :
    ∃ (H : Face I.W N) (s : Layer I.W C.W N),
      (∀ x, (s.foot x).val = H.map x) ∧
      (∀ x, s.strip (x,1) = C.outgoing.map x) ∧ s.old = J.i ∧
      range H.map = range I.outgoing.map ∧
      ∀ x y, V.outgoing.map y = f (K.outgoing.map x) → H.map y = I.outgoing.map x := by
  obtain ⟨g,hg,sg,eg⟩ := startPatch (F := K.outgoing) (G := V.outgoing) hf hr
  let e := (Equiv.ofBijective g ⟨hg.1.injective,sg⟩).toHomeomorphOfContinuousOpen
    hg.1.continuous hg.1.isOpenMap
  have inv (y) : matchesAt (charts N.smooth) (charts L.smooth) e.symm y := by
    intro m a v t _
    have h := hg.2 _ m a (e.symm ∘ v) t rfl
    rw [show g ∘ (e.symm ∘ v) = v from funext fun z => e.apply_symm_apply _] at h
    exact h.symm
  obtain ⟨H,hH,_,_⟩ := retop I (I.outgoing.map ∘ e.symm)
    ((faceEmbedding I.outgoing).comp e.symm.isEmbedding)
    (fun y m a v t h => (inv y m a v t h).trans
      (facePlots I.outgoing _ m a _ t (congrArg e.symm h)))
    (by rw [range_comp,e.symm.surjective.range_eq,image_univ])
  let u := e.symm.prodCongr (Homeomorph.refl unitInterval)
  let p := f ∘ c.j ∘ u
  obtain ⟨⟨ef,pf⟩,sf⟩ := diffeoProduct (Y := K.W) (Z := V.W) hf
  have ep : IsEmbedding p := ef.isEmbedding.comp (c.product.1.1.isEmbedding.comp u.isEmbedding)
  have sp : Function.Surjective p := sf.comp (c.product.2.comp u.surjective)
  have zero (y) : p (y,0) = V.incoming.map (e.symm y) :=
    (congrArg f (c.base _)).trans (congrFun base _)
  have one (y) : p (y,1) = V.outgoing.map y := by
    exact (congrArg f (top (e.symm y))).trans ((congrFun eg _).symm.trans
      (congrArg V.outgoing.map (e.apply_symm_apply y)))
  have bottom (y) : J.j (p (y,0)) = J.i (H.map y) :=
    ((J.meet _ _).mpr ⟨e.symm y,(congrFun hH y).symm,(zero y).symm⟩).symm
  have endEq (y) : J.j (p (y,1)) = C.outgoing.map y :=
    (congrArg J.j (one y)).trans (congrFun J.top y).symm
  let := N.closed.1
  refine ⟨H,⟨J.i,H.incl,H.components,(C3_1.faceParam H).embedding,J.left,J.j ∘ p,
    J.emb.comp ep,?_,bottom,?_,?_,?_⟩,fun _ => rfl,endEq,rfl,?_,?_⟩
  · intro z m a v t h
    have h₁ := and_congr (inv _ m a (Prod.fst ∘ v) t rfl)
      (Iff.rfl (a := ambient (Subtype.val : unitInterval → ℝ) a (Prod.snd ∘ v) t))
    exact h₁.trans ((c.product.1.2 _ m a (u ∘ v) t rfl).trans
      ((pf _ m a (c.j ∘ u ∘ v) t rfl).trans (J.jp _ m a (p ∘ v) t rfl)))
  · rintro ⟨y,t⟩
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨z,_,hz⟩ := (J.meet _ _).mp h
      obtain ⟨w,rfl⟩ := e.symm.surjective z
      exact congrArg Prod.snd (ep.injective (hz.symm.trans (zero w).symm))
    · intro h
      change t = 0 at h
      subst t
      exact ⟨_,(bottom y).symm⟩
  · rw [range_comp,sp.range_eq,image_univ]
    apply eq_univ_of_forall
    intro x
    obtain ⟨v,rfl⟩ := J.sur x
    cases v with
    | inl y => exact Or.inr (mem_range_self y)
    | inr y => exact Or.inl (mem_range_self y)
  · intro z
    constructor
    · intro h
      have off : J.j (p z) ∉ range C.incoming.map := by
        rw [J.bot]
        rintro ⟨a,ha⟩
        obtain ⟨x,hx,_⟩ := (J.meet _ _).mp ha
        exact separateEnds I a ⟨x,hx⟩
      have hh := Set.ext_iff.mp (C3_1.unused (C3_1.swap C)) (J.j (p z))
      obtain ⟨y,hy⟩ := hh.mp ⟨h,off⟩
      exact congrArg Prod.snd (ep.injective (J.emb.injective (hy.symm.trans (endEq y).symm)))
    · rcases z with ⟨y,t⟩
      change t = 1 → _
      rintro rfl
      rw [Function.comp_apply,endEq]
      exact (C.outgoing.incl y).property
  · rw [hH,range_comp,e.symm.surjective.range_eq,image_univ]
  · intro x y h
    have eq : y = e x := faceInj V.outgoing (h.trans (congrFun eg x).symm)
    rw [hH,eq,Function.comp_apply,e.symm_apply_apply]


/-- One elementary interchange. The protected compact set is in the
pre-strip body and avoids the attaching region. The preceding joint
body can be chosen before the strip is specified. -/
def Slide : Prop :=
  ∀ {d k q : ℕ} {A L M N : HandleData.Closed.{0} d}
    {I : Cobordism A L} {V : Cobordism L M} {D : Cobordism L N}
    {C : Cobordism A N} {b : Framing M k q},
    5 ≤ d → 2 ≤ k → 2 ≤ q →
    ∀ (S : Step V.outgoing D.outgoing b),
    S.glue.old ∘ V.incoming.map = D.incoming.map → ∀ Q : Join I D C,
    ∃ (Z : Cobordism A M) (J : Join I V Z),
    ∀ {X : Body.{0} (d+1)} [CompactSpace X.X] (H : Face X M) (s : Layer X Z.W M),
    (∀ x, (s.foot x).val = H.map x) → (∀ x, s.strip (x,1) = Z.outgoing.map x) →
    range J.i ⊆ range s.old →
    ∀ B : Set X.X, IsCompact B → Disjoint B (range (H.map ∘ b.a)) →
    ∃ (Y : Body.{0} (d+1)) (G : Face Y N) (T : Step H G b) (t : Layer Y C.W N),
      T.endMap = S.endMap ∧ Disjoint (T.glue.old '' B) T.glue.rounding.zone ∧
      (∀ x, (t.foot x).val = G.map x) ∧ (∀ x, t.strip (x,1) = C.outgoing.map x) ∧
      ∀ u v, s.old u = J.i v → t.old (T.glue.old u) = Q.i v

/-- Choose the preceding join before the strip. Its entire left summand
is compact and stays outside the rounding chart of the lifted step. -/
theorem slide : Slide := by
  intro d k q A L M N I V D C b hd hk hq S base Q
  obtain ⟨Z,J,R,ends,left,clean,off⟩ :=
    PairedRelativePeel.peelJoin (V := V) S base Q
  have old : R.glue.old ∘ J.i = Q.i := funext left
  have bot : R.glue.old ∘ Z.incoming.map = C.incoming.map := by
    rw [J.bot, ← Function.comp_assoc, old, Q.bot]
  let := I.compact
  have compact : IsCompact (range J.i) :=
    isCompact_range (show Continuous J.i from J.reverse.emb.continuous)
  have away : Disjoint (R.glue.old '' range J.i) (range R.glue.rounding.chart) := by
    rw [← range_comp, old]
    exact clean
  refine ⟨Z,J,?_⟩
  intro X _ H s foot top cover B cp miss
  obtain ⟨Y,G,T,t,eq,dis,zero,one,fixed⟩ :=
    PairedStripInterchange.interchange (Z := Z) (C := C) hd hk hq R bot
      (range J.i) compact off away H s foot top cover B cp miss
  refine ⟨Y,G,T,t,eq.trans ends,dis,zero,one,?_⟩
  intro u v h
  exact (fixed u ⟨v,h.symm⟩).trans ((congrArg R.glue.old h).trans (left v))

theorem relativeBatch {K : Cobordism L L} (c : Cylinder K)
    (top : ∀ x, c.j (x,1) = K.outgoing.map x)
    (dim : 5 ≤ d) (hk : 2 ≤ k) (hq : 2 ≤ q) (hd : k + q = d + 1)
    {f : K.W.X → Y.X} {ms : List (Mark L Y k q)}
    (batch : Batch K.outgoing k q G f ms) :
    (ms ≠ [] → Slide) → ∀ (cp : CompactSpace Y.X) (H : Face Y L)
      (sep : Disjoint (range H.incl) (range G.incl))
      (cov : range H.incl ∪ range G.incl = univ),
      f ∘ K.incoming.map = H.map →
      ∀ {D : Cobordism A N} (J : Join I ⟨Y,cp,H,G,sep,cov⟩ D),
      ∃ U : HandleLayer I.outgoing D.outgoing k q,
        Nonempty (Strip U) ∧ U.old = J.i ∧ U.marks.map Prod.fst = ms.map Prod.fst ∧
        ∀ x y, (∀ m ∈ ms, x ∉ range m.1.a) → G.map y = f (K.outgoing.map x) →
          U.outgoing.map y = U.beforeStrip (I.outgoing.map x) := by
  induction batch with
  | @start Y N G f hf hr =>
    intro _ cp H sep cov base D J
    obtain ⟨R,s,bot,one,old,ran,eq⟩ := initialStrip c top J hf hr base
    let U : HandleLayer I.outgoing D.outgoing k q :=
      ⟨hd,I.W,R,id,[],.start R id (identityDiffeo _) ran,s.old,.strip _ s bot one⟩
    exact ⟨U,⟨⟨s,rfl,bot,one⟩⟩,old,rfl,fun x y _ => eq x y⟩
  | @add X M H g ms prev Y N G a b S tr apart loc ih =>
    intro slides cp R sep cov base D J
    have slide : Slide := slides (by simp)
    let V : Cobordism L N := ⟨Y,cp,R,G,sep,cov⟩
    let P : HandleLayer K.outgoing H k q := ⟨hd,X,H,g,ms,prev,id,.skip⟩
    obtain ⟨E,e,dis,all⟩ := cutFace (C := K) (D := V) (f := g) (g := S.glue.old)
      (layerEnds P) (stepEnds S) base
    let := K.compact
    let T : Cobordism L M := ⟨X,batchCompact prev,E,H,dis,all⟩
    have bot : S.glue.old ∘ E.map = R.map := by rw [e]; exact base
    obtain ⟨Z,Q,move⟩ := slide (V := T) (D := V) dim hk hq S bot J
    obtain ⟨U,⟨s⟩,old,marks,keep⟩ := ih (fun _ => slide) T.compact E dis all e.symm Q
    have ap (m) (hm : m ∈ U.marks) : Disjoint (range a.a) (range m.1.a) := by
      have h : m.1 ∈ U.marks.map Prod.fst := List.mem_map.mpr ⟨m,hm,rfl⟩
      rw [marks] at h
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
      rw [← eq]
      exact apart z hz
    have carry : U.outgoing.map ∘ b.a = U.beforeStrip ∘ I.outgoing.map ∘ a.a :=
      funext fun z => keep _ _ (fun m hm => Set.disjoint_left.mp (apart m hm)
        (mem_range_self z)) (congrFun tr z)
    let := I.compact
    let := batchCompact U.handles
    let := JointTopology.LayerLift.diskCompact k
    let := JointTopology.LayerLift.diskCompact q
    let B := ⋃ m : {m // m ∈ U.marks}, range m.val.2
    let : Finite {m // m ∈ U.marks} := U.marks.finite_toSet
    have cb : IsCompact B := isCompact_iUnion fun m =>
      isCompact_range (batchMark U.handles _ m.property).1.continuous
    have miss : Disjoint B (range (U.outgoing.map ∘ b.a)) := by
      apply Set.disjoint_left.mpr
      intro z hz
      obtain ⟨m,p,rfl⟩ := mem_iUnion.mp hz
      rintro ⟨t,ht⟩
      exact blockMissesFoot U.handles _ m.property a (ap _ m.property) t p
        ((congrFun carry t).symm.trans ht)
    have joint (v) : s.layer.old (U.beforeStrip v) = Q.i v := by
      rw [s.old]; exact congrFun old v
    obtain ⟨Y',G',F,t,eq,away,foot,one,fixed⟩ := move U.outgoing s.layer s.foot s.top
      (by rintro _ ⟨x,rfl⟩; exact ⟨_,joint x⟩) B cb miss
    have clean (m) (hm : m ∈ U.marks) :
        Disjoint (range (F.glue.old ∘ m.2)) F.glue.rounding.zone := by
      apply away.mono_left
      rintro _ ⟨p,rfl⟩
      exact ⟨_,mem_iUnion.mpr ⟨⟨m,hm⟩,mem_range_self p⟩,rfl⟩
    let W : HandleLayer I.outgoing D.outgoing k q :=
      ⟨hd,Y',G',_,_,.add U.handles a b F carry ap clean,t.old,.strip _ t foot one⟩
    refine ⟨W,⟨⟨t,rfl,foot,one⟩⟩,funext fun v => fixed _ _ (joint v),?_,?_⟩
    · simp only [W,List.map_cons,List.map_map,Function.comp_def]
      exact congrArg (List.cons a) marks
    · intro x y off h
      have prevOff (m) (hm : m ∈ ms) : x ∉ range m.1.a :=
        off (m.1,S.glue.old ∘ m.2) (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))
      obtain ⟨z,hz⟩ := oldSurvives prev x (fun m hm h =>
        prevOff m hm (image_subset_range _ _ h))
      have safe : z ∈ SurgeryData.complement b := by
        rintro ⟨u,_,hu⟩
        have he := (congrFun tr u).symm.trans ((congrArg H.map hu).trans hz)
        exact off _ List.mem_cons_self ⟨u,faceInj K.outgoing (batchInj prev he)⟩
      have ey : F.endMap.keep ⟨z,safe⟩ = y := by
        apply faceInj G
        rw [eq,S.oldEnd,h]
        exact congrArg S.glue.old hz
      rw [← ey]
      exact (F.oldEnd _).trans (congrArg F.glue.old (keep x z prevOff hz))


private theorem footEquiv {f : W.X → Y.X} {ms : List (Mark L Y k q)}
    (b : Batch F k q G f ms) (w : Wall k q)
    {as : List (Framing L k q)} (e : ms.map Prod.fst = as) :
    ∃ r : {m // m ∈ ms} ≃ {a // a ∈ as}, ∀ m, (r m).val = m.val.1 := by
  subst as
  let r : {m // m ∈ ms} → {a // a ∈ ms.map Prod.fst} :=
    fun m => ⟨m.val.1,List.mem_map.mpr ⟨_,m.property,rfl⟩⟩
  have bij : Function.Bijective r := by
    constructor
    · intro x y h
      have he : x.val.1 = y.val.1 := congrArg Subtype.val h
      apply Subtype.ext
      by_contra ne
      let : Std.Symm (fun u v : Mark L Y k q =>
          Disjoint (range u.2) (range v.2)) := ⟨fun _ _ h => h.symm⟩
      have dis := (blocksApart b).forall x.property y.property ne
      apply Set.disjoint_left.mp dis (mem_range_self (wall w))
      refine ⟨wall w,?_⟩
      rw [(batchMark b _ y.property).2,(batchMark b _ x.property).2,he]
    · intro x
      obtain ⟨m,hm,h⟩ := List.mem_map.mp x.property
      exact ⟨⟨m,hm⟩,Subtype.ext h⟩
  exact ⟨Equiv.ofBijective r bij,fun _ => rfl⟩

theorem liftAt (slide : 0 < n → Slide) : RelativeLiftAt n := by
  intro d k q A L N I K V C a dim hk hq hd c top B J
  have useSlide (h : B.ms ≠ []) : Slide := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
    exact slide (Fin.pos (B.labels.symm ⟨x,hx⟩))
  obtain ⟨U,_,old,marks,_⟩ := relativeBatch (I := I) c top dim hk hq hd B.batch useSlide
    V.compact V.incoming V.separate V.cover B.base J
  let w : Wall k q := (⟨EuclideanSpace.single ⟨0,by omega⟩ 1,by simp⟩,⟨0,by simp⟩)
  obtain ⟨u,hu⟩ := footEquiv U.handles w marks
  obtain ⟨v,hv⟩ := footEquiv B.batch w rfl
  let ix := (B.labels.trans v).trans u.symm
  obtain ⟨o⟩ := PairedLowerLinks.orderExists U ix
  refine ⟨U,o.hi,by rw [old,J.bot],?_,fun x => congrFun old _⟩
  intro i
  rw [o.push]
  change (ix i).val.1 = a i
  rw [← hu]
  change (u (u.symm (v (B.labels i)))).val = _
  rw [u.apply_symm_apply,hv,B.foot]

theorem relativeOfSlide (slide : Slide) : RelativeLift := by
  intro n
  exact liftAt (fun _ => slide)

theorem attachOfSlide (slide : Slide) : PairedUpperSpec.statement :=
  attachOfRelativeLift (relativeOfSlide slide)

theorem attachEmpty {B : IncomingManifold} (P : LowerData B 0) (hd : 5 ≤ B.M.dim)
    (b : Fin 0 → Surgery.Datum P.M 2 (B.M.dim-3))
    (hb : Pairwise fun i j => Disjoint (range (b i).a) (range (b j).a)) :
    Nonempty (Data P hd b) := by
  refine attachFor P hd ?_ b hb
  intro a dis
  let z : Wall (B.M.dim-2) 3 :=
    (⟨EuclideanSpace.single ⟨0,by omega⟩ 1,by simp⟩,⟨0,by simp⟩)
  obtain ⟨Z,J,r,u,D,run,_⟩ := BatchPair.realize z a dis
  obtain ⟨S⟩ := seamOfRelativeLift (liftAt (fun h => (Nat.lt_irrefl 0 h).elim)) P hd J a run
  obtain ⟨Q⟩ := seamToLayers hd D S
  exact assembled Q

end Prefix

/-- Attach the upper family and give both marked presentations on the
same cobordism with their attaching spheres and belts identified. -/
theorem attach : PairedUpperSpec.statement :=
  Prefix.attachOfSlide Prefix.slide

end IndexGeometry.TOP08.PairedUpperGlue
