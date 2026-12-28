import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_2
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.Transitions
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open Frames FrameEquivalence Geo0702.PrincipalGluing
open private point_transition point_act continuous_point from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
universe u
variable {X G P Q I J L : Type u} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [TopologicalSpace P] [TopologicalSpace Q] {U : Cover I X} {V : Cover J X}
  {B : PrincipalBundle G X P} {F : PrincipalBundle G X Q} {C : Cocycle U G}

lemma fromCharts (A : Charts U B) (h : A.Realizes C) :
    ∃ S : Sections U B, Presents S C := by
  refine ⟨⟨fun i => ⟨fun x => A.point i x 1,
    (continuous_point A i).comp (continuous_id.prodMk continuous_const)⟩,
    fun i x => A.proj_point i x 1⟩,?_⟩
  intro i j x hi hj
  change A.point j _ 1 = B.action.act (A.point i _ 1) _
  rw [point_transition A C h i j x hi hj, point_act, one_mul, mul_one]

lemma cancelAct (B : PrincipalBundle G X P) (p : P) {g h : G}
    (e : B.action.act p g = B.action.act p h) : g = h :=
  (API.uniqueAction B p _ (B.proj_act p h).symm).unique e rfl

def shifted (S : Sections U B) (a : Gauge U G) : Sections U B where
  s i := ⟨fun x => B.action.act (S.s i x) (a i x),
    B.continuous_action.comp ((S.s i).continuous.prodMk (a i).continuous)⟩
  proj i x := (B.proj_act _ _).trans (S.proj i x)

lemma shiftLaw {S : Sections U B} (h : Presents S C) (a : Gauge U G)
    (D : Cocycle U G) : Presents (shifted S a) D ↔ Change C D a := by
  have eqn (i j : I) (x : X) (hi : x ∈ U.U i) (hj : x ∈ U.U j) :
      (shifted S a).s j ⟨x,hj⟩ = B.action.act ((shifted S a).s i ⟨x,hi⟩)
        ((a i ⟨x,hi⟩)⁻¹ * C.g i j ⟨x,hi,hj⟩ * a j ⟨x,hj⟩) := by
    change B.action.act (S.s j _) _ = B.action.act (B.action.act (S.s i _) _) _
    rw [h i j x hi hj,B.action.act_mul,B.action.act_mul,← mul_assoc,mul_inv_cancel_left]
  constructor
  · intro k i j x hi hj
    exact cancelAct B _ ((k i j x hi hj).symm.trans (eqn i j x hi hj))
  · intro k i j x hi hj
    rw [k i j x hi hj]
    exact eqn i j x hi hj

lemma cocycleOfSections (S : Sections U B) : ∃ D : Cocycle U G, Presents S D := by
  have pair (i j : I) : ∃ g : C(↥(U.U i ∩ U.U j),G), ∀ x,
      B.action.act (S.s i ⟨x.val,x.property.1⟩) (g x) = S.s j ⟨x.val,x.property.2⟩ :=
    Associated.division B _ _
      ((S.s i).continuous.comp (continuous_subtype_val.subtype_mk _))
      ((S.s j).continuous.comp (continuous_subtype_val.subtype_mk _))
      (fun x => (S.proj i _).trans (S.proj j ⟨x.val,x.property.2⟩).symm)
  choose g hg using pair
  refine ⟨⟨fun i j => g i j,?_,?_,fun i j => (g i j).continuous⟩,
    fun i j x hi hj => (hg i j ⟨x,hi,hj⟩).symm⟩
  · intro i x hi
    exact cancelAct B _ ((hg i i ⟨x,hi,hi⟩).trans (B.action.act_one _).symm)
  · intro i j k x hi hj hk
    apply cancelAct B (S.s i ⟨x,hi⟩)
    rw [← B.action.act_mul,hg i j ⟨x,hi,hj⟩,hg j k ⟨x,hj,hk⟩,hg i k ⟨x,hi,hk⟩]

def cut {W : Cover L X} (r : Refinement W U) (S : Sections U B) : Sections W B where
  s i := ⟨fun x => S.s (r.idx i) ⟨x.val,r.sub i x.property⟩,
    (S.s _).continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  proj _ _ := S.proj _ _

lemma cutLaw {W : Cover L X} (r : Refinement W U) {S : Sections U B}
    (h : Presents S C) : Presents (cut r S) (restrict r C) :=
  fun i j x hi hj => h _ _ x (r.sub i hi) (r.sub j hj)

lemma compareSections {S : Sections U B} {T : Sections U F} {D : Cocycle U G}
    (h : Presents S C) (k : Presents T D) (e : PrincipalIso B F) :
    ∃ a : Gauge U G, Change C D a := by
  let R : Sections U F :=
    ⟨fun i => ⟨fun x => e.toHomeomorph (S.s i x),
      e.toHomeomorph.continuous.comp (S.s i).continuous⟩,
      fun i x => (e.over_base _).trans (S.proj i x)⟩
  have hr : Presents R C := by
    intro i j x hi hj
    exact (congrArg e.toHomeomorph (h i j x hi hj)).trans (e.equivariant _ _)
  choose a ha using fun i => Associated.division F (R.s i) (T.s i)
    (R.s i).continuous (T.s i).continuous (fun x => (R.proj i x).trans (T.proj i x).symm)
  refine ⟨a,(shiftLaw hr a D).mp ?_⟩
  intro i j x hi hj
  change F.action.act (R.s j _) _ = F.action.act (F.action.act (R.s i _) _) _
  rw [ha,ha]
  exact k i j x hi hj

lemma glueIso {S : Sections U B} {T : Sections U F}
    (h : Presents S C) (k : Presents T C) : Nonempty (PrincipalIso B F) := by
  choose idx mem using U.covers
  let s (p : P) := S.s (idx (B.proj p)) ⟨B.proj p,mem _⟩
  choose g hg using fun p : P => (API.uniqueAction B (s p) p (S.proj _ _)).exists
  let f (p : P) := F.action.act (T.s (idx (B.proj p)) ⟨B.proj p,mem _⟩) (g p)
  have over (p : P) : F.proj (f p) = B.proj p :=
    (F.proj_act _ _).trans (T.proj _ _)
  have localEq (p : P) (i : I) (hi : B.proj p ∈ U.U i) (v : G)
      (hv : B.action.act (S.s i ⟨B.proj p,hi⟩) v = p) :
      f p = F.action.act (T.s i ⟨B.proj p,hi⟩) v := by
    let j := idx (B.proj p)
    have hv' := hg p
    unfold s at hv'
    rw [h i j _ hi (mem _),B.action.act_mul] at hv'
    unfold f
    rw [k i j _ hi (mem _),F.action.act_mul,cancelAct B _ (hv'.trans hv.symm)]
  have cont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨i,hi⟩ := U.covers (B.proj p)
    let A := B.proj ⁻¹' U.U i
    let y : A → U.U i := fun z => ⟨B.proj z.val,z.property⟩
    have cy : Continuous y := (B.continuous_proj.comp continuous_subtype_val).subtype_mk _
    obtain ⟨v,hv⟩ := Associated.division B (fun z => S.s i (y z)) Subtype.val
      ((S.s i).continuous.comp cy) continuous_subtype_val (fun z => S.proj i (y z))
    have hc : ContinuousOn f A := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact (F.continuous_action.comp (((T.s i).continuous.comp cy).prodMk v.continuous)).congr
        fun z => (localEq z.val i z.property (v z) (hv z)).symm
    exact (hc p hi).continuousAt (((U.isOpen_U i).preimage B.continuous_proj).mem_nhds hi)
  have equiv (p : P) (v : G) : f (B.action.act p v) = F.action.act (f p) v := by
    let i := idx (B.proj p)
    have hi : B.proj (B.action.act p v) ∈ U.U i := by rw [B.proj_act]; exact mem _
    have hx : (⟨B.proj (B.action.act p v),hi⟩ : U.U i) = ⟨B.proj p,mem _⟩ :=
      Subtype.ext (B.proj_act _ _)
    rw [localEq _ i hi (g p * v) (by
      rw [hx,← B.action.act_mul]
      exact congrArg (fun q => B.action.act q v) (hg p)),hx]
    exact (F.action.act_mul _ _ _).symm
  obtain ⟨e,_⟩ := Associated.iso B F ⟨⟨f,cont⟩,over,equiv⟩
  exact ⟨e⟩

lemma classification {S : Sections U B} {T : Sections V F} {D : Cocycle V G}
    (h : Presents S C) (k : Presents T D) :
    Nonempty (PrincipalIso B F) ↔ Related C D := by
  constructor
  · rintro ⟨e⟩
    let W : Cover (I × J) X :=
      ⟨fun z => U.U z.1 ∩ V.U z.2,fun z => (U.isOpen_U _).inter (V.isOpen_U _),
        fun x => by
          obtain ⟨i,hi⟩ := U.covers x
          obtain ⟨j,hj⟩ := V.covers x
          exact ⟨(i,j),hi,hj⟩⟩
    let r : Refinement W U := ⟨Prod.fst,fun _ _ hx => hx.1⟩
    let t : Refinement W V := ⟨Prod.snd,fun _ _ hx => hx.2⟩
    exact ⟨_,W,r,t,compareSections (cutLaw r h) (cutLaw t k) e⟩
  · rintro ⟨L,W,r,t,a,ha⟩
    exact glueIso ((shiftLaw (cutLaw r h) a _).mpr ha) (cutLaw t k)

theorem principal : principalStatement.{u} := by
  intro X G _ _ _ _
  refine ⟨?_,?_,?_,?_⟩
  · intro I U C
    obtain ⟨P,t,B,A,h,_⟩ := topologicalGluing C
    let := t
    exact ⟨⟨P,B⟩,fromCharts A h⟩
  · intro A
    let B := A.bundle
    let U : Cover B.charts X :=
      ⟨fun i => i.val.baseSet,fun i => i.val.isOpen_baseSet,fun x => by
        obtain ⟨c,h,hx⟩ := B.covers x
        exact ⟨⟨c,h⟩,hx⟩⟩
    let H : Charts U B := ⟨Subtype.val,fun i => i.property,fun _ => rfl⟩
    obtain ⟨C,h⟩ := arbitraryPresentation H
    exact ⟨_,U,C,fromCharts H h⟩
  · intro I U A S C h a
    obtain ⟨D,k⟩ := cocycleOfSections (shifted S a)
    exact ⟨_,D,fun _ _ => rfl,k,(shiftLaw h a D).mp k⟩
  · intro I J U V C D A F S T h k
    exact classification h k

theorem vector : vectorStatement := by
  intro K _ X _
  refine ⟨?_,?_,?_⟩
  · intro n I U C
    let := model_group (generalModel K n)
    obtain ⟨A,S,h⟩ := (principal (X := X) (G := GeneralLinear K n)).1 C
    obtain ⟨E,m,hm,⟨l⟩⟩ := ((frameEquivalence K).1 n).1.1 A.bundle
    cases m with
    | some m => contradiction
    | none => exact ⟨E,l.rank,A,S,⟨l⟩,h⟩
  · intro E
    obtain ⟨B,_,_,l,_⟩ := ((frameEquivalence K).2 E).1
    let := B.group_topology
    let A : PrincipalObject (GeneralLinear K E.rank) X := ⟨_,B⟩
    obtain ⟨I,U,C,S,h⟩ := (principal (X := X) (G := GeneralLinear K E.rank)).2.1 A
    exact ⟨I,U,C,A,S,⟨l⟩,h⟩
  · rintro n I J U V C D E F ⟨A,S,⟨l⟩,h⟩ ⟨B,T,⟨m⟩,k⟩
    obtain ⟨e,_⟩ := (((frameEquivalence K).1 n).1.2 rfl l).2.1 rfl m
    rw [← classification h k]
    exact ⟨fun ⟨i⟩ => ⟨e.symm ⟨i,fun _ _ _ => rfl⟩⟩,fun ⟨i⟩ => ⟨(e i).toIso⟩⟩

section Varying
open Operations (Part UnionTotal fiberAtRank insertVec)
variable {K X : Type} [RCLike K] [TopologicalSpace X]

lemma rankOfFiber (E : RankPieces K X) (x : X) :
    Module.finrank K (fiberAtRank E x) = E.rank x := by
  let V := E.piece (E.rank x)
  exact (VectorBundle.continuousLinearEquivAt K V.F V.E
    ⟨x,rfl⟩).toLinearEquiv.finrank_eq.trans (E.rank_piece _)

lemma sameRanks {E F : RankPieces K X} (h : UnionIso E F) : E.rank = F.rank := by
  obtain ⟨_,h⟩ := h
  funext x
  obtain ⟨e,_⟩ := h x
  exact (rankOfFiber E x).symm.trans (e.finrank_eq.trans (rankOfFiber F x))

private lemma restrictContinuous {A B : ℕ → Type} [∀ i, TopologicalSpace (A i)]
    [∀ i, TopologicalSpace (B i)] (H : Sigma A ≃ₜ Sigma B) (n : ℕ)
    (f : A n → B n) (h : ∀ a, H ⟨n,a⟩ = ⟨n,f a⟩) : Continuous f := by
  apply (Topology.IsEmbedding.sigmaMk (σ := B) (i := n)).isInducing.continuous_iff.mpr
  exact (H.continuous.comp continuous_sigmaMk).congr h

variable {r : X → ℕ} {hc : ∀ n, IsClopen {x | r x = n}}
  {A B : ∀ n, VBundle K (Part r n)}
  {ha : ∀ n, (A n).rank = n} {hb : ∀ n, (B n).rank = n}

lemma unionCriterion :
    UnionIso (⟨r,hc,A,ha⟩ : RankPieces K X) ⟨r,hc,B,hb⟩ ↔
      ∀ n, Nonempty ((A n).Iso (B n)) := by
  constructor
  · rintro ⟨H,h⟩ n
    have localLinear (x : Part r n) : ∃ e : (A n).E x ≃ₗ[K] (B n).E x,
        ∀ v, H ⟨n,⟨x,v⟩⟩ = ⟨n,⟨x,e v⟩⟩ := by
      rcases x with ⟨x,hx⟩
      change r x = n at hx
      subst n
      exact h x
    choose e he using localLinear
    refine ⟨⟨e,restrictContinuous H n _ (fun a => he a.1 a.2),
      restrictContinuous H.symm n _ ?_⟩⟩
    rintro ⟨x,v⟩
    apply H.symm_apply_eq.mpr
    rw [he,LinearEquiv.apply_symm_apply]
  · intro h
    let e := fun n => Classical.choice (h n)
    let H : (Σ n, (A n).Total) ≃ₜ (Σ n, (B n).Total) :=
      { toFun := fun a => ⟨a.1,⟨a.2.1,(e a.1).equiv a.2.1 a.2.2⟩⟩
        invFun := fun b => ⟨b.1,⟨b.2.1,((e b.1).equiv b.2.1).symm b.2.2⟩⟩
        left_inv := by rintro ⟨n,⟨x,v⟩⟩; simp
        right_inv := by rintro ⟨n,⟨x,v⟩⟩; simp
        continuous_toFun := continuous_sigma fun n => continuous_sigmaMk.comp (e n).continuous
        continuous_invFun := continuous_sigma fun n => continuous_sigmaMk.comp (e n).continuous_inv }
    exact ⟨H,fun x => ⟨(e (r x)).equiv ⟨x,rfl⟩,fun _ => rfl⟩⟩

private lemma presentationAt {Y : Type} [TopologicalSpace Y] (E : VBundle K Y)
    (n : ℕ) (h : E.rank = n) :
    ∃ (I : Type) (U : Cover I Y) (C : Cocycle U (GeneralLinear K n)), VectorPresentation C E := by
  subst n
  exact (vector K).2.1 E

theorem varying : varyingStatement := by
  intro K _ X _
  refine ⟨?_,?_,?_⟩
  · intro r hc C
    choose E he hp using fun n => (vector K).1 (C.transitions n)
    exact ⟨⟨r,hc,E,he⟩,rfl,hp⟩
  · intro E
    choose I U C h using fun n => presentationAt (E.piece n) n (E.rank_piece n)
    exact ⟨⟨I,U,C⟩,h⟩
  · rintro ⟨r,hc,A,ha⟩ ⟨s,hd,B,hb⟩ C D h k
    constructor
    · intro H
      have hrs : r = s := sameRanks H
      subst s
      exact ⟨rfl,fun n => ((vector K).2.2 _ _ _ _ (h n) (k n)).mp
        (unionCriterion.mp H n)⟩
    · rintro ⟨hrs,t⟩
      change r = s at hrs
      subst s
      apply unionCriterion.mpr
      exact fun n => ((vector K).2.2 _ _ _ _ (h n) (k n)).mpr (t n)

end Varying

end JointTopology.Bundles.Transitions
