import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_10
import Mathlib.Analysis.InnerProductSpace.ProdL2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BJoint
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCGroup
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringExamples
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BClassify
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTwist
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_15

noncomputable section
namespace JointTopology.Bundles.BJoint
open Geo0702 Geo0702.CliffordSpec Geo0702.SpinCoverSpec Geo0702.SpinCSpec
open Specs.Geo0702.Core.Principal P202.Cellular P202Specs.CupProduct Characteristic
open scoped unitInterval
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {G H X P : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace X] [TopologicalSpace P]

private def toUniversal {U : Specs.Geo0702.Core.Principal.PrincipalBundle G (BG G) (EG G)}
    {B : Specs.Geo0702.Core.Principal.PrincipalBundle G X P} {f : C(X,BG G)} (h : classifies U B f) :
    PrincipalMap B U f := by
  let e := h.some
  refine ⟨⟨fun z => (e.toHomeomorph z).val.2,
    (continuous_subtype_val.comp e.toHomeomorph.continuous).snd⟩,?_,?_⟩
  · intro z
    exact (e.toHomeomorph z).property.symm.trans (congrArg f (e.over_base z))
  · intro z r
    exact congrArg (fun w : Specs.Geo0702.Core.Principal.PullbackTotal U f => w.val.2) (e.equivariant z r)

private theorem classifyOne [T2Space X] [T2Space G] [IsTopologicalGroup G]
    {U : Specs.Geo0702.Core.Principal.PrincipalBundle G (BG G) (EG G)} (u : universal U)
    (B : Specs.Geo0702.Core.Principal.PrincipalBundle G X P) (h : NumerablePrincipal B) :
    ∃ f : C(X,BG G), classifies U B f ∧ ∀ g, classifies U B g → f.Homotopic g := by
  obtain ⟨f,a,e,_⟩ := (Classification.classification G U u.1 u.2.1 u.2.2 X).2.2.1 B h
  exact ⟨f,⟨e⟩,fun g k => Classification.uniqueBase B U u.2.1 f g a (toUniversal k)⟩

theorem factors_conditional : factorsType := by
  intro G H _ _ _ _ _ _ _ _
  obtain ⟨_,_,_,_,_,_,_,U,hU⟩ := joinChart G
  obtain ⟨_,_,_,_,_,_,_,V,hV⟩ := joinChart H
  refine ⟨U,V,hU,hV,?_⟩
  intro X _ _ P Q _ _ B D b d
  obtain ⟨f,hf,uf⟩ := classifyOne (U := U) hU B b
  obtain ⟨g,hg,ug⟩ := classifyOne (U := V) hV D d
  refine ⟨f.prodMk g,hf,hg,?_⟩
  intro k h₁ h₂
  exact (uf _ h₁).prodMk (ug _ h₂)

private theorem extendOne {U : Specs.Geo0702.Core.Principal.PrincipalBundle G (BG G) (EG G)}
    {V : Specs.Geo0702.Core.Principal.PrincipalBundle H (BG H) (EG H)} (u : universal U) (v : universal V)
    {B : Specs.Geo0702.Core.Principal.PrincipalBundle G X P} {f : C(X,BG G)} (a : classifies U B f)
    (p : ContinuousMonoidHom G H) :
    ∃ A : Change.Extension B p.toMonoidHom, classifies V A.bundle ((BG.map p).comp f) := by
  let := V.group_topology
  obtain ⟨A⟩ := Change.extension B p.toMonoidHom p.continuous
  obtain ⟨e,_⟩ := Classification.change U V u.1 u.2.1 v.1 v.2.1 p B A f (toUniversal a)
  exact ⟨A,⟨e⟩⟩

theorem extension_conditional : extensionType := by
  intro G H X P _ _ _ _ _ _ W U V w u v B f h
  obtain ⟨L,l⟩ := extendOne w u h ⟨MonoidHom.fst G H,continuous_fst⟩
  obtain ⟨R,r⟩ := extendOne w v h ⟨MonoidHom.snd G H,continuous_snd⟩
  exact ⟨L,R,l,r⟩

open private matrixJoint_class circle_sq_one other_sign_class clifford_neg_one_ne_one from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCGroup

private theorem signs {n : ℕ} (hn : 2 ≤ n) (s : SpinGroup n) (z : Circle)
    (hs : spinVal s = 1 ∨ spinVal s = -1) (hz : z ^ 2 = 1) :
    sign (classOf n (s,z)) = sign s + sign z := by
  have inj := (Spin.SpinCGroup.circleKernel n hn).2.1
  have neg : circle n (-1) ≠ 1 := fun h =>
    Circle.neg_ne_self 1 (inj (h.trans (map_one (circle n)).symm))
  have pos : classOf n (1, (1 : Circle)) = 1 := map_one (classOf n)
  have ok {A : Type} [One A] : sign (1 : A) = 0 := ite_eq_left rfl
  have bad {A : Type} [One A] (x : A) (h : x ≠ 1) : sign x = 1 := ite_eq_right h
  rcases hs with hs|hs
  · have he : s = 1 := spinVal_injective n hs
    subst s
    rcases circle_sq_one.mp hz with rfl|rfl
    · rw [pos,ok,ok,ok,add_zero]
    · change sign (circle n (-1)) = _
      rw [bad _ neg,ok,bad _ (Circle.neg_ne_self 1),zero_add]
  · have ne : s ≠ 1 := fun h => clifford_neg_one_ne_one n
      (hs.symm.trans (congrArg spinVal h))
    rw [other_sign_class s hs]
    rcases circle_sq_one.mp hz with rfl|rfl
    · rw [bad _ neg,bad _ ne,ok,add_zero]
    · rw [neg_neg,map_one,ok,bad _ ne,bad _ (Circle.neg_ne_self 1)]
      decide

theorem character_conditional : characterType := by
  intro n hn e he a
  obtain ⟨_,_,hs,_⟩ := Spin.smoothDoubleCover n hn e he
  have cov : IsCoveringMap (frameCover hn e) := fun x => (hs x).to_isEvenlyCovered_preimage
  have sq := P202.Topology.covering_to_library
    (P202.Topology.CoveringExamples.circleCovering 2 (by decide)).1
  obtain ⟨s,ps,s0⟩ := cov.exists_path_lifts ⟨fun t => (a t).1,a.continuous.fst⟩ 1
    ((congrArg Prod.fst a.source).trans (map_one (frameCover hn e)).symm)
  obtain ⟨z,pz,z0⟩ := sq.exists_path_lifts ⟨fun t => (a t).2,a.continuous.snd⟩ 1
    ((congrArg Prod.snd a.source).trans (one_pow 2).symm)
  have S (t : I) : frameCover hn e (s t) = (a t).1 := congr_fun ps t
  have Z (t : I) : z t ^ 2 = (a t).2 := congr_fun pz t
  have cc : Continuous (classOf n) := QuotientGroup.continuous_mk
  let q : C(I,SpinC n) := ⟨fun t => classOf n (s t,z t),
    cc.comp (s.continuous.prodMk z.continuous)⟩
  refine ⟨s,z,q,s0,z0,?_,S,Z,?_,?_⟩
  · change classOf n (s 0,z 0) = 1
    rw [s0,z0]
    exact map_one (classOf n)
  · intro t
    exact (matrixJoint_class hn e _ _).trans (Prod.ext (S t) (Z t))
  · apply signs hn
    · have h : e (SpinActionSpec.q n hn (s 1)) = 1 :=
        (S 1).trans (congrArg Prod.fst a.target)
      exact (Spin.q_kernel n hn _).mp (e.injective (h.trans e.map_one.symm))
    · exact (Z 1).trans (congrArg Prod.snd a.target)

/-- Push a marked lift along a commuting square of structure groups.
The bottom arrow is realized by the given equivariant map of frame bundles. -/
theorem pushLift {K L Q : Type} [Group K] [Group L]
    [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace Q] [IsTopologicalGroup K]
    {p : G →* H} (q : K →* L) (hq : Continuous q)
    (i : G →* K) (hi : Continuous i) (j : H →* L) (comm : ∀ g, q (i g) = j (p g))
    {B : Specs.Geo0702.Core.Principal.PrincipalBundle H X P} (D : Specs.Geo0702.Core.Principal.PrincipalBundle L X Q) (a : C(P,Q))
    (base : ∀ y, D.proj (a y) = B.proj y)
    (act : ∀ y h, a (B.action.act y h) = D.action.act (a y) (j h))
    (R : Marked.Lift p B) : Nonempty (Marked.Lift q D) := by
  let := D.group_topology
  obtain ⟨A⟩ := Change.extension R.source.bundle i hi
  obtain ⟨u,hu,eu⟩ := Change.unitMap R.source.bundle p R.extended
  let b : C(R.source.total,Q) := ⟨fun x => a (R.marking.toHomeomorph (u x)),
    a.continuous.comp (R.marking.toHomeomorph.continuous.comp u.continuous)⟩
  have hb (x) : D.proj (b x) = R.source.bundle.proj x := by
    change D.proj (a (R.marking.toHomeomorph (u x))) = _
    rw [base,R.marking.over_base,hu,R.extended.proj]
  have eb (x g) : b (R.source.bundle.action.act x g) = D.action.act (b x) (q (i g)) := by
    change a (R.marking.toHomeomorph (u _)) = _
    rw [eu,R.marking.equivariant,act,comm]
    rfl
  obtain ⟨c,hc,ec,_⟩ := Change.descend R.source.bundle i A D q hq b hb eb
  obtain ⟨T⟩ := Change.extension A.bundle q hq
  obtain ⟨m,_⟩ := Change.compareIso A.bundle q T D c hc ec
  exact ⟨⟨hq,{ total := Change.Total R.source.bundle i, bundle := A.bundle },T,m⟩⟩

open ProjectiveFormula
set_option backward.defeqAttrib.useBackward true
private abbrev std (z : DiskSpec.E 1) := z 0

private theorem twoTerms {A : Type*} [AddCommMonoid A] {r : ℕ} (h : r = 2)
    (f : Fin r → A) :
    ∑ i, f i = f ⟨r-2,by omega⟩ + f ⟨r-1,by omega⟩ := by
  subst r
  exact Fin.sum_univ_two f

/-- The only positive term contributed by the realified line in degree ≤ 2
is the reduction of its first Chern class. -/
theorem sumWithLine (wh : whitneyRealType.{0}) (odd : comparisonOddType.{0})
    (ν : NaturalCohomologyRing.{0,0} (ZMod 2)) (V : VBundle ℝ X) (W : VBundle ℂ X)
    (hv : 2 ≤ V.rank) (hw : W.rank = 1) :
    sw ν (V.sum W.underlyingReal) 2 = sw ν V 2 + sw ν W.underlyingReal 2 := by
  let := (ν.ring (TopCat.of X)).gradedRing
  have hW : W.underlyingReal.rank = 2 := by
    change Module.finrank ℝ W.F = 2
    rw [finrank_real_of_complex]
    change 2 * W.rank = 2
    omega
  have hS : 2 ≤ (V.sum W.underlyingReal).rank := by
    change 2 ≤ Module.finrank ℝ (V.F × W.underlyingReal.F)
    rw [Module.finrank_prod]
    change 2 ≤ V.rank + W.underlyingReal.rank
    omega
  have atIndex (A : VBundle ℝ X) (i : ℕ) (hi : 0 < i) (h : i ≤ A.rank) :
      DirectSum.of _ _ (sw ν A i) =
        liftCoeff A (coeff ν std A) ⟨A.rank-i,by omega⟩ := by
    have cast {a b : ℕ} (e : a = b) (v : H (ZMod 2) (TopCat.of X) a) :
        DirectSum.of (H (ZMod 2) (TopCat.of X)) b (e ▸ v) = DirectSum.of _ a v := by
      subst b
      rfl
    unfold sw classes
    rw [dite_eq_right hi.ne',dite_eq_left h]
    exact cast _ _
  let ev := DFinsupp.evalAddMonoidHom (β := H (ZMod 2) (TopCat.of X)) 2
  have same (a : H (ZMod 2) (TopCat.of X) 2) : ev (DirectSum.of _ 2 a) = a :=
    DirectSum.of_eq_same 2 a
  have diff {n : ℕ} (a : H (ZMod 2) (TopCat.of X) n) (h : 2 ≠ n) :
      ev (DirectSum.of _ n a) = 0 := DirectSum.of_eq_of_ne n 2 a h
  have value (A : VBundle ℝ X) (h : 2 ≤ A.rank) : ev (total ν std A) = sw ν A 2 := by
    let j : Fin A.rank := ⟨A.rank-2,by omega⟩
    have unit : ev (1 : HStar (ZMod 2) (TopCat.of X)) = 0 := by
      rw [← DirectSum.of_zero_one]
      exact diff (n := 0) GradedMonoid.GOne.one (by decide)
    unfold total
    rw [map_add,unit,zero_add,map_sum,Finset.sum_eq_single j]
    · rw [← atIndex A 2 (by decide) h]
      exact same _
    · intro i _ ne
      apply diff
      intro eq
      apply ne
      apply Fin.ext
      dsimp [j]
      omega
    · simp
  have line : total ν std W.underlyingReal =
      1 + DirectSum.of _ _ (sw ν W.underlyingReal 2) := by
    have vanish : sw ν W.underlyingReal 1 = 0 := odd ν W 0
    unfold total
    rw [twoTerms hW,← atIndex _ 2 (by decide) hW.ge,
      ← atIndex _ 1 (by decide) (by omega),vanish,map_zero,add_zero]
  have prod : total ν std (V.sum W.underlyingReal) =
      total ν std V * total ν std W.underlyingReal := wh ν V _
  rw [← value _ hS,prod,line,mul_add,mul_one,map_add,value V hv]
  congr 1
  unfold total
  rw [add_mul,one_mul,map_add,same,Finset.sum_mul,map_sum]
  have zero : ∀ i : Fin V.rank, ev (liftCoeff V (coeff ν std V) i *
      DirectSum.of _ _ (sw ν W.underlyingReal 2)) = 0 := by
    intro i
    unfold liftCoeff
    rw [DirectSum.of_mul_of]
    apply diff
    omega
  simp only [zero, Finset.sum_const_zero, add_zero]

/-- The cohomological part of the direct sum approach, for any choice of
positive frames of the enlarged bundle. -/
theorem spinSum (spin : C4_10.spinType) (wh : whitneyRealType.{0})
    (even : comparisonEvenType.{0}) (odd : comparisonOddType.{0})
    (μ : NaturalCohomologyRing.{0,0} ℤ) (ν : NaturalCohomologyRing.{0,0} (ZMod 2))
    [CWStructure X] (V : VBundle ℝ X) (W : VBundle ℂ X)
    (hv : 2 ≤ V.rank) (hw : W.rank = 1) {r : ℕ} (hr : 2 ≤ r)
    (e : SpinActionSpec.SO r ≃* MatrixGroup.SO r) (he : IsFrameEquiv e)
    (B : Specs.Geo0702.Core.Principal.PrincipalBundle (MatrixGroup.SO r) X P) (m : (V.sum W.underlyingReal).Metric)
    (b : C4_10.PositiveFrames B (V.sum W.underlyingReal) m) :
    (∀ f, Rep (chern μ W 1) f →
      Rep (sw ν W.underlyingReal 2) (fun s => (f s : ZMod 2))) ∧
    (Nonempty (Marked.Lift (frameCover hr e) B) ↔ sw ν V 2 + sw ν W.underlyingReal 2 = 0) := by
  constructor
  · exact even μ ν W 1
  · rw [← sumWithLine wh odd ν V W hv hw]
    exact (spin ν r hr e he B _ m b).1

open Marked
open private Marked.present Marked.sections Marked.ms Marked.refineLocal Marked.mp
  Marked.ma Marked.cancelAct from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTwist

/-- Restrict a marked lift to a reduction of its base bundle when the
structure group square is a topological pullback. -/
theorem restrictLift {K L Q : Type} [Group K] [Group L]
    [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace Q] [IsTopologicalGroup G]
    (p : G →* H) (hp : Continuous p) {q : K →* L} (cen : Central q)
    (i : G →* K) (hi : Continuous i) (j : H →* L) (comm : ∀ g, q (i g) = j (p g))
    (emb : Topology.IsEmbedding (fun g => (p g,i g)))
    (full : ∀ h k, j h = q k → ∃ g, p g = h ∧ i g = k)
    (B : Specs.Geo0702.Core.Principal.PrincipalBundle H X P) {D : Specs.Geo0702.Core.Principal.PrincipalBundle L X Q} (a : C(P,Q))
    (base : ∀ y, D.proj (a y) = B.proj y)
    (act : ∀ y h, a (B.action.act y h) = D.action.act (a y) (j h))
    (R : Lift q D) : Nonempty (Lift p B) := by
  let := B.group_topology
  let T := FiberProductTotal a (mark R)
  let b : T → X := fun z => B.proj z.val.1
  have same (z : T) : b z = R.source.bundle.proj z.val.2 :=
    (base _).symm.trans ((congrArg D.proj z.property).trans (Marked.mp R _))
  let A : Specs.Geo0702.Core.Principal.RightAction G T := {
    act := fun z g => ⟨(B.action.act z.val.1 (p g),R.source.bundle.action.act z.val.2 (i g)),by
      dsimp
      rw [act,Marked.ma,comm,z.property]⟩
    act_one := fun z => Subtype.ext (Prod.ext
      (by simp [B.action.act_one]) (by simp [R.source.bundle.action.act_one]))
    act_mul := fun z g h => Subtype.ext (Prod.ext
      (by simp [B.action.act_mul]) (by simp [R.source.bundle.action.act_mul])) }
  have build : ∃ C : Specs.Geo0702.Core.Principal.PrincipalBundle G X T, C.proj = b ∧ C.action = A := by
    apply Marked.present id Topology.IsQuotientMap.id b
      (B.continuous_proj.comp continuous_subtype_val.fst) A
    · exact fun z g => B.proj_act _ _
    · exact ((B.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).fst.prodMk
        (hp.comp continuous_snd))).prodMk (R.source.bundle.continuous_action.comp
        ((continuous_subtype_val.comp continuous_fst).snd.prodMk (hi.comp continuous_snd)))).subtype_mk _
    · intro x
      obtain ⟨U,ho,hx,s,e⟩ := Marked.sections B x
      exact Marked.refineLocal (p := b) (Marked.ms R cen) x U ho hx (a.comp s)
        ⟨fun z => ⟨(s z.val.1,z.val.2),z.property⟩,
          ((s.continuous.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _⟩
        (fun z => e z.val.1)
    · intro W _ s t hs ht h
      obtain ⟨u,hu⟩ := Associated.division B _ _
        (continuous_subtype_val.comp hs).fst (continuous_subtype_val.comp ht).fst h
      obtain ⟨v,hv⟩ := Associated.division R.source.bundle _ _
        (continuous_subtype_val.comp hs).snd (continuous_subtype_val.comp ht).snd
        (fun w => (same _).symm.trans ((h w).trans (same _)))
      dsimp only [Function.comp_apply] at hu hv
      have eq (w : W) : j (u w) = q (v w) := by
        apply Marked.cancelAct D (a (s w).val.1)
        rw [← act,hu,(t w).property,(s w).property,← Marked.ma,hv]
      choose g gu gv using fun w => full _ _ (eq w)
      have cg : Continuous g := emb.continuous_iff.mpr
        ((u.continuous.prodMk v.continuous).congr fun w => Prod.ext (gu w).symm (gv w).symm)
      have eg (w) : A.act (s w) (g w) = t w :=
        Subtype.ext (Prod.ext (by rw [← hu w]; simp [A,gu]) (by rw [← hv w]; simp [A,gv]))
      refine ⟨⟨g,cg⟩,fun w r => ?_⟩
      change A.act (s w) r = t w ↔ g w = r
      constructor
      · intro hr
        have e := congrArg Subtype.val ((eg w).trans hr.symm)
        exact emb.injective (Prod.ext (Marked.cancelAct B _ (congrArg Prod.fst e))
          (Marked.cancelAct R.source.bundle _ (congrArg Prod.snd e)))
      · rintro rfl
        exact eg w
  obtain ⟨C,hC,eC⟩ := build
  obtain ⟨E⟩ := Change.extension C p hp
  obtain ⟨m,_⟩ := Change.compareIso C p E B
    ⟨fun z => z.val.1,continuous_subtype_val.fst⟩
    (fun z => by rw [hC]; rfl) (fun z g => by rw [eC]; rfl)
  exact ⟨⟨hp,{total := T, bundle := C},E,m⟩⟩

open Set Filter Topology

/-- The nontrivial deck transformation detects whether the map between
the two double covers identifies the upper left group with the pullback. -/
theorem coverSquare {K L : Type} [Group K] [Group L]
    [TopologicalSpace K] [TopologicalSpace L]
    {p : G →* H} {q : K →* L} (hp : IsCoveringMap p) (sp : Function.Surjective p)
    (hq : IsCoveringMap q) (i : G →* K) (hi : Continuous i) (j : H →* L)
    (comm : ∀ g, q (i g) = j (p g))
    (d : G) (pd : p d = 1) (nd : i d ≠ 1)
    (kp : ∀ g, p g = 1 → g = 1 ∨ g = d)
    (kq : ∀ k, q k = 1 → k = 1 ∨ k = i d) :
    IsEmbedding (fun g => (p g,i g)) ∧
    ∀ h k, j h = q k → ∃ g, p g = h ∧ i g = k := by
  have inj : Function.Injective (fun g => (p g,i g)) := by
    intro a b h
    have ep : p a = p b := congrArg Prod.fst h
    have ei : i a = i b := congrArg Prod.snd h
    rcases kp (a / b) (by rw [map_div,ep,div_self']) with e|e
    · exact div_eq_one.mp e
    · exact (nd (by rw [← e,map_div,ei,div_self'])).elim
  refine ⟨⟨isInducing_iff_nhds.mpr ?_,inj⟩,?_⟩
  · intro x
    refine le_antisymm (tendsto_iff_comap.mp (hp.continuous.prodMk hi).continuousAt) ?_
    intro U hu
    obtain ⟨S,hS,oS,xS⟩ := mem_nhds_iff.mp hu
    let l := hq.isLocalHomeomorph
    let V := (l.localInverseAt (i x)).target
    have oV : IsOpen V := (l.localInverseAt _).open_target
    have xV : i x ∈ V := l.self_mem_localInverseAt_target
    let W := p '' (S ∩ i ⁻¹' V)
    have oW : IsOpen W := hp.isOpenMap _ (oS.inter (oV.preimage hi))
    refine mem_comap.mpr ⟨W ×ˢ V,(oW.prod oV).mem_nhds ⟨⟨x,⟨xS,xV⟩,rfl⟩,xV⟩,?_⟩
    rintro y ⟨⟨z,⟨zs,zv⟩,ez⟩,yv⟩
    have e : p z = p y := ez
    have f : i z = i y := l.injOn_localInverseAt_target zv yv
      (by rw [comm,comm,e])
    exact (inj (show (p z,i z) = (p y,i y) from Prod.ext e f)) ▸ hS zs
  · intro h k e
    obtain ⟨g,rfl⟩ := sp h
    rcases kq (k / i g) (by rw [map_div,comm,e,div_self']) with t|t
    · exact ⟨g,rfl,(div_eq_one.mp t).symm⟩
    · exact ⟨d*g,by rw [map_mul,pd,one_mul],by rw [map_mul,← t,div_mul_cancel]⟩

theorem frameCentral {n : ℕ} (hn : 2 ≤ n)
    {e : SpinActionSpec.SO n ≃* MatrixGroup.SO n} (he : IsFrameEquiv e) :
    Central (frameCover hn e) := by
  obtain ⟨_,_,hs,_⟩ := Spin.smoothDoubleCover n hn e he
  have cov : IsCoveringMap (frameCover hn e) := fun x => (hs x).to_isEvenlyCovered_preimage
  constructor
  · intro a b
    have h : e (SpinActionSpec.q n hn a.val) = 1 := a.property
    apply spinVal_injective n
    change spinVal a.val * spinVal b = spinVal b * spinVal a.val
    rcases (Spin.q_kernel n hn _).mp (e.injective (h.trans e.map_one.symm)) with t|t <;> simp [t]
  · intro g
    obtain ⟨x,rfl⟩ := (e.surjective.comp (Spin.q_surjective n hn)) g
    let l := cov.isLocalHomeomorph
    let u := l.localInverseAt x
    exact ⟨u.source,u.open_source,l.apply_self_mem_localInverseAt_source,
      ⟨_,continuousOn_iff_continuous_domRestrict.mp u.continuousOn⟩,
      fun z => l.apply_localInverseAt_of_mem z.property⟩

open private matrixJoint_kernel matrixJoint_surjective topology_instances from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCGroup
open private spinTopologicalGroup from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCover

/-- A sign-preserving lift of the block representation suffices for comparing
the joint obstruction with the spin obstruction of the enlarged frames. -/
theorem blockCriterion (spin : C4_10.spinType) (wh : whitneyRealType.{0})
    (even : comparisonEvenType.{0}) (odd : comparisonOddType.{0})
    (μ : NaturalCohomologyRing.{0,0} ℤ) (ν : NaturalCohomologyRing.{0,0} (ZMod 2))
    [CWStructure X] (V : VBundle ℝ X) (W : VBundle ℂ X)
    (hv : 2 ≤ V.rank) (hw : W.rank = 1)
    {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r)
    {e : SpinActionSpec.SO n ≃* MatrixGroup.SO n} (he : IsFrameEquiv e)
    {f : SpinActionSpec.SO r ≃* MatrixGroup.SO r} (hf : IsFrameEquiv f)
    (i : SpinC n →* SpinGroup r) (hi : Continuous i)
    (j : MatrixGroup.SO n × Circle →* MatrixGroup.SO r)
    (comm : ∀ g, frameCover hr f (i g) = j (matrixJoint hn e g))
    (neg : spinVal (i (circle n (-1))) = -1)
    {Q : Type} [TopologicalSpace Q]
    (B : Specs.Geo0702.Core.Principal.PrincipalBundle (MatrixGroup.SO n × Circle) X P)
    (D : Specs.Geo0702.Core.Principal.PrincipalBundle (MatrixGroup.SO r) X Q)
    (a : C(P,Q)) (base : ∀ y, D.proj (a y) = B.proj y)
    (act : ∀ y h, a (B.action.act y h) = D.action.act (a y) (j h))
    (m : (V.sum W.underlyingReal).Metric) (b : C4_10.PositiveFrames D (V.sum W.underlyingReal) m) :
    (∀ c, Rep (chern μ W 1) c →
      Rep (sw ν W.underlyingReal 2) (fun s => (c s : ZMod 2))) ∧
    (Nonempty (Lift (matrixJoint hn e) B) ↔ sw ν V 2 + sw ν W.underlyingReal 2 = 0) := by
  let := (topology_instances hn).2.2
  let := spinTopologicalGroup hr
  obtain ⟨red,crit⟩ := spinSum spin wh even odd μ ν V W hv hw hr f hf D m b
  refine ⟨red,?_⟩
  rw [← crit]
  obtain ⟨_,_,hs,_⟩ := Spin.smoothDoubleCover r hr f hf
  have cp : IsCoveringMap (matrixJoint hn e) := fun x =>
    (Spin.SpinCGroup.evenlyCovered hn he x).to_isEvenlyCovered_preimage
  have cq : IsCoveringMap (frameCover hr f) := fun x => (hs x).to_isEvenlyCovered_preimage
  constructor
  · exact fun ⟨R⟩ => pushLift _ cq.continuous i hi j comm D a base act R
  rintro ⟨R⟩
  have nd : i (circle n (-1)) ≠ 1 := fun h =>
    clifford_neg_one_ne_one r (neg.symm.trans (congrArg spinVal h))
  have ker (k : SpinGroup r) (hk : frameCover hr f k = 1) :
      k = 1 ∨ k = i (circle n (-1)) := by
    change f (SpinActionSpec.q r hr k) = 1 at hk
    rcases (Spin.q_kernel r hr k).mp (f.injective (hk.trans f.map_one.symm)) with h|h
    · exact .inl (spinVal_injective r h)
    · exact .inr (spinVal_injective r (h.trans neg.symm))
  obtain ⟨emb,full⟩ := coverSquare cp (matrixJoint_surjective hn e) cq i hi j comm
    (circle n (-1)) ((matrixJoint_kernel hn e _).mpr (.inr rfl)) nd
    (fun g => (matrixJoint_kernel hn e g).mp) ker
  exact restrictLift _ cp.continuous (frameCentral hr hf) i hi j comm emb full B a base act R

/-- A continuous based lift on the product is automatically multiplicative.
It descends through the simultaneous sign quotient when each factor sends
its own deck transformation to the Clifford scalar minus one. -/
theorem descendBlock {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r)
    {e : SpinActionSpec.SO n ≃* MatrixGroup.SO n} (he : IsFrameEquiv e)
    {f : SpinActionSpec.SO r ≃* MatrixGroup.SO r} (hf : IsFrameEquiv f)
    (j : MatrixGroup.SO n × Circle →* MatrixGroup.SO r)
    (u : SpinGroup n → SpinGroup r) (v : Circle → SpinGroup r)
    (cu : Continuous u) (cv : Continuous v) (u1 : u 1 = 1) (v1 : v 1 = 1)
    (un : ∀ s, spinVal s = -1 → spinVal (u s) = -1)
    (vn : spinVal (v (-1)) = -1)
    (eq : ∀ s z, frameCover hr f (u s * v z) = j (frameCover hn e s,z ^ 2)) :
    ∃ i : SpinC n →* SpinGroup r, Continuous i ∧
      (∀ g, frameCover hr f (i g) = j (matrixJoint hn e g)) ∧
      spinVal (i (circle n (-1))) = -1 := by
  obtain ⟨_,_,_,conn⟩ := Spin.smoothDoubleCover n hn e he
  obtain ⟨_,_,hs,_⟩ := Spin.smoothDoubleCover r hr f hf
  let := spinTopologicalGroup hr
  have cov : IsCoveringMap (frameCover hr f) := fun x => (hs x).to_isEvenlyCovered_preimage
  let := spinTopologicalGroup hn
  let F : Product n → SpinGroup r := fun x => u x.1 * v x.2
  have cF : Continuous F := (cu.comp continuous_fst).mul (cv.comp continuous_snd)
  have F1 : F 1 = 1 := by change u 1 * v 1 = 1; rw [u1,v1,one_mul]
  let J := j.comp ((matrixJoint hn e).comp (classOf n))
  have proj (x) : frameCover hr f (F x) = J x := by
    change _ = j (matrixJoint hn e (classOf n (x.1,x.2)))
    rw [matrixJoint_class]
    exact eq _ _
  have mul (x y) : F (x*y) = F x * F y := by
    have h : (fun z => F (x*z)) = fun z => F x * F z := by
      refine cov.eq_of_comp_eq (cF.comp (continuous_const.mul continuous_id))
        (continuous_const.mul cF) ?_ 1 ?_
      · funext z
        change frameCover hr f (F (x*z)) = frameCover hr f (F x * F z)
        rw [proj (x*z),map_mul J,map_mul (frameCover hr f) (F x) (F z),proj,proj]
      · rw [F1,mul_one,mul_one]
    exact congrFun h y
  let M : Product n →* SpinGroup r := ⟨⟨F,F1⟩,mul⟩
  have ker : diagonal n ≤ M.ker := by
    intro x hx
    change x = 1 ∨ (spinVal x.1 = -1 ∧ x.2 = -1) at hx
    change F x = 1
    rcases hx with rfl|⟨a,b⟩
    · exact F1
    apply spinVal_injective r
    change spinVal (u x.1) * spinVal (v x.2) = 1
    rw [un _ a,b,vn,neg_mul_neg,one_mul]
  let i := QuotientGroup.lift (diagonal n) M ker
  refine ⟨i,(QuotientGroup.isQuotientMap_mk (diagonal n)).continuous_iff.mpr cF,?_,?_⟩
  · intro g
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (diagonal n) g
    exact proj x
  · change spinVal (u 1 * v (-1)) = -1
    rw [u1,one_mul,vn]

section Inclusion
variable {n r : ℕ} (a : V n →ₗᵢ[ℝ] V r)

private def cliffMap : Cl n →ₐ[ℝ] Cl r :=
  CliffordAlgebra.map ⟨a.toLinearMap,fun x =>
    congrArg Neg.neg (a.inner_map_map x x)⟩

private theorem cliffMap_vec (x : V n) : cliffMap a (ι n x) = ι r (a x) :=
  CliffordAlgebra.map_apply_ι _ _

/-- Functorial inclusion of the spin group under an isometric embedding. -/
def spinMap : SpinGroup n →* SpinGroup r := by
  let m := Units.map (cliffMap a).toMonoidHom
  have le : spinSubgroup n ≤ (spinSubgroup r).comap m := by
    rw [spinSubgroup,Subgroup.closure_le]
    rintro b ⟨x,y,hx,hy,e⟩
    change m b ∈ spinSubgroup r
    apply Subgroup.subset_closure
    refine ⟨a x,a y,(a.norm_map x).trans hx,(a.norm_map y).trans hy,?_⟩
    change cliffMap a (b : Cl n) = _
    rw [e,map_mul,cliffMap_vec,cliffMap_vec]
  exact (m.comp (spinSubgroup n).subtype).codRestrict (spinSubgroup r) fun s => le s.property

theorem spinMap_neg (s : SpinGroup n) (h : spinVal s = -1) :
    spinVal (spinMap a s) = -1 := by
  change cliffMap a (spinVal s) = -1
  rw [h,map_neg,map_one]

theorem spinMap_continuous : Continuous (spinMap a) := by
  let : IsModuleTopology ℝ (Cl n) := ⟨rfl⟩
  let : IsModuleTopology ℝ (Cl r) := ⟨rfl⟩
  apply continuous_induced_rng.mpr
  exact (IsModuleTopology.continuous_of_linearMap (cliffMap a).toLinearMap).comp
    (continuous_induced_dom : Continuous (@spinVal n))

open private vector_injective from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Arithmetic.RealDefiniteSpin

theorem spinMap_on_image (hn : 2 ≤ n) (hr : 2 ≤ r) (s : SpinGroup n) (x : V n) :
    (SpinActionSpec.q r hr (spinMap a s)).val (a x) =
      a ((SpinActionSpec.q n hn s).val x) := by
  apply vector_injective (quadraticForm r)
  refine (Spin.q_conjugation r hr (spinMap a s) (a x)).trans ?_
  have h := congrArg (cliffMap a) (Spin.q_conjugation n hn s x)
  change cliffMap a (ι n ((SpinActionSpec.q n hn s).val x)) =
    cliffMap a (spinVal s * ι n x * spinVal s⁻¹) at h
  rw [map_mul,map_mul,cliffMap_vec,cliffMap_vec] at h
  exact h.symm

open scoped InnerProductSpace in
theorem spinMap_on_orthogonal (hr : 2 ≤ r) (s : SpinGroup n) (y : V r)
    (hy : ∀ x, ⟪a x,y⟫_ℝ = 0) :
    (SpinActionSpec.q r hr (spinMap a s)).val y = y := by
  have anti (x) : ι r (a x) * ι r y = -(ι r y * ι r (a x)) := by
    apply eq_neg_of_add_eq_zero_left
    exact (Spin.ι_anticommutator r (a x) y).trans (by rw [hy,mul_zero,map_zero])
  let m := Units.map (cliffMap a).toMonoidHom
  have c : Commute (spinVal (spinMap a s)) (ι r y) := by
    refine Subgroup.closure_induction (p := fun b _ => Commute (↑(m b) : Cl r) (ι r y))
      ?_ ?_ ?_ ?_ (show s.val ∈ Subgroup.closure (spinGenerators n) from s.property)
    · rintro b ⟨x,z,_,_,e⟩
      change Commute (cliffMap a (b : Cl n)) _
      rw [e,map_mul,cliffMap_vec,cliffMap_vec]
      show _ * _ = _ * _
      rw [mul_assoc,anti z,mul_neg,← mul_assoc,anti x,neg_mul,neg_neg,mul_assoc]
    · simp
    · intro b d _ _ h k
      rw [map_mul,Units.val_mul]
      exact h.mul_left k
    · intro b _ h
      rw [map_inv]
      exact h.units_inv_left
  apply vector_injective (quadraticForm r)
  refine (Spin.q_conjugation r hr (spinMap a s) y).trans ?_
  change spinVal (spinMap a s) * ι r y * ↑(spinMap a s).val⁻¹ = ι r y
  rw [c.eq,mul_assoc]
  exact (congrArg (ι r y * ·) (spinMap a s).val.mul_inv).trans (mul_one _)

end Inclusion

open scoped InnerProductSpace

/-- The two block actions determine a rotation uniquely. Membership in SO
comes from the Clifford lifts, without computing a block determinant. -/
theorem blockRotation {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r)
    (a : V n →ₗᵢ[ℝ] V r) (b : V 2 →ₗᵢ[ℝ] V r)
    (orth : ∀ x y, ⟪a x,b y⟫_ℝ = 0)
    (span : ∀ z, ∃ x y, z = a x + b y) :
    ∃ j : SpinActionSpec.SO n × SpinActionSpec.SO 2 →* SpinActionSpec.SO r,
      (∀ g x y, (j g).val (a x + b y) = a (g.1.val x) + b (g.2.val y)) ∧
      ∀ s t, SpinActionSpec.q r hr (spinMap a s * spinMap b t) =
        j (SpinActionSpec.q n hn s,SpinActionSpec.q 2 (by decide) t) := by
  let A := SpinActionSpec.SO n × SpinActionSpec.SO 2
  let R (g : A) (u : SpinActionSpec.SO r) :=
    ∀ x y, u.val (a x + b y) = a (g.1.val x) + b (g.2.val y)
  have uniq {g : A} {u v : SpinActionSpec.SO r} (hu : R g u) (hv : R g v) : u = v := by
    apply Subtype.ext
    ext z : 1
    obtain ⟨x,y,rfl⟩ := span z
    exact (hu x y).trans (hv x y).symm
  have rep (s : SpinGroup n) (t : SpinGroup 2) :
      R (SpinActionSpec.q n hn s,SpinActionSpec.q 2 (by decide) t)
        (SpinActionSpec.q r hr (spinMap a s * spinMap b t)) := by
    intro x y
    rw [map_mul]
    change (SpinActionSpec.q r hr (spinMap a s)).val
      ((SpinActionSpec.q r hr (spinMap b t)).val (a x + b y)) = _
    have h (w) : ⟪b w,a x⟫_ℝ = 0 := (real_inner_comm _ _).trans (orth x w)
    rw [map_add,spinMap_on_orthogonal b hr t _ h,spinMap_on_image b (by decide) hr,
      map_add,spinMap_on_image a hn hr,spinMap_on_orthogonal a hr s _ (fun z => orth z _)]
  have ex (g : A) : ∃ u, R g u := by
    obtain ⟨s,hs⟩ := Spin.q_surjective n hn g.1
    obtain ⟨t,ht⟩ := Spin.q_surjective 2 (by decide) g.2
    exact ⟨_,(show (SpinActionSpec.q n hn s,SpinActionSpec.q 2 (by decide) t) = g
      from Prod.ext hs ht) ▸ rep s t⟩
  choose J hJ using ex
  have one : J 1 = 1 := uniq (hJ 1) (fun _ _ => rfl)
  have mul (g h : A) : J (g*h) = J g * J h := by
    apply uniq (hJ _)
    intro x y
    change (J g).val ((J h).val (a x + b y)) = _
    rw [hJ h,hJ g]
    rfl
  exact ⟨⟨⟨J,one⟩,mul⟩,hJ,fun s t => uniq (rep s t) (hJ _)⟩

/-- Joint double cover as a restriction of the spin cover, for an arbitrary
orthogonal decomposition into the given plane and the added complex line. -/
theorem jointBlock {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r)
    {e : SpinActionSpec.SO n ≃* MatrixGroup.SO n} (he : IsFrameEquiv e)
    {f : SpinActionSpec.SO r ≃* MatrixGroup.SO r} (hf : IsFrameEquiv f)
    (a : V n →ₗᵢ[ℝ] V r) (b : V 2 →ₗᵢ[ℝ] V r)
    (orth : ∀ x y, ⟪a x,b y⟫_ℝ = 0)
    (span : ∀ z, ∃ x y, z = a x + b y) :
    ∃ (d : SpinActionSpec.SO 2 ≃* MatrixGroup.SO 2) (c : Circle ≃* MatrixGroup.SO 2)
      (j : MatrixGroup.SO n × Circle →* MatrixGroup.SO r) (i : SpinC n →* SpinGroup r),
      IsFrameEquiv d ∧
      (∀ z, (c z).val = !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re]) ∧
      (∀ g x y, (f.symm (j g)).val (a x + b y) =
        a ((e.symm g.1).val x) + b ((d.symm (c g.2)).val y)) ∧
      Continuous i ∧ (∀ g, frameCover hr f (i g) = j (matrixJoint hn e g)) ∧
      spinVal (i (circle n (-1))) = -1 := by
  obtain ⟨d,hd⟩ := Spin.frameIdentification 2
  obtain ⟨l,c,cl,_,_,_,vl,vc,pl⟩ := Spin.circleDoubleCover d hd
  obtain ⟨J,action,proj⟩ := blockRotation hn hr a b orth span
  let j := f.toMonoidHom.comp (J.comp (e.symm.toMonoidHom.prodMap
    (d.symm.toMonoidHom.comp c.toMonoidHom)))
  have neg : spinVal (l (-1)) = -1 := by
    rw [vl]
    simp
  have eq (s z) : frameCover hr f (spinMap a s * spinMap b (l z)) =
      j (frameCover hn e s,z ^ 2) := by
    change f (SpinActionSpec.q r hr _) = f (J (e.symm (e (SpinActionSpec.q n hn s)),
      d.symm (c (z ^ 2))))
    rw [proj,← pl]
    change _ = f (J (_,d.symm (d (SpinActionSpec.q 2 (by decide) (l z)))))
    rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]
  obtain ⟨i,ci,comm,ni⟩ := descendBlock hn hr he hf j (spinMap a) (fun z => spinMap b (l z))
    (spinMap_continuous a) ((spinMap_continuous b).comp cl) (map_one _)
    (by rw [map_one,map_one]) (spinMap_neg a) (spinMap_neg b _ neg) eq
  refine ⟨d,c,j,i,hd,vc,?_,ci,comm,ni⟩
  intro g x y
  change (f.symm (f (J (e.symm g.1,d.symm (c g.2))))).val _ = _
  rw [MulEquiv.symm_apply_apply]
  exact action _ x y

theorem splitSpace (n : ℕ) :
    ∃ (a : V n →ₗᵢ[ℝ] V (n+2)) (b : V 2 →ₗᵢ[ℝ] V (n+2)),
      (∀ x y, ⟪a x,b y⟫_ℝ = 0) ∧ ∀ z, ∃ x y, z = a x + b y := by
  let E : V (n+2) ≃ₗᵢ[ℝ] WithLp 2 (V n × V 2) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))
  let L := (WithLp.linearEquiv 2 ℝ (V n × V 2)).symm.toLinearMap
  let A : V n →ₗᵢ[ℝ] WithLp 2 (V n × V 2) :=
    ⟨L.comp (LinearMap.inl ℝ _ _),WithLp.norm_toLp_fst 2 _ _⟩
  let B : V 2 →ₗᵢ[ℝ] WithLp 2 (V n × V 2) :=
    ⟨L.comp (LinearMap.inr ℝ _ _),WithLp.norm_toLp_snd 2 _ _⟩
  refine ⟨E.symm.toLinearIsometry.comp A,E.symm.toLinearIsometry.comp B,?_,?_⟩
  · intro x y
    change ⟪E.symm (A x),E.symm (B y)⟫_ℝ = 0
    rw [E.symm.inner_map_map]
    change ⟪x,(0 : V n)⟫_ℝ + ⟪(0 : V 2),y⟫_ℝ = 0
    simp
  · intro z
    obtain ⟨w,rfl⟩ := E.symm.surjective z
    obtain ⟨⟨x,y⟩,rfl⟩ := (WithLp.linearEquiv 2 ℝ (V n × V 2)).symm.surjective w
    refine ⟨x,y,?_⟩
    change E.symm (L (x,y)) = E.symm (L (x,0)) + E.symm (L (0,y))
    rw [← map_add,← map_add]
    simp

private theorem metric_nonneg {𝕜 : Type} [RCLike 𝕜] {U : VBundle 𝕜 X}
    (m : U.Metric) (x : X) (u : U.E x) : 0 ≤ RCLike.re (m.inner x u u) := by
  by_cases h : u = 0
  · subst u
    have hz := m.smul x 0 0 0
    simp only [zero_smul,zero_mul] at hz
    rw [hz,map_zero]
  · exact (m.pos x u h).le

/-- Orthogonal sum with the real part of a Hermitian form. -/
def sumMetric {U : VBundle ℝ X} {W : VBundle ℂ X} (m : U.Metric) (l : W.Metric) :
    (U.sum W.underlyingReal).Metric where
  inner x u v := m.inner x u.1 v.1 + (l.inner x u.2 v.2).re
  symm x u v := by
    have h := congrArg Complex.re (l.symm x u.2 v.2)
    simp only [Complex.star_def,Complex.conj_re] at h
    rw [star_add,m.symm,star_trivial,h]
  add x u v w := by
    change m.inner x u.1 (v.1+w.1) + (l.inner x u.2 (v.2+w.2)).re = _
    rw [m.add,l.add,Complex.add_re]
    ring
  smul x u c v := by
    change m.inner x u.1 (c • v.1) + (l.inner x u.2 ((c : ℂ) • (show W.E x from v.2))).re = _
    rw [m.smul,l.smul,Complex.re_ofReal_mul,mul_add]
  pos x u h := by
    change 0 < m.inner x u.1 u.1 + (l.inner x u.2 u.2).re
    by_cases hu : u.1 = 0
    · have hv : u.2 ≠ 0 := fun e => h (Prod.ext hu e)
      exact add_pos_of_nonneg_of_pos (metric_nonneg m x u.1) (l.pos x u.2 hv)
    · exact add_pos_of_pos_of_nonneg (m.pos x u.1 hu) (metric_nonneg l x u.2)
  continuous := by
    let S := U.sum W.underlyingReal
    have split := (FiberBundle.Prod.isInducing_diag S.F S.E S.F S.E).continuous
    have parts := (FiberBundle.Prod.isInducing_diag U.F U.E W.underlyingReal.F
      W.underlyingReal.E).continuous
    have h := parts.comp split.fst
    have k := parts.comp split.snd
    have c : Continuous (fun z : (S.sum S).Total =>
        (⟨z.1,z.2.1.1,z.2.2.1⟩ : (U.sum U).Total)) :=
      (FiberBundle.Prod.isInducing_diag U.F U.E U.F U.E).continuous_iff.mpr
        (h.fst.prodMk k.fst)
    have d : Continuous (fun z : (S.sum S).Total =>
        (⟨z.1,z.2.1.2,z.2.2.2⟩ : (W.sum W).Total)) :=
      (FiberBundle.Prod.isInducing_diag W.F W.E W.F W.E).continuous_iff.mpr
        (h.snd.prodMk k.snd)
    exact (m.continuous.comp c).add (Complex.continuous_re.comp (l.continuous.comp d))

open Frames
variable {Q : Type} [TopologicalSpace Q]

private abbrev coord (n : ℕ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)

private theorem matrixAct {n : ℕ} {e : SpinActionSpec.SO n ≃* MatrixGroup.SO n}
    (he : IsFrameEquiv e) (g : MatrixGroup.SO n) (x : V n) :
    g.val.mulVec (coord n x) = coord n ((e.symm g).val x) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h : g.val = LinearMap.toMatrix b b (e.symm g).val.toLinearMap := by
    have k := he (e.symm g)
    rw [MulEquiv.apply_symm_apply] at k
    rw [k]
    ext i j
    simp [b,frameMatrix,LinearMap.toMatrix_apply,OrthonormalBasis.repr_apply_apply,
      axis,EuclideanSpace.basisFun_apply]
  rw [h]
  exact LinearMap.toMatrix_mulVec_repr b b _ x

private def plane : (Fin 2 → ℝ) ≃ₗ[ℝ] ℂ :=
  (LinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdLm.symm

private theorem planeAct (c : Circle ≃* MatrixGroup.SO 2)
    (hc : ∀ z, (c z).val = !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re])
    (z : Circle) (x : Fin 2 → ℝ) :
    plane ((c z).val.mulVec x) = (z : ℂ) * plane x := by
  rw [hc]
  apply Complex.ext
  · change Matrix.mulVec _ x 0 = (z : ℂ).re * x 0 - (z : ℂ).im * x 1
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,sub_eq_add_neg]
  · change Matrix.mulVec _ x 1 = (z : ℂ).re * x 1 + (z : ℂ).im * x 0
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,add_comm]

theorem pairing_coord {n : ℕ} (x y : V n) :
    pairing (coord n x) (coord n y) = ⟪x,y⟫_ℝ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by
    change star (x i) * y i = ⟪x i,y i⟫_ℝ
    simp [mul_comm]

theorem rotateFrame {r : ℕ} {f : SpinActionSpec.SO r ≃* MatrixGroup.SO r}
    (hf : IsFrameEquiv f) (g : MatrixGroup.SO r) :
    ∃ e : Std ℝ r ≃ₗ[ℝ] Std ℝ r, (∀ v, e v = g.val.mulVec v) ∧
      ∀ v w, pairing (e v) (e w) = pairing v w := by
  refine ⟨((coord r).symm.trans (f.symm g).val.toLinearEquiv).trans (coord r),?_,?_⟩
  · intro v
    exact (matrixAct hf g ((coord r).symm v)).symm
  · intro v w
    exact (pairing_coord ((f.symm g).val ((coord r).symm v))
      ((f.symm g).val ((coord r).symm w))).trans
      (((f.symm g).val.inner_map_map _ _).trans (pairing_coord _ _).symm)

theorem splitCoordinates {n : ℕ}
    {e : SpinActionSpec.SO n ≃* MatrixGroup.SO n} (he : IsFrameEquiv e)
    {f : SpinActionSpec.SO (n+2) ≃* MatrixGroup.SO (n+2)} (hf : IsFrameEquiv f)
    {d : SpinActionSpec.SO 2 ≃* MatrixGroup.SO 2} (hd : IsFrameEquiv d)
    (a : V n →ₗᵢ[ℝ] V (n+2)) (b : V 2 →ₗᵢ[ℝ] V (n+2))
    (orth : ∀ x y, ⟪a x,b y⟫_ℝ = 0)
    (span : ∀ z, ∃ x y, z = a x + b y)
    (c : Circle ≃* MatrixGroup.SO 2)
    (hc : ∀ z, (c z).val = !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re])
    (j : MatrixGroup.SO n × Circle →* MatrixGroup.SO (n+2))
    (act : ∀ g x y, (f.symm (j g)).val (a x + b y) =
        a ((e.symm g.1).val x) + b ((d.symm (c g.2)).val y)) :
    ∃ E : Std ℝ (n+2) ≃ₗ[ℝ] Std ℝ n × ℂ,
      (∀ g v, E ((j g).val.mulVec v) =
        (g.1.val.mulVec (E v).1,(g.2 : ℂ) * (E v).2)) ∧
      ∀ v w, pairing (E v).1 (E w).1 + (star (E v).2 * (E w).2).re = pairing v w := by
  let L := a.toLinearMap.coprod b.toLinearMap
  have sur : Function.Surjective L := by
    intro z
    obtain ⟨x,y,h⟩ := span z
    exact ⟨(x,y),h.symm⟩
  have dim : Module.finrank ℝ (V n × V 2) = Module.finrank ℝ (V (n+2)) := by
    simp [Module.finrank_prod,V]
  let T := LinearEquiv.ofBijective L
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur,sur⟩
  let E := ((coord _).symm.trans T.symm).trans
    ((coord n).prodCongr ((coord 2).trans plane))
  have ev (x y) : E (coord _ (a x + b y)) = (coord n x,plane (coord 2 y)) := by
    change E (coord _ (T (x,y))) = _
    simp [E]
  have all (v : Std ℝ (n+2)) : ∃ x y, v = coord _ (a x + b y) := by
    obtain ⟨z,rfl⟩ := (coord (n+2)).surjective v
    obtain ⟨x,y,rfl⟩ := span z
    exact ⟨x,y,rfl⟩
  refine ⟨E,?_,?_⟩
  · intro g v
    obtain ⟨x,y,rfl⟩ := all v
    rw [matrixAct hf,act,ev,ev]
    exact Prod.ext (matrixAct he _ _).symm
      ((congrArg plane (matrixAct hd (c g.2) y).symm).trans (planeAct c hc _ _))
  · intro v w
    obtain ⟨x,y,rfl⟩ := all v
    obtain ⟨u,z,rfl⟩ := all w
    rw [ev,ev,pairing_coord (a x + b y) (a u + b z),inner_add_left,inner_add_right,inner_add_right,
      orth,show ⟪b y,a u⟫_ℝ = 0 from (real_inner_comm _ _).trans (orth u y),add_zero,zero_add,a.inner_map_map,b.inner_map_map]
    refine congrArg₂ (· + ·) (pairing_coord x u) ?_
    rw [← pairing_coord y z,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    change y 0 * z 0 - -y 1 * z 1 = ∑ i : Fin 2, star (y i) * z i
    simp [Fin.sum_univ_two]

/-- Evaluate an extended frame by letting the new group act on the vector
before applying the original evaluation. -/
theorem extendFrames {r : ℕ} {f : SpinActionSpec.SO r ≃* MatrixGroup.SO r}
    (hf : IsFrameEquiv f) {B : Specs.Geo0702.Core.Principal.PrincipalBundle G X P} {j : G →* MatrixGroup.SO r}
    (A : Change.Extension B j) {U : VBundle ℝ X} {m : U.Metric} (rank : U.rank = r)
    (ev : P → Std ℝ r → U.Total) (cont : Continuous (Function.uncurry ev))
    (act : ∀ p g v, ev (B.action.act p g) v = ev p ((j g).val.mulVec v))
    (lin : ∀ x p, B.proj p = x → ∃ e : Std ℝ r ≃ₗ[ℝ] U.E x,
      (∀ v, ev p v = ⟨x,e v⟩) ∧ ∀ v w, m.inner x (e v) (e w) = pairing v w) :
    Nonempty (C4_10.PositiveFrames A.bundle U m) := by
  let t : C((P × MatrixGroup.SO r) × Std ℝ r,U.Total) :=
    ⟨fun z => ev z.1.1 (z.1.2.val.mulVec z.2),
      cont.comp (continuous_fst.fst.prodMk
        ((continuous_subtype_val.comp continuous_fst.snd).matrix_mulVec continuous_snd))⟩
  have rel : ∀ x y, (Specs.Geo0702.Core.Principal.associatedSetoid B (Change.left j)).r x y → t.curry x = t.curry y := by
    rintro ⟨p,h⟩ ⟨q,k⟩ ⟨g,hp,hk⟩
    change q = B.action.act p g at hp
    change k = j g⁻¹ * h at hk
    ext v : 1
    change ev p (h.val.mulVec v) = ev q (k.val.mulVec v)
    rw [hp,hk,act,Matrix.mulVec_mulVec]
    change _ = ev p ((j g * (j g⁻¹ * h)).val.mulVec v)
    rw [map_inv,mul_inv_cancel_left]
  let T : C(Change.Total B j,C(Std ℝ r,U.Total)) :=
    ⟨Quotient.lift t.curry rel,t.curry.continuous.quotient_lift _⟩
  refine ⟨⟨rank,fun p v => T p v,T.uncurry.continuous,?_,?_⟩⟩
  · rintro ⟨p,h⟩ g v
    change T (A.bundle.action.act (Change.mk B j p h) g) v = _
    rw [A.act]
    exact congrArg (ev p) (Matrix.mulVec_mulVec v h.val g.val).symm
  · rintro x ⟨p,h⟩ hx
    obtain ⟨e,he,ie⟩ := lin x p ((A.proj p h).symm.trans hx)
    obtain ⟨d,hd,id⟩ := rotateFrame hf h
    refine ⟨d.trans e,?_,fun v w => (ie (d v) (d w)).trans (id v w)⟩
    intro v
    change ev p (h.val.mulVec v) = ⟨x,e (d v)⟩
    rw [hd,he]

/-- On the diagonal product, the two evaluations land over the same point.
The block representation therefore gives positive frames after extension. -/
theorem pairFrames {n : ℕ}
    {f : SpinActionSpec.SO (n+2) ≃* MatrixGroup.SO (n+2)} (hf : IsFrameEquiv f)
    {B : Specs.Geo0702.Core.Principal.PrincipalBundle (MatrixGroup.SO n) X P} {D : Specs.Geo0702.Core.Principal.PrincipalBundle Circle X Q}
    {U : VBundle ℝ X} {W : VBundle ℂ X} {m : U.Metric} {l : W.Metric}
    (b : C4_10.PositiveFrames B U m) (d : LineFrames D W l) (A : Change.Pair B D)
    {j : MatrixGroup.SO n × Circle →* MatrixGroup.SO (n+2)}
    (E : Std ℝ (n+2) ≃ₗ[ℝ] Std ℝ n × ℂ)
    (act : ∀ g v, E ((j g).val.mulVec v) =
      (g.1.val.mulVec (E v).1,(g.2 : ℂ) * (E v).2))
    (iso : ∀ v w, pairing (E v).1 (E w).1 + (star (E v).2 * (E w).2).re = pairing v w)
    (C : Change.Extension (Specs.Geo0702.Core.Principal.pullback A.bundle (fun x => (x,x))
      (continuous_id.prodMk continuous_id)) j) :
    Nonempty (C4_10.PositiveFrames C.bundle (U.sum W.underlyingReal) (sumMetric m l)) := by
  let F := Specs.Geo0702.Core.Principal.pullback A.bundle (fun x => (x,x)) (continuous_id.prodMk continuous_id)
  let T := Specs.Geo0702.Core.Principal.PullbackTotal A.bundle (fun x => (x,x))
  let p (z : T) := z.val.2.1
  let q (z : T) := z.val.2.2
  have basePair (z : T) : (B.proj (p z),D.proj (q z)) = (F.proj z,F.proj z) :=
    (A.proj _).symm.trans z.property.symm
  choose u hu iu using fun z : T => b.linear (F.proj z) (p z) (congrArg Prod.fst (basePair z))
  choose v hv iv using fun z : T => d.linear (F.proj z) (q z) (congrArg Prod.snd (basePair z))
  let S := U.sum W.underlyingReal
  let e (z : T) : Std ℝ (n+2) ≃ₗ[ℝ] S.E (F.proj z) :=
    E.trans ((u z).prodCongr ((v z).restrictScalars ℝ))
  let ev (z : T) (w : Std ℝ (n+2)) : S.Total := ⟨F.proj z,e z w⟩
  let diag := FiberBundle.Prod.isInducing_diag U.F U.E W.underlyingReal.F W.underlyingReal.E
  let proj : S.Total → U.Total × W.Total := fun s => (⟨s.1,s.2.1⟩,⟨s.1,s.2.2⟩)
  have eval (z w) : proj (ev z w) = (b.ev (p z) (E w).1,d.ev (q z) (E w).2) := by
    rw [hu,hv]
    rfl
  have rank : S.rank = n+2 := by
    change Module.finrank ℝ (U.F × W.F) = _
    rw [Module.finrank_prod,finrank_real_of_complex]
    change U.rank + 2 * W.rank = _
    rw [b.rank,d.rank,mul_one]
  refine extendFrames hf C rank ev ?_ ?_ ?_
  · apply diag.continuous_iff.mpr
    have cp : Continuous p := continuous_subtype_val.snd.fst
    have cq : Continuous q := continuous_subtype_val.snd.snd
    have ce := E.toLinearMap.continuous_of_finiteDimensional
    exact ((b.cont.comp ((cp.comp continuous_fst).prodMk (ce.fst.comp continuous_snd))).prodMk
      (d.cont.comp ((cq.comp continuous_fst).prodMk (ce.snd.comp continuous_snd)))).congr
        (fun z => (eval z.1 z.2).symm)
  · intro z g w
    have eq : (p (F.action.act z g),q (F.action.act z g)) =
        (B.action.act (p z) g.1,D.action.act (q z) g.2) := A.act _ _
    have inj : Function.Injective proj := by
      rintro ⟨x,a,b'⟩ ⟨y,c,d'⟩ h
      change ((⟨x,a⟩ : U.Total),(⟨x,b'⟩ : W.Total)) = (⟨y,c⟩,⟨y,d'⟩) at h
      cases h
      rfl
    apply inj
    have ep : p (F.action.act z g) = B.action.act (p z) g.1 := congrArg Prod.fst eq
    have eqd : q (F.action.act z g) = D.action.act (q z) g.2 := congrArg Prod.snd eq
    rw [eval,eval,ep,eqd,b.act,d.act,act]
  · intro x z hx
    subst x
    refine ⟨e z,fun _ => rfl,?_⟩
    intro w t
    change m.inner _ (u z (E w).1) (u z (E t).1) +
      (l.inner _ (v z (E w).2) (v z (E t).2)).re = _
    rw [iu,iv,iso]

theorem blockExtension {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r)
    {e : SpinActionSpec.SO n ≃* MatrixGroup.SO n} (he : IsFrameEquiv e)
    {f : SpinActionSpec.SO r ≃* MatrixGroup.SO r} (hf : IsFrameEquiv f)
    (i : SpinC n →* SpinGroup r) (hi : Continuous i)
    (j : MatrixGroup.SO n × Circle →* MatrixGroup.SO r)
    (comm : ∀ g, frameCover hr f (i g) = j (matrixJoint hn e g))
    (B : Specs.Geo0702.Core.Principal.PrincipalBundle (MatrixGroup.SO n × Circle) X P) :
    Nonempty (Change.Extension B j) := by
  obtain ⟨atlas,_,hs,_⟩ := Spin.smoothDoubleCover r hr f hf
  have cp : IsCoveringMap (matrixJoint hn e) := fun x =>
    (Spin.SpinCGroup.evenlyCovered hn he x).to_isEvenlyCovered_preimage
  have cq : IsCoveringMap (frameCover hr f) := fun x => (hs x).to_isEvenlyCovered_preimage
  let : IsTopologicalGroup (MatrixGroup.SO r) :=
    { continuous_mul := atlas.mul_continuous, continuous_inv := atlas.inv_continuous }
  apply Change.extension B j
  apply (cp.isOpenMap.isQuotientMap cp.continuous (matrixJoint_surjective hn e)).continuous_iff.mpr
  exact (cq.continuous.comp hi).congr comm

private theorem obstructionOfComparison (spin : C4_10.spinType) (wh : whitneyRealType.{0})
    (even : comparisonEvenType.{0}) (odd : comparisonOddType.{0}) : obstructionType := by
  intro μ ν n hn e he X P Q _ _ _ _ B D U W m l u w A
  let F := Specs.Geo0702.Core.Principal.pullback A.bundle (fun x => (x,x)) (continuous_id.prodMk continuous_id)
  have hr : 2 ≤ n+2 := by omega
  obtain ⟨f,hf⟩ := Spin.frameIdentification (n+2)
  obtain ⟨a,b,orth,span⟩ := splitSpace n
  obtain ⟨d,c,j,i,hd,hc,act,hi,comm,neg⟩ := jointBlock hn hr he hf a b orth span
  obtain ⟨E,hE,iso⟩ := splitCoordinates he hf hd a b orth span c hc j act
  obtain ⟨C⟩ := blockExtension hn hr he hf i hi j comm F
  obtain ⟨frames⟩ := pairFrames hf u w A E hE iso C
  obtain ⟨t,ht,et⟩ := Change.unitMap F j C
  have base (z) : C.bundle.proj (t z) = F.proj z := by
    rw [ht,C.proj]
  exact blockCriterion spin wh even odd μ ν U W (u.rank.symm ▸ hn) w.rank hn hr he hf
    i hi j comm neg F C.bundle t base et (sumMetric m l) frames

/-- For the specified pair of marked bundles, the joint obstruction is
the degree-two Whitney class of the orthogonal sum with the realified line. -/
theorem obstruction_conditional (spin : C4_10.spinType) : obstructionType :=
  obstructionOfComparison spin Characteristic.whitneyReal
    Characteristic.comparisonEven Characteristic.comparisonOdd

end JointTopology.Bundles.BJoint

theorem _root_.«JointTopology».«Bundles».«BJoint».«character» : _root_.«JointTopology».«Bundles».«BJoint».«characterType» :=
  @_root_.«JointTopology».«Bundles».«BJoint».«character_conditional»

theorem _root_.«JointTopology».«Bundles».«BJoint».«factors» : _root_.«JointTopology».«Bundles».«BJoint».«factorsType» :=
  @_root_.«JointTopology».«Bundles».«BJoint».«factors_conditional»

theorem _root_.«JointTopology».«Bundles».«BJoint».«extension» : _root_.«JointTopology».«Bundles».«BJoint».«extensionType» :=
  @_root_.«JointTopology».«Bundles».«BJoint».«extension_conditional»

theorem _root_.«JointTopology».«Bundles».«BJoint».«obstruction» : _root_.«JointTopology».«Bundles».«BJoint».«obstructionType» :=
  @_root_.«JointTopology».«Bundles».«BJoint».«obstruction_conditional» (@_root_.«JointTopology».«Bundles».«C4_10».«spin»)
