import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTwist
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_14
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_9
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SmoothDeterminant
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringLifting
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CapProducts
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.C4_10
open P202.Cellular P202Specs.CupProduct JointTopology.Characteristic
open Geo0702.SpinCoverSpec Specs.Geo0702.Core.Principal Frames Marked
open FrameEquivalence
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {G H X P : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace X] [TopologicalSpace P]

def relabel [IsTopologicalGroup H] (e : G ≃ₜ* H) (B : PrincipalBundle G X P) :
    PrincipalBundle H X P where
  group_topology := inferInstance
  proj := B.proj
  continuous_proj := B.continuous_proj
  action := ⟨fun p h => B.action.act p (e.symm h),
    fun p => by rw [map_one,B.action.act_one],
    fun p g h => by rw [map_mul,B.action.act_mul]⟩
  continuous_action := B.continuous_action.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
  proj_act p g := B.proj_act p _
  charts := Set.univ
  covers x := by
    obtain ⟨c,_,hx⟩ := B.covers x
    refine ⟨⟨c.baseSet,c.isOpen_baseSet,c.trivialization.trans
      ((Homeomorph.refl _).prodCongr e.toHomeomorph),c.over_base,?_⟩,Set.mem_univ _,hx⟩
    intro p g h
    change e (c.trivialization ⟨B.action.act p.val (e.symm g),h⟩).2 =
      e (c.trivialization p).2 * g
    rw [c.equivariant,map_mul,e.apply_symm_apply]

def relabelClasses [IsTopologicalGroup G] [IsTopologicalGroup H] (e : G ≃ₜ* H) :
    PrincipalClasses G X ≃ PrincipalClasses H X := by
  let f {A D : Type} [Group A] [Group D] [TopologicalSpace A] [TopologicalSpace D]
      [IsTopologicalGroup D] (a : A ≃ₜ* D) : PrincipalClasses A X → PrincipalClasses D X :=
    Quot.lift (fun L : PrincipalObject A X => pc (⟨_,relabel a L.bundle⟩ : PrincipalObject D X))
      (fun _ _ ⟨i⟩ => Quot.sound ⟨⟨i.toHomeomorph,i.over_base,fun p g => i.equivariant p (a.symm g)⟩⟩)
  refine ⟨f e,f e.symm,?_,?_⟩
  · refine Quot.ind fun L => Quot.sound ⟨⟨Homeomorph.refl _,fun _ => rfl,?_⟩⟩
    intro p g
    change L.bundle.action.act p (e.symm (e g)) = _
    rw [e.symm_apply_apply]
    rfl
  · refine Quot.ind fun L => Quot.sound ⟨⟨Homeomorph.refl _,fun _ => rfl,?_⟩⟩
    intro p g
    change L.bundle.action.act p (e (e.symm g)) = _
    rw [e.apply_symm_apply]
    rfl

open private JointTopology.Bundles.LineClass.metric JointTopology.Bundles.LineClass.framesOf
  JointTopology.Bundles.LineClass.linkIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineClass
open private JointTopology.Bundles.LineSpaces.two JointTopology.Bundles.LineSpaces.realDiscrete
  from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineSpaces

lemma lineClasses (X : Type) [TopologicalSpace X] [CWStructure X] :
    Nonempty (PrincipalClasses (isometryGroup ℝ 1) X ≃ HOne X) := by
  obtain ⟨_,c,_,hc,_⟩ := LineClass.realLines
  obtain ⟨sur,iso⟩ := hc.2 (X := X)
  choose V m hm L using fun A : PrincipalObject (isometryGroup ℝ 1) X =>
    ((frameEquivalence ℝ).1 1).2.1 A.bundle
  let f (A) := c (V A) (L A).some.rank
  have eq (A D) : f A = f D ↔ Nonempty (PrincipalIso A.bundle D.bundle) :=
    ((iso _ (L A).some.rank).1 _ (L D).some.rank).trans
      (JointTopology.Bundles.LineClass.linkIso (hm A) (hm D) (L A).some (L D).some)
  let F : PrincipalClasses (isometryGroup ℝ 1) X → HOne X :=
    Quot.lift f (fun A D => (eq A D).mpr)
  refine ⟨Equiv.ofBijective F ⟨?_,?_⟩⟩
  · refine Quot.ind fun A => Quot.ind fun D h => Quot.sound ((eq A D).mp h)
  · intro b
    obtain ⟨W,h,rfl⟩ := sur b
    obtain ⟨w⟩ := JointTopology.Bundles.LineClass.metric W
    obtain ⟨T,t,B,⟨J⟩⟩ := JointTopology.Bundles.LineClass.framesOf W w 1 h
    let A : PrincipalObject (isometryGroup ℝ 1) X := ⟨T,B⟩
    refine ⟨pc A, ((iso _ (L A).some.rank).1 W h).mpr ?_⟩
    exact (JointTopology.Bundles.LineClass.linkIso (hm A) rfl (L A).some J).mpr
      ⟨⟨Homeomorph.refl _,fun _ => rfl,fun _ _ => rfl⟩⟩

lemma centralCover {p : G →* H} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hc : ∀ s ∈ p.ker, ∀ t, Commute s t) : Central p := by
  refine ⟨fun a h => (hc a.val a.property h).eq,?_⟩
  intro g
  obtain ⟨s,rfl⟩ := hs g
  obtain ⟨d,hd,h⟩ := hp.isLocalHomeomorph s
  refine ⟨d.target,d.open_target,by rw [h]; exact d.map_source hd,
    ⟨fun z => d.symm z.val,d.continuousOn_symm.domRestrict⟩,?_⟩
  intro z
  change p (d.symm z.val) = _
  rw [h,d.right_inv z.property]

lemma transport {A S : Type*} [AddCommGroup A] (e : S ≃ A) :
    ∃ _ : AddAction A S, IsAddTorsor A S := by
  letI : AddAction A S := {
    vadd := fun a s => e.symm (a + e s)
    zero_vadd := fun s => by change e.symm (0 + e s) = s; simp
    add_vadd := fun a b s => by
      change e.symm (a + b + e s) = e.symm (a + e (e.symm (b + e s)))
      simp [add_assoc] }
  refine ⟨inferInstance,⟨e.symm 0⟩,fun x y => ?_⟩
  change ∃! a, e.symm (a + e x) = y
  simp only [Equiv.symm_apply_eq,← eq_sub_iff_add_eq]
  exact existsUnique_eq

lemma spinTorsor {r : ℕ} (hr : 2 ≤ r) {e : Geo0702.SpinActionSpec.SO r ≃* MatrixGroup.SO r}
    (he : IsFrameEquiv e) [CWStructure X] (B : PrincipalBundle (MatrixGroup.SO r) X P)
    (h : Nonempty (Lift (frameCover hr e) B)) :
    ∃ _ : AddAction (HOne X) (LiftClasses (frameCover hr e) B),
      IsAddTorsor (HOne X) (LiftClasses (frameCover hr e) B) := by
  let p := frameCover hr e
  obtain ⟨hp,hs,hn,_,hc,_⟩ := C4_8.spinDoubleCovers.1.2.2.2 r hr e he
  letI : DiscreteTopology p.ker := (hp 1).discreteTopology_fiber
  letI := JointTopology.Bundles.LineSpaces.realDiscrete
  let a : p.ker ≃ₜ* isometryGroup ℝ 1 :=
    { mulEquivOfPrimeCardEq hn JointTopology.Bundles.LineSpaces.two with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  obtain ⟨l⟩ := lineClasses X
  let u := (relabelClasses (X := X) a).trans l
  obtain ⟨_,_,⟨⟨x⟩,t⟩,_,_⟩ := Marked.torsor (centralCover hp hs hc) h
  let v : PrincipalClasses p.ker X ≃ LiftClasses p B :=
    Equiv.ofBijective (fun g => g • x) (by
      constructor
      · intro g k h'
        exact (t x (k • x)).unique h' rfl
      · exact fun y => (t x y).exists)
  exact transport (v.symm.trans u)

/-- The remaining obstruction comparison suffices uniformly in all ranks. -/
def ObstructionComparison : Prop :=
  ∀ (ν : NaturalCohomologyRing.{0,0} (ZMod 2)) (r : ℕ) (hr : 2 ≤ r)
    (e : Geo0702.SpinActionSpec.SO r ≃* MatrixGroup.SO r), IsFrameEquiv e →
    ∀ {X P : Type} [TopologicalSpace X] [CWStructure X] [TopologicalSpace P]
      (B : PrincipalBundle (MatrixGroup.SO r) X P) (V : VBundle ℝ X) (m : V.Metric),
      PositiveFrames B V m → (Nonempty (Lift (frameCover hr e) B) ↔ sw ν V 2 = 0)

lemma assemble (ob : ObstructionComparison) : spinType := by
  intro ν r hr e he X P _ _ _ B V m F
  exact ⟨ob ν r hr e he B V m F, spinTorsor hr he B⟩

end JointTopology.Bundles.C4_10

open P202Specs.CupProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JointTopology.Bundles.C4_10
open MvPolynomial

lemma uniqueTwo {D : ℕ → Type} [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod 2) (D i)]
    [DirectSum.GRing D] [DirectSum.GAlgebra (ZMod 2) D]
    {n : ℕ} (hn : 0 < n) (w : ∀ i : Fin n, D (i.val+2))
    (e : MvPolynomial (Fin n) (ZMod 2) ≃ₐ[ZMod 2] DirectSum ℕ D)
    (hw : ∀ i, e (X i) = DirectSum.of _ (i.val+2) (w i))
    (a : D 2) (ha : a ≠ 0) : a = w ⟨0,hn⟩ := by
  let W := w ⟨0,hn⟩
  let Good (p : MvPolynomial (Fin n) (ZMod 2)) : Prop := e p = 0 ∨
      e p = 1 ∨ (∃ i, e p = DirectSum.of D (i.val+2) (w i)) ∨
      ∃ (k : ℕ) (x : D k), 2 < k ∧ e p = DirectSum.of D k x
  have mono : ∀ s b, Good (monomial s b) := by
    apply MvPolynomial.induction_on_monomial
    · intro b
      unfold Good
      fin_cases b
      · left; exact (congrArg e (map_zero MvPolynomial.C)).trans (map_zero e)
      · right; left; exact (congrArg e (map_one MvPolynomial.C)).trans (map_one e)
    · intro p i ih
      unfold Good at *
      rw [map_mul,hw]
      rcases ih with h|h|⟨j,h⟩|⟨k,x,hk,h⟩
      · left; rw [h,zero_mul]
      · right; right; left; exact ⟨i,by rw [h,one_mul]⟩
      · right; right; right; rw [h,DirectSum.of_mul_of]; exact ⟨_,_,by omega,rfl⟩
      · right; right; right; rw [h,DirectSum.of_mul_of]; exact ⟨_,_,by omega,rfl⟩
  have low (p : MvPolynomial (Fin n) (ZMod 2)) : e p 2 = 0 ∨ e p 2 = W := by
    induction p using MvPolynomial.induction_on' with
    | monomial s b =>
      rcases mono s b with h|h|⟨i,h⟩|⟨k,x,hk,h⟩ <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inl (DirectSum.of_eq_of_ne 0 2 _ (by decide))
      · by_cases hi : i = ⟨0,hn⟩
        · subst i; exact Or.inr (DirectSum.of_eq_same _ _)
        · exact Or.inl (DirectSum.of_eq_of_ne _ _ _ (by intro h; apply hi; apply Fin.ext; simp; omega))
      · exact Or.inl (DirectSum.of_eq_of_ne _ _ _ (by omega))
    | add p q hp hq =>
      rw [map_add,DirectSum.add_apply]
      have ww : W + W = 0 := by
        simpa using (add_smul (1 : ZMod 2) 1 W).symm.trans
          (by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul])
      rcases hp with hp|hp <;> rcases hq with hq|hq <;> simp [hp,hq,ww]
  obtain ⟨p,hp⟩ := e.surjective (DirectSum.of D 2 a)
  have h := low p
  rw [hp,DirectSum.of_eq_same] at h
  exact h.resolve_left ha

end JointTopology.Bundles.C4_10

namespace JointTopology.Bundles.C4_10
open UniversalRings TorusLines Frames Specs.Geo0702.Core.Principal
open JointTopology.Characteristic Reduction Reductions

lemma universalTwo (ho : UniversalRings.orientedType)
    (μ : NaturalCohomologyRing.{0,0} (ZMod 2)) (n : ℕ) (hn : 0 < n) :
    ∃ (U : PrincipalBundle (isometryGroup ℝ (n+1)) (B ℝ (n+1)) (E ℝ (n+1)))
      (V : VBundle ℝ (B ℝ (n+1))) (m : V.Metric)
      (p : C(Space U (special ℝ (n+1)), B ℝ (n+1))),
      Standard U ∧ Nonempty (FrameEquivalence.Link (isometryGroup ℝ (n+1)).subtype U V (some m)) ∧
      ⇑p = JointTopology.Bundles.Reduction.proj U (special ℝ (n+1)) ∧
      ∀ a : H (ZMod 2) (TopCat.of (Space U (special ℝ (n+1)))) 2,
        a ≠ 0 ↔ a = hPullback (ZMod 2) (TopCat.ofHom p) 2 (sw μ V 2) := by
  obtain ⟨U,V,m,p,hU,hL,hp,_,e,he⟩ := (ho μ).2 n
  refine ⟨U,V,m,p,hU,hL,hp,?_⟩
  let Y := TopCat.of (Space U (special ℝ (n+1)))
  letI := (μ.ring Y).gradedRing
  letI := (μ.ring Y).algebra
  let w (i : Fin n) : H (ZMod 2) Y (i.val+2) :=
    Nat.one_mul (i.val+2) ▸ hPullback (ZMod 2) (TopCat.ofHom p) (1*(i.val+2)) (sw μ V (i.val+2))
  have hw (i : Fin n) : e (MvPolynomial.X i) = DirectSum.of _ (i.val+2) (w i) := by
    rw [he,μ.pullback_homogeneous]
    exact (show ∀ (j k : ℕ) (h : j = k) (z : H (ZMod 2) Y j),
      DirectSum.of _ j z = DirectSum.of (H (ZMod 2) Y) k (h ▸ z) from
        fun j k h z => by subst k; rfl) _ _ (Nat.one_mul _) _
  intro a
  change a ≠ 0 ↔ a = w ⟨0,hn⟩
  refine ⟨uniqueTwo hn w e hw a,?_⟩
  intro h hz
  have z := hw ⟨0,hn⟩
  rw [← h,hz,map_zero] at z
  exact MvPolynomial.X_ne_zero (R := ZMod 2) (⟨0,hn⟩ : Fin n)
    (e.injective (z.trans (map_zero e).symm))

end JointTopology.Bundles.C4_10

namespace JointTopology.Bundles.C4_10
open TorusLines Frames Specs.Geo0702.Core.Principal Reduction Reductions Topology
open CategoryTheory P202Specs.CohomologyPairs
lemma orientedModel {r : ℕ}
    (q : IsQuotientMap (Grass.orientedSpan : E ℝ r → Grass.Oriented r ⊤))
    (U : PrincipalBundle (isometryGroup ℝ r) (B ℝ r) (E ℝ r)) (hu : Standard U) :
    ∃ j : Space U (special ℝ r) ≃ₜ Grass.Oriented r ⊤,
      ∀ a, j (Quotient.mk _ a) = Grass.orientedSpan a := by
  have h (x y : E ℝ r) :
      (orbits U (special ℝ r)).r x y ↔ Grass.orientedSpan x = Grass.orientedSpan y := by
    change (∃ g : special ℝ r, U.action.act x g.val = y) ↔ _
    rw [hu.2.1]
    exact ⟨Quotient.sound (s := Grass.rotationRel r ⊤),Quotient.exact⟩
  have aux (R : Setoid (E ℝ r)) (hh : ∀ x y, R.r x y ↔ Grass.orientedSpan x = Grass.orientedSpan y) :
      ∃ j : Quotient R ≃ₜ Grass.Oriented r ⊤, ∀ a, j (Quotient.mk _ a) = Grass.orientedSpan a := by
    have hr : R = Setoid.ker Grass.orientedSpan := Setoid.ext hh
    subst R
    exact ⟨IsQuotientMap.homeomorph (f := (⟨_,q.continuous⟩ : C(E ℝ r,Grass.Oriented r ⊤))) q,
      fun _ => rfl⟩
  exact aux _ h

lemma pullComp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (a : H (ZMod 2) (TopCat.of Z) 2) :
    hPullback (ZMod 2) (TopCat.ofHom (g.comp f)) 2 a =
      hPullback (ZMod 2) (TopCat.ofHom f) 2 (hPullback (ZMod 2) (TopCat.ofHom g) 2 a) := by
  exact ConcreteCategory.congr_hom
    ((ordinaryCohomologyFunctor (ZMod 2) (ZMod 2) (2 : ℕ)).map_comp
      (TopCat.ofHom g).op (TopCat.ofHom f).op) a

lemma cancelHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (j : X ≃ₜ Y) (a : H (ZMod 2) (TopCat.of Y) 2) :
    hPullback (ZMod 2) (TopCat.ofHom (⟨j.symm,j.symm.continuous⟩ : C(Y,X))) 2
      (hPullback (ZMod 2) (TopCat.ofHom (⟨j,j.continuous⟩ : C(X,Y))) 2 a) = a := by
  rw [← pullComp,show (⟨j,j.continuous⟩ : C(X,Y)).comp (⟨j.symm,j.symm.continuous⟩ : C(Y,X)) = ContinuousMap.id Y from
    ContinuousMap.ext fun y => j.apply_symm_apply y]
  exact ConcreteCategory.congr_hom
    ((ordinaryCohomologyFunctor (ZMod 2) (ZMod 2) (2 : ℕ)).map_id (Opposite.op (TopCat.of Y))) a

end JointTopology.Bundles.C4_10
namespace JointTopology.Bundles.C4_10
open TorusLines Frames Specs.Geo0702.Core.Principal Reduction Reductions Topology
open JointTopology.Characteristic

lemma grassTwo (ho : UniversalRings.orientedType)
    (μ : NaturalCohomologyRing.{0,0} (ZMod 2)) (n : ℕ) (hn : 0 < n)
    (q : IsQuotientMap (Grass.orientedSpan : E ℝ (n+1) → Grass.Oriented (n+1) ⊤)) :
    ∃ (U : PrincipalBundle (isometryGroup ℝ (n+1)) (B ℝ (n+1)) (E ℝ (n+1)))
      (V : VBundle ℝ (B ℝ (n+1))) (m : V.Metric)
      (f : C(Grass.Oriented (n+1) ⊤, B ℝ (n+1))),
      Standard U ∧ Nonempty (FrameEquivalence.Link (isometryGroup ℝ (n+1)).subtype U V (some m)) ∧
      (∀ a, f (Grass.orientedSpan a) = Grass.spanMap a) ∧
      ∀ a : H (ZMod 2) (TopCat.of (Grass.Oriented (n+1) ⊤)) 2,
        a ≠ 0 ↔ a = hPullback (ZMod 2) (TopCat.ofHom f) 2 (sw μ V 2) := by
  obtain ⟨U,V,m,p,hU,hL,hp,h⟩ := universalTwo ho μ n hn
  obtain ⟨j,hj⟩ := orientedModel q U hU
  let g : C(_,_) := ⟨j,j.continuous⟩
  let t : C(_,_) := ⟨j.symm,j.symm.continuous⟩
  refine ⟨U,V,m,p.comp t,hU,hL,?_,?_⟩
  · intro a
    change p (j.symm (Grass.orientedSpan a)) = _
    rw [← hj,j.symm_apply_apply,hp]
    exact congrFun hU.1 a
  · intro a
    rw [pullComp]
    have inj : Function.Injective (hPullback (ZMod 2) (TopCat.ofHom t) 2) :=
      Function.LeftInverse.injective (g := hPullback (ZMod 2) (TopCat.ofHom g) 2) (cancelHomeo j.symm)
    have ca : hPullback (ZMod 2) (TopCat.ofHom t) 2 (hPullback (ZMod 2) (TopCat.ofHom g) 2 a) = a :=
      cancelHomeo j a
    conv => lhs; rw [← ca]
    conv => rhs; lhs; rw [← ca]
    rw [inj.eq_iff, Ne, map_eq_zero_iff _ inj, ← ne_eq]
    exact h _

end JointTopology.Bundles.C4_10
namespace JointTopology.Bundles.C4_10
open Geo0702.SpinCoverSpec Frames Matrix Topology
open scoped Matrix
variable {r : ℕ}

private def rotMatrix (g : Grass.rotationGroup r) := LinearMap.toMatrix' g.val.val.toLinearMap

private lemma rotEmbedding : IsEmbedding (rotMatrix (r := r)) := by
  have h : IsEmbedding (fun g : GeneralLinear ℝ r => LinearMap.toMatrix' g.toLinearMap) :=
    IsEmbedding.induced (LinearMap.toMatrix'.injective.comp LinearEquiv.toLinearMap_injective)
  exact (h.comp IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal

private lemma pairDot (x y : Std ℝ r) : pairing x y = x ⬝ᵥ y := by
  simp [pairing,dotProduct]

lemma matrixRotations (r : ℕ) :
    ∃ e : MatrixGroup.SO r ≃ₜ* Grass.rotationGroup r,
      ∀ g x, (e g).val.val x = g.val.mulVec x := by
  let f : MatrixGroup.SO r → Grass.rotationGroup r := fun g => by
    obtain ⟨ho,hd⟩ := mem_specialOrthogonalGroup_iff.mp g.property
    have h := (mem_orthogonalGroup_iff' _ _).mp ho
    have k := (mem_orthogonalGroup_iff _ _).mp ho
    let l := Matrix.toLin'OfInv h k
    refine ⟨⟨l,?_⟩,?_⟩
    · intro x y
      rw [pairDot,pairDot]
      change (g.val *ᵥ x) ⬝ᵥ (g.val *ᵥ y) = _
      rw [dotProduct_mulVec,vecMul_mulVec,h,vecMul_one]
    · change LinearEquiv.det l = 1
      rw [← Units.val_inj,LinearEquiv.coe_det,Units.val_one,← LinearMap.det_toMatrix']
      change (LinearMap.toMatrix' (Matrix.toLin' g.val)).det = 1
      rw [LinearMap.toMatrix'_toLin',hd]
  have mat (g) : rotMatrix (f g) = g.val := LinearMap.toMatrix'_toLin' _
  have sur : Function.Surjective f := by
    intro a
    have ortho : (rotMatrix a)ᵀ * rotMatrix a = 1 := by
      ext i j
      change pairing (a.val.val (Pi.single i 1)) (a.val.val (Pi.single j 1)) = _
      rw [a.val.property,pairDot,single_dotProduct,one_mul,Pi.single_apply,Matrix.one_apply]
    have det : (rotMatrix a).det = 1 := by
      have h : LinearEquiv.det a.val.val = 1 := a.property
      rw [← Units.val_inj,LinearEquiv.coe_det,Units.val_one] at h
      rw [rotMatrix,LinearMap.det_toMatrix',h]
    exact ⟨⟨rotMatrix a,mem_specialOrthogonalGroup_iff.mpr
      ⟨(mem_orthogonalGroup_iff' _ _).mpr ortho,det⟩⟩,rotEmbedding.injective (mat _)⟩
  let e : MatrixGroup.SO r ≃* Grass.rotationGroup r :=
    { Equiv.ofBijective f ⟨fun x y h => Subtype.ext
        ((mat x).symm.trans ((congrArg rotMatrix h).trans (mat y))),sur⟩ with
      map_mul' := by
        intro x y
        apply rotEmbedding.injective
        change rotMatrix (f (x*y)) = rotMatrix (f x * f y)
        rw [mat]
        exact (show rotMatrix (f x * f y) = rotMatrix (f x) * rotMatrix (f y) from
          LinearMap.toMatrix'_comp _ _).trans (by rw [mat,mat]; rfl) |>.symm }
  refine ⟨{ e with continuous_toFun := rotEmbedding.continuous_iff.mpr ?_,
                    continuous_invFun := ?_ },fun _ _ => rfl⟩
  · exact continuous_subtype_val.congr fun g => (mat g).symm
  · apply continuous_induced_rng.mpr
    apply rotEmbedding.continuous.congr
    intro a
    exact (congrArg rotMatrix (e.apply_symm_apply a)).symm.trans (mat _)

end JointTopology.Bundles.C4_10
namespace JointTopology.Bundles.C4_10
open TorusLines Frames Specs.Geo0702.Core.Principal FrameEquivalence
open Geo0702.SpinCoverSpec P202.Cellular
abbrev rotRep (r : ℕ) := (isometryGroup ℝ r).subtype.comp (Grass.rotationGroup r).subtype

lemma classified {r : ℕ}
    (U : PrincipalBundle (isometryGroup ℝ r) (B ℝ r) (E ℝ r)) (hU : Standard U)
    (W : VBundle ℝ (B ℝ r)) (m : W.Metric)
    (L : Link (isometryGroup ℝ r).subtype U W (some m))
    (f : C(Grass.Oriented r ⊤, B ℝ r)) (hf : ∀ a, f (Grass.orientedSpan a) = Grass.spanMap a)
    (D : PrincipalBundle (Grass.rotationGroup r) (Grass.Oriented r ⊤) (E ℝ r))
    (hd : D.proj = Grass.orientedSpan) (ha : D.action.act = fun a g => Grass.right a g.val)
    (univ : Grass.Models.Universal.{0} D)
    {X P : Type} [TopologicalSpace X] [CWStructure X] [TopologicalSpace P]
    (A : PrincipalBundle (MatrixGroup.SO r) X P) (V : VBundle ℝ X) (v : V.Metric)
    (F : PositiveFrames A V v)
    (e : MatrixGroup.SO r ≃ₜ* Grass.rotationGroup r)
    (he : ∀ g x, (e g).val.val x = g.val.mulVec x)
    (corr : Correspondence (isometryGroup ℝ r).subtype true) :
    letI := D.group_topology
    ∃ (g : C(X,Grass.Oriented r ⊤)) (l : Option (W.pullback (f.comp g)).Metric),
      l.isSome = true ∧
      Nonempty (PrincipalIso (relabel e A) (Specs.Geo0702.Core.Principal.pullback D g g.continuous)) ∧
      Nonempty (Link (rotRep r) (relabel e A) V (some v)) ∧
      Nonempty (Link (rotRep r) (Specs.Geo0702.Core.Principal.pullback D g g.continuous) (W.pullback (f.comp g)) l) := by
  letI := D.group_topology
  obtain ⟨g,i⟩ := (univ.1 X).2 (relabel e A)
  let k := f.comp g
  obtain ⟨l,hl,_,J,_⟩ := (corr.2 rfl L).2.2 k
  let t : PullbackTotal D g → PullbackTotal U k := fun a =>
    ⟨a.val,by
      change f (g a.val.1) = U.proj a.val.2
      exact (congrArg f (a.property.trans (congrFun hd _))).trans ((hf _).trans (congrFun hU.1 _).symm)⟩
  have ht : Continuous t := continuous_subtype_val.subtype_mk _
  refine ⟨g,l,hl,i,⟨F.rank,F.ev,F.cont,?_,F.linear⟩,
    ⟨J.rank,fun p => J.ev (t p), J.cont.comp ((ht.comp continuous_fst).prodMk continuous_snd),?_,
      fun x p h => J.linear x (t p) h⟩⟩
  · intro p a x
    change F.ev (A.action.act p (e.symm a)) x = F.ev p (a.val.val x)
    rw [F.act,← he,e.apply_symm_apply]
  · intro p a x
    have eq : t ((Specs.Geo0702.Core.Principal.pullback D g g.continuous).action.act p a) =
        (Specs.Geo0702.Core.Principal.pullback U k k.continuous).action.act (t p) a.val := by
      apply Subtype.ext
      exact Prod.ext rfl (show D.action.act p.val.2 a = U.action.act p.val.2 a.val by rw [ha,hU.2.1])
    rw [eq,J.act]
    rfl
end JointTopology.Bundles.C4_10
namespace JointTopology.Bundles.C4_10
open TorusLines Frames Specs.Geo0702.Core.Principal FrameEquivalence
open Geo0702.SpinCoverSpec P202.Cellular JointTopology.Characteristic Marked

/-- Remaining comparison with the obstruction of the connected double cover.
There is no characteristic class in this statement. -/
def GrassObstruction : Prop :=
  ∀ {r : ℕ} (hr : 2 ≤ r) (e : Geo0702.SpinActionSpec.SO r ≃* MatrixGroup.SO r), IsFrameEquiv e →
    ∀ (D : PrincipalBundle (Grass.rotationGroup r) (Grass.Oriented r ⊤) (E ℝ r)),
      D.proj = Grass.orientedSpan → D.action.act = (fun a g => Grass.right a g.val) →
      NumerablePrincipal D → Grass.Models.Universal.{0} D →
      ∀ b : MatrixGroup.SO r ≃ₜ* Grass.rotationGroup r,
      (∀ g x, (b g).val.val x = g.val.mulVec x) →
      letI := D.group_topology
      ∃ a : H (ZMod 2) (TopCat.of (Grass.Oriented r ⊤)) 2, a ≠ 0 ∧
      ∀ {X P : Type} [TopologicalSpace X] [CWStructure X] [TopologicalSpace P]
        (A : PrincipalBundle (MatrixGroup.SO r) X P) (g : C(X,Grass.Oriented r ⊤)),
        Nonempty (PrincipalIso (relabel b A) (Specs.Geo0702.Core.Principal.pullback D g g.continuous)) →
        (Nonempty (Lift (frameCover hr e) A) ↔ hPullback (ZMod 2) (TopCat.ofHom g) 2 a = 0)

lemma reduce (ho : UniversalRings.orientedType) (ob : GrassObstruction)
    (models : Grass.Models.modelsType.{0}) (quot : Grass.Charts.orientedQuotientType)
    (corr : FrameEquivalence.statement) (real : Characteristic.realType.{0})
    (invariant : ∀ (ν : NaturalCohomologyRing.{0,0} (ZMod 2)) {X : Type} [TopologicalSpace X]
      {V W : VBundle ℝ X}, 2 ≤ V.rank → V.rank = W.rank → V.Iso W → sw ν V 2 = sw ν W 2)
    (toVector : ∀ {r : ℕ} {X P Q : Type} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]
      {A : PrincipalBundle (Grass.rotationGroup r) X P} {D : PrincipalBundle (Grass.rotationGroup r) X Q}
      {V W : VBundle ℝ X} {m : Option V.Metric} {l : Option W.Metric},
      Link (rotRep r) A V m → Link (rotRep r) D W l → m.isSome = l.isSome → PrincipalIso A D →
      Nonempty (V.Iso W)) : ObstructionComparison := by
  intro ν r hr e he X P _ _ _ A V v F
  cases r with
  | zero => omega
  | succ n =>
    obtain ⟨U,W,m,f,hU,⟨L⟩,hf,hw⟩ := grassTwo ho ν n (by omega) (quot _ (by omega)).2
    obtain ⟨D,hd,ha,nd,ud⟩ := models.2.2.2.2.2.2.2 (n+1) (by omega)
    obtain ⟨b,hb⟩ := matrixRotations (n+1)
    obtain ⟨a,hne,criterion⟩ := ob hr e he D hd ha nd ud b hb
    obtain ⟨g,l,hl,⟨i⟩,⟨J⟩,⟨K⟩⟩ :=
      classified U hU W m L f hf D hd ha ud A V v F b hb ((corr ℝ).1 _).2
    obtain ⟨j⟩ := toVector J K hl.symm i
    have same := invariant ν (show 2 ≤ V.rank by rw [F.rank]; exact hr)
      (J.rank.trans K.rank.symm) j
    have nat : sw ν (W.pullback (f.comp g)) 2 =
        hPullback (ZMod 2) (TopCat.ofHom (f.comp g)) 2 (sw ν W 2) :=
      (real ν W).2.2.2.2.2 _ 2
    rw [criterion A g ⟨i⟩,(hw a).mp hne,same,nat,pullComp]
end JointTopology.Bundles.C4_10

namespace JointTopology.Bundles.C4_10
open JointTopology.Characteristic JointTopology.ProjectiveFormula
variable {X : Type} [TopologicalSpace X]
  (ν : NaturalCohomologyRing.{0,0} (ZMod 2))

private lemma readTwo (V : VBundle ℝ X) (hr : 2 ≤ V.rank)
    (L : Fin V.rank → VBundle ℝ X) (hl : SplitFormula V L ν (d := 1) (fun z => z 0))
    (readCoeff : ∀ {A : Type} [Ring A] {n : ℕ} (a : Fin n → A) (i : Fin n),
      (relation n a).coeff i.val = a i) :
    letI := (ν.ring (TopCat.of X)).gradedRing
    DirectSum.of (H (ZMod 2) (TopCat.of X)) 2 (sw ν V 2) =
      (((List.finRange V.rank).map fun j =>
        Polynomial.X + Polynomial.C (DirectSum.of (H (ZMod 2) (TopCat.of X)) 1
          (sw ν (L j) 1))).prod : Polynomial (HStar (ZMod 2) (TopCat.of X))).coeff (V.rank-2) := by
  letI := (ν.ring (TopCat.of X)).gradedRing
  let i : Fin V.rank := ⟨V.rank-2,by omega⟩
  unfold SplitFormula at hl
  rw [← hl,readCoeff _ i]
  simp only [sw,classes,show (2 : ℕ) ≠ 0 by decide,↓reduceDIte,hr,liftCoeff,i]
  have tr (n k : ℕ) (h : n = k) (x : H (ZMod 2) (TopCat.of X) n) :
      DirectSum.of (H (ZMod 2) (TopCat.of X)) k (h ▸ x) = DirectSum.of _ n x := by subst k; rfl
  exact tr _ _ _ _

lemma swIso {V W : VBundle ℝ X} (hr : 2 ≤ V.rank) (he : V.rank = W.rank)
    (real : Characteristic.realType.{0}) (split : splitRealType.{0})
    (readCoeff : ∀ {A : Type} [Ring A] {n : ℕ} (a : Fin n → A) (i : Fin n),
      (relation n a).coeff i.val = a i)
    (changeIso : ∀ {Y : Type} [TopologicalSpace Y] (p : C(Y,X)),
      (V.pullback p).Iso (W.pullback p))
    (detect : ∃ (Y : Type) (_ : TopologicalSpace Y) (p : C(Y,X)), (∀ k, Function.Injective (hPullback (ZMod 2) (TopCat.ofHom p) k)) ∧
      ∃ L : Fin (W.pullback p).rank → VBundle ℝ Y, Nonempty (LineSplitting (W.pullback p) L)) :
    sw ν V 2 = sw ν W 2 := by
  obtain ⟨Y,t,p,hp,L,⟨d⟩⟩ := detect
  apply hp 2
  have nat (A : VBundle ℝ X) : hPullback (ZMod 2) (TopCat.ofHom p) 2 (sw ν A 2) =
      sw ν (A.pullback p) 2 := ((real ν A).2.2.2.2.2 p 2).symm
  rw [nat,nat]
  let u : Fin (V.pullback p).rank ≃ Fin (W.pullback p).rank := finCongr he
  let M := L ∘ u
  let s : LineSplitting (V.pullback p) M := {
    rank := fun j => d.rank (u j)
    coord := fun y => ((changeIso p).equiv y).trans
      ((d.coord y).trans (LinearEquiv.piCongrLeft' ℝ (fun j => (L j).E y) u.symm))
    continuous := fun j => (d.continuous (u j)).comp (changeIso p).continuous }
  letI := (ν.ring (TopCat.of Y)).gradedRing
  apply DirectSum.of_injective (β := H (ZMod 2) (TopCat.of Y)) 2
  rw [readTwo ν (V.pullback p) hr M (split ν _ _ s) readCoeff,
    readTwo ν (W.pullback p) (he ▸ hr : 2 ≤ W.rank) L (split ν _ _ d) readCoeff]
  let b (A : VBundle ℝ Y) : Polynomial (HStar (ZMod 2) (TopCat.of Y)) :=
    Polynomial.X + Polynomial.C (DirectSum.of _ 1 (sw ν A 1))
  have eq (n k : ℕ) (e : n = k) (a : Fin k → VBundle ℝ Y) :
      (((List.finRange n).map fun j => b (a (finCongr e j))).prod).coeff (n-2) =
      (((List.finRange k).map fun j => b (a j)).prod).coeff (k-2) := by subst k; rfl
  exact eq _ _ he L
end JointTopology.Bundles.C4_10

namespace JointTopology.Bundles.C4_10
open FrameEquivalence JointTopology.Characteristic Frames
open private JointTopology.Characteristic.relation_coefficient from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_14
open private JointTopology.Bundles.LineClass.change from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineClass

/-- Reduction to the nonzero obstruction class on the oriented Grassmannian. -/
lemma ofGrassObstruction (ho : UniversalRings.orientedType) (ob : GrassObstruction) : spinType := by
  apply assemble
  apply reduce ho ob Grass.Models.models Grass.Charts.orientedQuotient frameEquivalence
    Characteristic.real
  · intro ν X _ V W hr he i
    exact swIso ν hr he Characteristic.real Characteristic.splitReal
      JointTopology.Characteristic.relation_coefficient
      (fun p => JointTopology.Bundles.LineClass.change i p) (detecting_lines W)
  · intro r X P Q _ _ _ A D V W m l J K h i
    obtain ⟨v,_⟩ := J.toVector K h i
    exact ⟨v.toIso⟩

end JointTopology.Bundles.C4_10

namespace JointTopology.Bundles.C4_10.Coefficients
open P202Specs.SingularChains P202Specs.CohomologyPairs CategoryTheory HomologicalComplex
open scoped Simplicial
variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (Y : TopCat.{0})
abbrev Cx := ordinaryCochains R M Y
abbrev evalAt (n : ℕ) : (Cx R M Y).X (n : ℤ) ≃ₗ[R] (Simplex Y n → M) :=
  (ordinaryCochainsEquiv R M Y n).trans (Finsupp.llift M R R _).symm

abbrev Z := (Cx R M Y).cycles 2
abbrev value (z : Z R M Y) := evalAt R M Y 2 ((Cx R M Y).iCycles 2 z)
abbrev classOf (z : Z R M Y) := (Cx R M Y).homologyπ 2 z

def FaceRule : Prop :=
  ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (Y : TopCat.{0})
    (n : ℕ) (a : (Cx R M Y).X (n : ℤ)) (s : Simplex Y (n+1)),
    evalAt R M Y (n+1) ((Cx R M Y).d n (↑(n+1 : ℕ)) a) s =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • evalAt R M Y n a (face i s)

lemma zeroTest (rule : FaceRule) (z : Z R M Y) :
    classOf R M Y z = 0 ↔ ∃ b : Simplex Y 1 → M,
      ∀ s : Simplex Y 2, (∑ i : Fin 3, (-1 : ℤ)^i.val • b (face i s)) = value R M Y z s := by
  change ((Cx R M Y).sc 2).homologyπ z = 0 ↔ _
  rw [P202.CupProduct.shortComplex_homologyπ_eq_zero_iff]
  change (∃ x : (Cx R M Y).X (((ComplexShape.down ℤ).symm).prev 2),
    (Cx R M Y).d _ 2 x = (Cx R M Y).iCycles 2 z) ↔ _
  rw [((ComplexShape.down ℤ).symm).prev_eq' (show ((ComplexShape.down ℤ).symm).Rel 1 2 by simp)]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨evalAt R M Y 1 x,fun s => (rule R M Y 1 x s).symm.trans
      (congrArg (fun t => evalAt R M Y 2 t s) hx)⟩
  · rintro ⟨b,hb⟩
    refine ⟨(evalAt R M Y 1).symm b,(evalAt R M Y 2).injective ?_⟩
    funext s
    exact (rule R M Y 1 _ s).trans (by rw [LinearEquiv.apply_symm_apply]; exact hb s)

lemma convertCycle (rule : FaceRule) {S N : Type} [CommRing S] [AddCommGroup N] [Module S N]
    (e : M ≃+ N) (z : Z R M Y) :
    ∃ u : Z S N Y, ∀ s, value S N Y u s = e (value R M Y z s) := by
  let x := (evalAt S N Y 2).symm (e ∘ value R M Y z)
  have hz : (Cx R M Y).d 2 (((ComplexShape.down ℤ).symm).next 2) ((Cx R M Y).iCycles 2 z) = 0 :=
    congrArg (fun f => f z) ((Cx R M Y).sc 2).iCycles_g
  have hn := ((ComplexShape.down ℤ).symm).next_eq' (show ((ComplexShape.down ℤ).symm).Rel 2 3 by simp)
  rw [hn] at hz
  have hx : (Cx S N Y).d 2 3 x = 0 := by
    apply (evalAt S N Y 3).injective
    rw [map_zero]
    funext s
    refine (rule S N Y 2 x s).trans ?_
    simp only [x,LinearEquiv.apply_symm_apply,Function.comp_apply,← map_zsmul,← map_sum]
    rw [← rule R M Y 2 ((Cx R M Y).iCycles 2 z) s]
    change e (evalAt R M Y 3 ((Cx R M Y).d 2 3 _) s) = 0
    rw [hz,map_zero]; exact map_zero e
  let L := (Cx S N Y).sc 2
  let b : L.moduleCatLeftHomologyData.K := ⟨x,by
    change (Cx S N Y).d 2 (((ComplexShape.down ℤ).symm).next 2) x = 0
    rwa [hn]⟩
  have he : (Cx S N Y).iCycles 2 (L.moduleCatCyclesIso.inv b) = x :=
    congrArg (fun f => f b) L.moduleCatCyclesIso_inv_iCycles
  refine ⟨L.moduleCatCyclesIso.inv b,fun s => ?_⟩
  unfold value
  rw [he]
  exact congrFun ((evalAt S N Y 2).apply_symm_apply _) s

lemma testTransport (rule : FaceRule) {S N : Type} [CommRing S] [AddCommGroup N] [Module S N]
    (e : M ≃+ N) (z : Z R M Y) (u : Z S N Y)
    (h : ∀ s, value S N Y u s = e (value R M Y z s)) :
    classOf R M Y z = 0 ↔ classOf S N Y u = 0 := by
  rw [zeroTest _ _ _ rule, zeroTest _ _ _ rule]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨e ∘ b,fun s => ?_⟩
    rw [h,← hb,map_sum]
    simp only [Function.comp_apply,map_zsmul]
  · rintro ⟨b,hb⟩
    refine ⟨e.symm ∘ b,fun s => ?_⟩
    apply e.injective
    rw [← h,← hb,map_sum]
    simp only [Function.comp_apply,map_zsmul,AddEquiv.apply_symm_apply]

variable {Y} {X : TopCat.{0}}

lemma pullRep (f : X ⟶ Y) (z : Z R M Y) :
    ∃ w : Z R M X, classOf R M X w =
        ((ordinaryCohomologyFunctor R M 2).map f.op).hom (classOf R M Y z) ∧
      ∀ s, value R M X w s = value R M Y z ((TopCat.toSSet.map f).app (.op ⦋2⦌) s) := by
  let m := (ordinaryCochainFunctor R M).map f.op
  refine ⟨cyclesMap m 2 z,congrArg (fun g => g z) (homologyπ_naturality m 2).symm,?_⟩
  intro s
  have h : (Cx R M X).iCycles 2 (cyclesMap m 2 z) = m.f 2 ((Cx R M Y).iCycles 2 z) :=
    congrArg (fun g => g z) (cyclesMap_i m 2)
  unfold value
  rw [h]
  let l : (ordinaryComplex R R Y).X 2 →ₗ[R] M := (Cx R M Y).iCycles 2 z
  exact congrArg l ((P202.CapProducts.ordinary_chainMap_inv R f 2 (Finsupp.single s 1)).trans
    (congrArg (fun c => (ordinaryNonnegativeIso R R Y 2).inv c)
      (P202.SingularChains.chainMap_single R R f 2 s 1)))

lemma changeBase (rule : FaceRule) {S N : Type} [CommRing S] [AddCommGroup N] [Module S N]
    (e : M ≃+ N) (a : ordinaryCohomology R M Y 2) :
    ∃ b : ordinaryCohomology S N Y 2, (a = 0 ↔ b = 0) ∧
      ∀ {T : TopCat.{0}} (f : T ⟶ Y),
        ((ordinaryCohomologyFunctor R M 2).map f.op).hom a = 0 ↔
          ((ordinaryCohomologyFunctor S N 2).map f.op).hom b = 0 := by
  have onto : Function.Surjective (classOf R M Y) := (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨z,rfl⟩ := onto a
  obtain ⟨u,h⟩ := convertCycle R M Y rule (S := S) e z
  refine ⟨_,testTransport R M Y rule e z u h,?_⟩
  intro T f
  obtain ⟨v,hv,ev⟩ := pullRep R M f z
  obtain ⟨w,hw,ew⟩ := pullRep S N f u
  rw [← hv,← hw]
  exact testTransport R M T rule e v w (fun s => by rw [ew,ev,h])
end JointTopology.Bundles.C4_10.Coefficients
namespace JointTopology.Bundles.C4_10
open TorusLines Frames Specs.Geo0702.Core.Principal FrameEquivalence
open Geo0702.SpinCoverSpec P202.Cellular JointTopology.Characteristic Marked
open P202Specs.CohomologyPairs

abbrev F₂ := ULift.{0} (ZMod 2)

/-- Absolute cohomology formulation on the join model. -/
def MilnorObstruction : Prop :=
  ∀ {r : ℕ} (hr : 2 ≤ r) (e : Geo0702.SpinActionSpec.SO r ≃* MatrixGroup.SO r), IsFrameEquiv e →
    let G := MatrixGroup.SO r
    ∃ (Q : PrincipalBundle G (BG G) (EG G)) (a : ordinaryCohomology ℤ F₂ (TopCat.of (BG G)) 2),
      Q.proj = EG.proj ∧ Q.action = EG.action G ∧ NumerablePrincipal Q ∧ a ≠ 0 ∧
      ∀ {X P : Type} [TopologicalSpace X] [CWStructure X] [TopologicalSpace P]
        (A : PrincipalBundle G X P) (g : C(X,BG G)),
        Nonempty (PrincipalIso A (Specs.Geo0702.Core.Principal.pullback Q g g.continuous)) →
        (Nonempty (Lift (frameCover hr e) A) ↔
          ((ordinaryCohomologyFunctor ℤ F₂ 2).map (TopCat.ofHom g).op).hom a = 0)

lemma relabelNum {G H X P : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace P] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) (B : PrincipalBundle G X P) (h : NumerablePrincipal B) :
    NumerablePrincipal (relabel e B) := by
  obtain ⟨I,U,hu,hc⟩ := h
  refine ⟨I,U,hu,fun i => ?_⟩
  obtain ⟨c,hi⟩ := hc i
  refine ⟨⟨c.baseSet,c.isOpen_baseSet,c.trivialization.trans
    ((Homeomorph.refl _).prodCongr e.toHomeomorph),c.over_base,?_⟩,hi⟩
  intro p g h
  change e (c.trivialization ⟨B.action.act p.val (e.symm g),h⟩).2 =
      e (c.trivialization p).2 * g
  rw [c.equivariant,map_mul,e.apply_symm_apply]

lemma transfer {r : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    [IsTopologicalGroup (MatrixGroup.SO r)] [IsTopologicalGroup (Grass.rotationGroup r)]
    (D : PrincipalBundle (Grass.rotationGroup r) (Grass.Oriented r ⊤) (E ℝ r))
    (b : MatrixGroup.SO r ≃ₜ* Grass.rotationGroup r)
    (Q : PrincipalBundle (MatrixGroup.SO r) (BG (MatrixGroup.SO r)) (EG (MatrixGroup.SO r)))
    (f : C(Grass.Oriented r ⊤,BG (MatrixGroup.SO r)))
    (j : PrincipalIso (relabel b.symm D) (Specs.Geo0702.Core.Principal.pullback Q f f.continuous))
    (A : PrincipalBundle (MatrixGroup.SO r) X P) (g : C(X,Grass.Oriented r ⊤))
    (i : PrincipalIso (relabel b A) (Specs.Geo0702.Core.Principal.pullback D g g.continuous)) :
    Nonempty (PrincipalIso A (Specs.Geo0702.Core.Principal.pullback Q (f.comp g) (f.comp g).continuous)) := by
  let l (x : P) := (i.toHomeomorph x).val.2
  let k (x : P) := (j.toHomeomorph (l x)).val.2
  have ok (x : P) : f (g (A.proj x)) = Q.proj (k x) := by
    have h : g (A.proj x) = D.proj (l x) :=
      (congrArg g (i.over_base x).symm).trans (i.toHomeomorph x).property
    exact (congrArg f (h.trans (j.over_base (l x)).symm)).trans (j.toHomeomorph (l x)).property
  let a : C(P,PullbackTotal Q (f.comp g)) :=
    ⟨fun x => ⟨(A.proj x,k x),ok x⟩,
      (A.continuous_proj.prodMk (continuous_subtype_val.comp (j.toHomeomorph.continuous.comp
        (continuous_subtype_val.comp i.toHomeomorph.continuous).snd)).snd).subtype_mk _⟩
  have hl (x t) : l (A.action.act x t) = D.action.act (l x) (b t) := by
    have h := i.equivariant x (b t)
    change i.toHomeomorph (A.action.act x (b.symm (b t))) = _ at h
    rw [b.symm_apply_apply] at h
    exact congrArg (fun z => z.val.2) h
  have hk (x t) : k (A.action.act x t) = Q.action.act (k x) t := by
    unfold k
    rw [hl]
    exact congrArg (fun z => z.val.2) (j.equivariant (l x) t)
  exact ⟨(Associated.iso A (Specs.Geo0702.Core.Principal.pullback Q (f.comp g) (f.comp g).continuous)
    ⟨a,fun _ => rfl,fun x t => Subtype.ext (Prod.ext (A.proj_act x t) (hk x t))⟩).choose⟩

lemma ofMilnor (ob : MilnorObstruction) (rule : Coefficients.FaceRule)
    (universal : ∀ (r : ℕ), 1 ≤ r →
      ∀ D : PrincipalBundle (MatrixGroup.SO r) (Grass.Oriented r ⊤) (E ℝ r),
        NumerablePrincipal D → Grass.Models.Universal.{0} D) : GrassObstruction := by
  intro r hr e he D _ _ nd _ b _
  letI := D.group_topology
  obtain ⟨Q,a,hq,ha,nq,hne,test⟩ := ob hr e he
  letI := Q.group_topology
  have un := universal r (by omega) (relabel b.symm D) (relabelNum _ _ nd)
  obtain ⟨⟨f,⟨j⟩⟩,hf⟩ := un.2 Q hq ha nq
  obtain ⟨μ,hμ⟩ := (hf f ⟨j⟩).2 (ZMod 2)
  obtain ⟨c,hc,hp⟩ := Coefficients.changeBase ℤ F₂ rule (S := ZMod 2)
    (N := ZMod 2) AddEquiv.ulift a
  have hn : hPullback (ZMod 2) (TopCat.ofHom f) 2 c ≠ 0 := by
    intro hz
    apply hne
    apply hc.mpr
    apply DirectSum.of_injective (β := H (ZMod 2) (TopCat.of (BG (MatrixGroup.SO r)))) 2
    apply hμ.1
    rw [μ.pullback_homogeneous,hz,map_zero,map_zero,map_zero]
  refine ⟨_,hn,?_⟩
  rintro X P _ _ _ A g ⟨i⟩
  rw [test A (f.comp g) (transfer D b Q f j A g i),← pullComp]
  exact hp _
end JointTopology.Bundles.C4_10

namespace JointTopology.Bundles.C4_10
open Geo0702.SpinCoverSpec Geo0702.CliffordSpec
open Geo0702.Core.Frames Geo0702.Spin.SmoothDeterminant
open private groupOfCharts cayleyAtlas_compatible from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open private coverManifold coverLieGroup coverMap_smooth coverMap_inverse from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SmoothDeterminant
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

lemma spinLie {r : ℕ} (hr : 2 ≤ r) (e : Geo0702.SpinActionSpec.SO r ≃* MatrixGroup.SO r)
    (he : IsFrameEquiv e) :
    ∃ (S : Manifold (MatrixGroup.dim r) .euclidean (SpinGroup r))
      (R : Manifold (MatrixGroup.dim r) .euclidean (MatrixGroup.SO r)),
      Nonempty (LieStructure S) ∧ Nonempty (LieStructure R) ∧
      ConnectedSpace (SpinGroup r) ∧ ConnectedSpace (MatrixGroup.SO r) ∧
      P202Specs.Topology.Covering (frameCover hr e) := by
  obtain ⟨A,⟨T⟩,_,hc⟩ := C4_8.spinDoubleCovers.1.2.2.1 r hr e he
  obtain ⟨hp,hs,_⟩ := C4_8.spinDoubleCovers.1.2.2.2 r hr e he
  let R := A.manifold
  let H : LieStructure R := groupOfCharts R A.chart A.center A.maximal_eq
    (cayleyAtlas_compatible A) A.mul_continuous A.inv_continuous A.mul_smooth A.inv_smooth
  letI : T2Space (SpinGroup r) := T.manifold.topologicalManifold.hausdorff
  letI : SecondCountableTopology (SpinGroup r) := T.manifold.topologicalManifold.secondCountable
  letI : IsTopologicalGroup (SpinGroup r) := {
    continuous_mul := T.mul_continuous
    continuous_inv := T.inv_continuous }
  let h := hp.isLocalHomeomorph
  let S := coverManifold R h
  let K : LieStructure S := coverLieGroup H (frameCover hr e)
    (coverMap_smooth R h) (coverMap_inverse R h)
  have := hs.pathConnectedSpace hp.continuous
  exact ⟨S,R,⟨K⟩,⟨H⟩,inferInstance,inferInstance,
    (P202.Topology.coveringBridge _ _ _).mpr ⟨hp,hs⟩⟩
end JointTopology.Bundles.C4_10

namespace JointTopology.Bundles.C4_10
open Geo0702.SpinCoverSpec Geo0702.CliffordSpec
open C4_9.Spec P202Specs.Topology Specs.Geo0702.Core.Principal
open Homotopy.HUniversal.Spec BCoverClass.Spec
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

lemma milnor (lifting : C4_9.Spec.result.{0})
    (inj : ∀ {X : Type} [TopologicalSpace X] (x : X),
      Function.Injective (fun a : cohom F.{0} 1 x => ordinaryClass a))
    (num : ∀ {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
      (Q : PrincipalBundle G (BG G) (EG G)),
      Q.proj = EG.proj → Q.action = EG.action G → NumerablePrincipal Q) :
    MilnorObstruction := by
  intro r hr e he
  obtain ⟨S,R,⟨s⟩,⟨t⟩,c,d,hp⟩ := spinLie hr e he
  obtain ⟨hc,_,hcard,_⟩ := C4_8.spinDoubleCovers.1.2.2.2 r hr e he
  let p : ContinuousMonoidHom (SpinGroup r) (MatrixGroup.SO r) :=
    ⟨frameCover hr e,hc.continuous⟩
  let x : EG (SpinGroup r) :=
    ⟨Finsupp.single 1 1,fun i => by simp [Finsupp.single_apply]; split <;> simp,
      by simp,fun _ _ => 1⟩
  obtain ⟨P,Q,D,L,q,χ,h,cP,cQ,a,hP,aP,hQ,aQ,hq,lP,lQ,hL,hs,hk,hn,hnat,heval,ha,hz,diag,test⟩ :=
    lifting _ _ S R s t p hp hcard x
  letI : T2Space (MatrixGroup.SO r) := R.topologicalManifold.hausdorff
  refine ⟨Q,ordinaryClass a,hQ,aQ,num Q hQ aQ,?_,?_⟩
  · intro h0
    apply ha
    apply inj _
    exact h0.trans (map_zero (HomologicalComplex.homologyMap
      (P202Specs.CohomologyPairs.relativeToAbsolute ℤ F.{0}
        (P202Specs.RelativeFundamentalClass.boundaryPair (BG (MatrixGroup.SO r))
          {Q.proj (EG.map p x)})) 2).hom).symm
  · intro X Z _ _ _ B g i
    exact ((test X Z B).2 g i).2
end JointTopology.Bundles.C4_10

namespace JointTopology.Bundles.C4_10
open Geo0702.SpinCoverSpec
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem spin_conditional (ho : UniversalRings.orientedType) : spinType := by
  apply ofGrassObstruction ho
  apply ofMilnor (milnor C4_9.lifting C4_9.forgetInjective C4_9.universalNum)
  · intro R M _ _ _ Y n a s
    exact LineClass.Change.read_d R M Y n a s
  · intro r hr D nd
    letI := (Grass.Charts.orientedT2 r hr).2
    letI : T2Space (MatrixGroup.SO r) := inferInstance
    exact Grass.Models.universal_of_weak D nd (Grass.weakStiefel ℝ r)
end JointTopology.Bundles.C4_10

theorem _root_.«JointTopology».«Bundles».«C4_10».«spin» : _root_.«JointTopology».«Bundles».«C4_10».«spinType» :=
  @_root_.«JointTopology».«Bundles».«C4_10».«spin_conditional» (@_root_.«JointTopology».«Bundles».«UniversalRings».«oriented»)
