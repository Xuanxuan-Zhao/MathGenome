import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorRanks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorDerived

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec ThomLevels Block JointTopology.Bundles.Grass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {B : BU} {P Q U : Base B} {A : Utower} {R : ThomRingSpec.Ring A}
  {r s t : ℕ}

namespace OrderedBlocks

lemma support_base {x : P.X} {y : Q.X} {a : A.level r} {b : A.level s}
    (h : r = s) (ha : Supports P A r x a) (hb : Supports Q A s y b)
    (hn : b ≠ A.pt s) (e : R.act (finCongr h) a = b) : P.f x = Q.f y := by
  subst s
  change R.act (Equiv.refl _) a = b at e
  rw [R.id] at e
  subst a
  obtain ⟨N,c,v,hc,ec⟩ := ha.resolve_left hn
  obtain ⟨J,d,w,hd,ed⟩ := hb.resolve_left hn
  have k : extendPlane le_top (spanMap c) = extendPlane le_top (spanMap d) := by
    apply (Plane.mk.injEq ..).mpr
    exact congrArg (fun a : Utotal r (N+J) => a.base.space) (ThomRing.common A (ec.symm.trans ed))
  exact hc.trans ((congrArg (B.tower.inc _) k).trans hd.symm)

lemma nonzero {a : A.level r} {b : A.level s}
    {x : P.X} {y : Q.X} {z : C(P.X × Q.X,B.Space)}
    (p : Placed R P Q r s z) (ha : Supports P A r x a) (hb : Supports Q A s y b)
    (na : a ≠ A.pt r) (nb : b ≠ A.pt s) :
    R.mul r s a b ≠ A.pt (r+s) := by
  obtain ⟨N,M,L,c,d,g,i,hc,hd,_,_,mul⟩ := p x y
  obtain ⟨v,rfl⟩ := coords hc ha na
  obtain ⟨w,rfl⟩ := coords hd hb nb
  rw [mul]
  exact ThomRing.rep_ne A _ _

/-- Associativity of the ambient multiplication also determines the classifying
map. Use non-infinite vectors to recover the base of the output. -/
theorem triple {z : C(P.X × Q.X,B.Space)} {k : C(Q.X × U.X,B.Space)}
    {l : C((P.X × Q.X) × U.X,B.Space)} {m : C(P.X × Q.X × U.X,B.Space)}
    (p : Placed R P Q r s z) (q : Placed R Q U s t k)
    (j : Placed R (target P Q z) U (r+s) t l)
    (n : Placed R P (target Q U k) r (s+t) m)
    (x : P.X) (y : Q.X) (u : U.X) : l ((x,y),u) = m (x,y,u) := by
  obtain ⟨N,M,_,a,b,_,_,ha,hb,_⟩ := p x y
  obtain ⟨_,L,_,_,c,_,_,_,hc,_⟩ := q y u
  have i : Supports P A r x (A.rep a 0) := .inr ⟨N,a,0,ha,rfl⟩
  have v : Supports Q A s y (A.rep b 0) := .inr ⟨M,b,0,hb,rfl⟩
  have w : Supports U A t u (A.rep c 0) := .inr ⟨L,c,0,hc,rfl⟩
  have h := q.compatible _ _ _ _ v w
  exact support_base (R := R) (Nat.add_assoc r s t)
    (j.compatible _ _ _ _ (p.compatible _ _ _ _ i v) w)
    (n.compatible _ _ _ _ i h)
    (nonzero n i h (ThomRing.rep_ne A _ _)
      (nonzero q v w (ThomRing.rep_ne A _ _) (ThomRing.rep_ne A _ _))) (R.assoc _ _ _ _ _ _)

lemma unit_support (B : BU) (R : ThomRingSpec.Ring A) :
    Supports (point B) A 0 () (R.η 0 (OnePoint.some 0)) := by
  obtain ⟨a,_,h⟩ := R.standard 0
  refine .inr ⟨0,a,0,?_,h 0⟩
  apply (frameZero B).trans
  apply congrArg (B.tower.inc 0)
  apply (Plane.mk.injEq ..).mpr
  change LinearMap.range (ThomRing.first ℂ 0).eval = LinearMap.range a.eval
  congr 1
  exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero,map_zero]

lemma right_one (R : ThomRingSpec.Ring A) (x : A.level r) :
    R.mul r 0 x (R.η 0 (OnePoint.some 0)) = x := by
  have e : (finAddFlip : Fin (0+r) ≃ Fin (r+0)) = finCongr (Nat.zero_add r) := by
    ext ⟨i,hi⟩
    rw [finAddFlip_apply_mk_right (Nat.zero_le i)]
    rfl
  rw [← R.symm,e]
  exact R.one r x

theorem left {z : C(Unit × P.X,B.Space)} (p : Placed R (point B) P 0 r z)
    (x : P.X) : z ((),x) = P.f x := by
  obtain ⟨_,N,_,_,b,_,_,_,hb,_⟩ := p () x
  have i : Supports P A r x (A.rep b 0) := .inr ⟨N,b,0,hb,rfl⟩
  exact support_base (R := R) (Nat.zero_add r) (p.compatible _ _ _ _ (unit_support B R) i)
    i (ThomRing.rep_ne A _ _) (R.one _ _)

theorem right {z : C(P.X × Unit,B.Space)} (p : Placed R P (point B) r 0 z)
    (x : P.X) : z (x,()) = P.f x := by
  obtain ⟨N,_,_,a,_,_,_,ha,_⟩ := p x ()
  have i : Supports P A r x (A.rep a 0) := .inr ⟨N,a,0,ha,rfl⟩
  have h := p.compatible _ _ _ _ i (unit_support B R)
  rw [right_one] at h
  exact support_base (R := R) (Nat.add_zero r) h i (ThomRing.rep_ne A _ _) (R.id _ _)

end OrderedBlocks

variable (F : BottSystem B) (M : Realization B) (w : M.Invariance)
open SquareFilling

section Paths
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem paths_square (h : Fills C(X,B.Space)) {a b : C(X,B.Space)}
    (d e : ContinuousMap.Homotopy a b) :
    ∃ H : d.toContinuousMap.Homotopy e.toContinuousMap,
      (∀ t x, H (t,0,x) = a x) ∧ (∀ t x, H (t,1,x) = b x) := by
  obtain ⟨v,hb,ht,hl,hr⟩ := fourSides h (.const _ a) d.toContinuousMap.curry
    e.toContinuousMap.curry b (ContinuousMap.ext d.apply_zero).symm
    (ContinuousMap.ext e.apply_zero).symm (ContinuousMap.ext d.apply_one)
    (ContinuousMap.ext e.apply_one)
  exact ⟨⟨⟨fun p => v (p.1,p.2.1) p.2.2,
    (v.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).eval continuous_snd.snd⟩,
    fun p => DFunLike.congr_fun (hl p.1) p.2,fun p => DFunLike.congr_fun (hr p.1) p.2⟩,
    fun t x => DFunLike.congr_fun (hb t) x,fun t x => DFunLike.congr_fun (ht t) x⟩

lemma fillsProduct {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (h : Fills C(X,C(Y,B.Space))) : Fills C(X × Y,B.Space) := by
  intro k f
  let e : C(X × Y,B.Space) ≃ₜ C(X,C(Y,B.Space)) := Homeomorph.curry
  obtain ⟨g,hg⟩ := h k (ContinuousMap.comp ⟨e,e.continuous⟩ f)
  exact ⟨ContinuousMap.comp ⟨e.symm,e.symm.continuous⟩ g,
    fun t => (congrArg e.symm (hg t)).trans (e.symm_apply_apply (f t))⟩

include F in
theorem fillsTriple (a b c i j k : ℕ) :
    Fills C(Plane ℂ a ↑i × Plane ℂ b ↑j × Plane ℂ c ↑k,B.Space) := by
  let := grassT2 a i
  let := grassT2 b j
  let := grassT2 c k
  let := Schubert.compact_planes ℂ a i
  let := Schubert.compact_planes ℂ b j
  let := Schubert.compact_planes ℂ c k
  exact fillsProduct (grass (.const _ B.pt)
    (fillsProduct (grass (.const _ B.pt) (grass B.pt (oddExtension B F) c k) b j)) a i)

end Paths

section Unit
variable {F} {z : C(P.X × Q.X,B.Space)}
include w in
lemma transport_unique [CompactSpace P.X] [CompactSpace Q.X]
    (h : Fills C(P.X × Q.X,B.Space)) (d e : ContinuousMap.Homotopy z (box F P Q).f) :
    sumIso M w d = sumIso M w e := by
  obtain ⟨H,l,r⟩ := paths_square h d e
  exact sumIso_square F M w d e H l r

/-- Reverse a prescribed trace to obtain a comparison going from the block to
the stable sum. The time reversal is used only on the cylinder. -/
def leftBlockTrace (F : BottSystem B) {z : C(Unit × P.X,B.Space)} (p : Placed R (point B) P 0 r z) :
    ContinuousMap.Homotopy z (box F (point B) P).f :=
  (show ContinuousMap.Homotopy (box F (point B) P).f z from
    ⟨leftPath F P,fun _ => (F.units.1 _).1,fun x =>
      (F.units.1 _).2.2.1.trans (OrderedBlocks.left p x.2).symm⟩).symm

def rightBlockTrace (F : BottSystem B) {z : C(P.X × Unit,B.Space)} (p : Placed R P (point B) r 0 z) :
    ContinuousMap.Homotopy z (box F P (point B)).f :=
  (show ContinuousMap.Homotopy (box F P (point B)).f z from
    ⟨rightPath F P,fun _ => (F.units.1 _).2.1,fun x =>
      (F.units.1 _).2.2.2.trans (OrderedBlocks.right p x.1).symm⟩).symm

def leftProjection {z : C(Unit × P.X,B.Space)} (p : Placed R (point B) P 0 r z) :
    Over (target (point B) P z) P :=
  ⟨.snd,fun x => (OrderedBlocks.left p x.2).symm⟩

def rightProjection {z : C(P.X × Unit,B.Space)} (p : Placed R P (point B) r 0 z) :
    Over (target P (point B) z) P :=
  ⟨.fst,fun x => (OrderedBlocks.right p x.1).symm⟩

lemma leftBlockTrace_cancel (F : BottSystem B) {z : C(Unit × P.X,B.Space)}
    (p : Placed R (point B) P 0 r z) :
    (sumIso M w (leftBlockTrace F p)).hom ≫ (leftTransport M F w P).hom =
      M.arrow (leftProjection p) := by
  let d := leftBlockTrace F p
  let j : Over (pathBase d.toContinuousMap) (pathBase (leftPath F P)) :=
    ⟨⟨fun t => (unitInterval.symm t.1,t.2),by fun_prop⟩,fun _ => rfl⟩
  let i : Over _ (atTime (leftPath F P) 1) :=
    (show Over (target (point B) P z) _ from ⟨.id _,fun x => (leftEnd F P).over x |>.symm.trans
      ((leftProjection p).over x)⟩)
  obtain ⟨a,ha⟩ := extendFace M w (leftPath F P) 1 (M.arrow (leftEnd F P))
  have l : (lastFace d).thenMap j = leftStart F P := by
    apply overExt
    intro x
    exact Prod.ext (by change unitInterval.symm 1 = 0; simp) rfl
  have k := arrowSquare M (firstFace d) j i (face (leftPath F P) 1)
    (fun x => Prod.ext (by change unitInterval.symm 0 = 1; simp) rfl)
  rw [leftTransport_eq M F w P a ha,← l,arrowThen,← Category.assoc,
    ← Category.assoc,sumIso_face,k,Category.assoc,ha,← arrowThen]
  rfl

lemma rightBlockTrace_cancel (F : BottSystem B) {z : C(P.X × Unit,B.Space)}
    (p : Placed R P (point B) r 0 z) :
    (sumIso M w (rightBlockTrace F p)).hom ≫ (rightTransport M F w P).hom =
      M.arrow (rightProjection p) := by
  let d := rightBlockTrace F p
  let j : Over (pathBase d.toContinuousMap) (pathBase (rightPath F P)) :=
    ⟨⟨fun t => (unitInterval.symm t.1,t.2),by fun_prop⟩,fun _ => rfl⟩
  let i : Over _ (atTime (rightPath F P) 1) :=
    (show Over (target P (point B) z) _ from ⟨.id _,fun x => (rightEnd F P).over x |>.symm.trans
      ((rightProjection p).over x)⟩)
  obtain ⟨a,ha⟩ := extendFace M w (rightPath F P) 1 (M.arrow (rightEnd F P))
  have l : (lastFace d).thenMap j = rightStart F P := by
    apply overExt
    intro x
    exact Prod.ext (by change unitInterval.symm 1 = 0; simp) rfl
  have k := arrowSquare M (firstFace d) j i (face (rightPath F P) 1)
    (fun x => Prod.ext (by change unitInterval.symm 0 = 1; simp) rfl)
  rw [rightTransport_eq M F w P a ha,← l,arrowThen,← Category.assoc,
    ← Category.assoc,sumIso_face,k,Category.assoc,ha,← arrowThen]
  rfl
end Unit

section Assoc
variable {z : C(P.X × Q.X,B.Space)} {k : C(Q.X × U.X,B.Space)}
    {l : C((P.X × Q.X) × U.X,B.Space)} {m : C(P.X × Q.X × U.X,B.Space)}
    (p : Placed R P Q r s z) (q : Placed R Q U s t k)
    (j : Placed R (target P Q z) U (r+s) t l)
    (n : Placed R P (target Q U k) r (s+t) m)

def rebracket (p : Placed R P Q r s z) (q : Placed R Q U s t k)
    (j : Placed R (target P Q z) U (r+s) t l)
    (n : Placed R P (target Q U k) r (s+t) m) :
    Over (target (box F P Q) U l) (target P (box F Q U) m) :=
  ⟨⟨fun x => (x.1.1,x.1.2,x.2),by fun_prop⟩,
    fun x => (OrderedBlocks.triple p q j n _ _ _).symm⟩

/-- Two paths comparing the ordered triple with the two stable sums give
the same arrow into the prescribed associator cylinder. -/
theorem assocTransportOfSquare
    (d : ContinuousMap.Homotopy l (box F (box F P Q) U).f)
    (e : ContinuousMap.Homotopy m (box F P (box F Q U)).f)
    (sq : C(I × I × P.X × Q.X × U.X,B.Space))
    (hb : ∀ t x, sq (0,t,x) = assocPath F P Q U (t,x))
    (ht : ∀ t x, sq (1,t,x) = m x)
    (hl : ∀ t x, sq (t,0,x) = d (unitInterval.symm t,(x.1,x.2.1),x.2.2))
    (hr : ∀ t x, sq (t,1,x) = e (unitInterval.symm t,x)) :
    (sumIso M w d).hom ≫ M.arrow (assocLeft F P Q U) =
      M.arrow (rebracket F p q j n) ≫ (sumIso M w e).hom ≫ M.arrow (assocRight F P Q U) := by
  let b : Over (pathBase (assocPath F P Q U)) (pathBase sq) :=
    ⟨sliceAt _ 0,fun x => hb x.1 x.2⟩
  let i₀ : Over (pathBase d.toContinuousMap) (pathBase sq) :=
    ⟨⟨fun x => (unitInterval.symm x.1,0,x.2.1.1,x.2.1.2,x.2.2),by fun_prop⟩,fun x => by
      refine (hl (unitInterval.symm x.1) (x.2.1.1,x.2.1.2,x.2.2)).trans ?_
      change d (unitInterval.symm (unitInterval.symm x.1),x.2) = d x
      simp⟩
  let i₁ : Over (pathBase e.toContinuousMap) (pathBase sq) :=
    ⟨⟨fun x => (unitInterval.symm x.1,1,x.2),by fun_prop⟩,fun x => by
      refine (hr (unitInterval.symm x.1) x.2).trans ?_
      change e (unitInterval.symm (unitInterval.symm x.1),x.2) = e x
      simp⟩
  have u := arrowSquare M (assocLeft F P Q U) b (lastFace d) i₀
    (fun _ => Prod.ext (by change 0 = unitInterval.symm 1; simp) rfl)
  have u' := arrowSquare M (assocRight F P Q U) b (lastFace e) i₁
    (fun _ => Prod.ext (by change 0 = unitInterval.symm 1; simp) rfl)
  have : IsIso (M.arrow b) := w b (sectionWeak _ 0)
  apply (cancel_mono (M.arrow b)).mp
  have he : (sumIso (P := P) (Q := box F Q U) (F := F) M w e).hom ≫ M.arrow (lastFace (P := P) (Q := box F Q U) (F := F) e) ≫ M.arrow i₁ =
      M.arrow (firstFace (P := P) (Q := box F Q U) (F := F) e) ≫ M.arrow i₁ := by rw [← Category.assoc,sumIso_face]
  rw [Category.assoc,u,← Category.assoc,sumIso_face,Category.assoc,Category.assoc,u',
    he,← arrowThen,← arrowThen,← arrowThen]
  refine overHomotopy M ⟨⟨fun x => (1,x.1,x.2.1.1,x.2.1.2,x.2.2),by fun_prop⟩,
      fun _ => Prod.ext (by change 1 = unitInterval.symm 0; simp) rfl,
      fun _ => Prod.ext (by change 1 = unitInterval.symm 0; simp) rfl⟩ ?_
  intro t x
  exact (ht t (x.1.1,x.1.2,x.2)).trans
    ((rebracket F p q j n).over x)

/-- Pull a finite chart square back before passing to the Thom category.
The three parameter spaces here need only be Hausdorff. -/
theorem assocTransportPull {S T V : Base B}
    [CompactSpace S.X] [CompactSpace T.X] [CompactSpace V.X]
    (h : Fills C(S.X × T.X × V.X,B.Space))
    {l' : C((S.X × T.X) × V.X,B.Space)} {m' : C(S.X × T.X × V.X,B.Space)}
    (eq : ∀ x y z, l' ((x,y),z) = m' (x,y,z))
    (d' : ContinuousMap.Homotopy l' (box F (box F S T) V).f)
    (e' : ContinuousMap.Homotopy m' (box F S (box F T V)).f)
    (u : Over P S) (b : Over Q T) (c : Over U V)
    (d : ContinuousMap.Homotopy l (box F (box F P Q) U).f)
    (e : ContinuousMap.Homotopy m (box F P (box F Q U)).f)
    (hd : ∀ t x y z, d (t,(x,y),z) = d' (t,(u.g x,b.g y),c.g z))
    (he : ∀ t x y z, e (t,x,y,z) = e' (t,u.g x,b.g y,c.g z)) :
    (sumIso M w d).hom ≫ M.arrow (assocLeft F P Q U) =
      M.arrow (rebracket F p q j n) ≫ (sumIso M w e).hom ≫ M.arrow (assocRight F P Q U) := by
  let X := S.X × T.X × V.X
  let a : C(I × S.X × T.X × V.X,B.Space) :=
    ⟨fun x => d' (unitInterval.symm x.1,(x.2.1,x.2.2.1),x.2.2.2),by fun_prop⟩
  obtain ⟨v,hb,ht,hl,hr⟩ := fourSides h (assocPath F S T V).curry a.curry
    e'.symm.toContinuousMap.curry m'
    (ContinuousMap.ext fun x => by
      change F.associator (0,_,_,_) = d' (unitInterval.symm 0,_,_)
      rw [unitInterval.symm_zero,d'.apply_one]
      exact (F.assoc.1 _ _ _).1)
    (ContinuousMap.ext fun x => ((F.assoc.1 _ _ _).2.trans (e'.symm.apply_zero x).symm))
    (ContinuousMap.ext fun x => by
      change d' (unitInterval.symm 1,_,_) = _
      rw [unitInterval.symm_one,d'.apply_zero]
      exact eq _ _ _)
    (ContinuousMap.ext e'.symm.apply_one)

  let g : C(P.X × Q.X × U.X,X) :=
    ⟨fun x => (u.g x.1,b.g x.2.1,c.g x.2.2),by fun_prop⟩
  let sq : C(I × I × P.X × Q.X × U.X,B.Space) :=
    ⟨fun x => v (x.2.1,x.1) (g x.2.2),
     (v.continuous.comp (continuous_snd.fst.prodMk continuous_fst)).eval
       (g.continuous.comp continuous_snd.snd)⟩
  refine assocTransportOfSquare F M w p q j n d e sq ?_ ?_ ?_ ?_
  · intro t x
    refine (DFunLike.congr_fun (hb t) (g x)).trans ?_
    exact congrArg (fun a => F.associator (t,a))
      (Prod.ext (u.over _) (Prod.ext (b.over _) (c.over _)))
  · intro t x
    refine (DFunLike.congr_fun (ht t) (g x)).trans ?_
    exact (e'.apply_zero (g x)).symm.trans
      ((he 0 x.1 x.2.1 x.2.2).symm.trans (e.apply_zero x))
  · intro t x
    exact (DFunLike.congr_fun (hl t) (g x)).trans (hd _ _ _ _).symm
  · intro t x
    exact (DFunLike.congr_fun (hr t) (g x)).trans (he _ _ _ _).symm

/-- Two paths comparing the ordered triple with the two stable sums give
the same arrow into the prescribed associator cylinder. -/
theorem assocTransport [CompactSpace P.X] [CompactSpace Q.X] [CompactSpace U.X]
    (h : Fills C(P.X × Q.X × U.X,B.Space))
    (d : ContinuousMap.Homotopy l (box F (box F P Q) U).f)
    (e : ContinuousMap.Homotopy m (box F P (box F Q U)).f) :
    (sumIso M w d).hom ≫ M.arrow (assocLeft F P Q U) =
      M.arrow (rebracket F p q j n) ≫ (sumIso M w e).hom ≫ M.arrow (assocRight F P Q U) := by
  exact assocTransportPull F M w p q j n h (OrderedBlocks.triple p q j n) d e
    (.id P) (.id Q) (.id U) d e (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

end Assoc

lemma fillsHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : Fills Y) : Fills X := by
  intro n f
  obtain ⟨g,hg⟩ := h n (ContinuousMap.comp ⟨e,e.continuous⟩ f)
  exact ⟨ContinuousMap.comp ⟨e.symm,e.symm.continuous⟩ g,
    fun x => (congrArg e.symm (hg x)).trans (e.symm_apply_apply (f x))⟩

/-- In a Grassmann chart the unit calculation is independent of which block
comparison homotopy is chosen. -/
theorem left_chart (G : FiniteChartBase B) {z : C(Unit × G.base.X,B.Space)}
    (p : Placed R (point B) G.base 0 r z)
    (d : ContinuousMap.Homotopy z (box F (point B) G.base).f) :
    (sumIso M w d).hom ≫ (leftTransport M F w G.base).hom =
      M.arrow (leftProjection p) := by
  let : CompactSpace G.base.X := Schubert.compact_planes ℂ G.m G.N
  have h : Fills C(Unit × G.base.X,B.Space) :=
    fillsHomeo ((Homeomorph.uniqueProd Unit G.base.X).arrowCongr (Homeomorph.refl _))
      (grass B.pt (oddExtension B F) G.m G.N)
  rw [transport_unique (P := point B) (Q := G.base) (F := F) (z := z) M w h d (leftBlockTrace F p)]
  exact leftBlockTrace_cancel M w F p

theorem right_chart (G : FiniteChartBase B) {z : C(G.base.X × Unit,B.Space)}
    (p : Placed R G.base (point B) r 0 z)
    (d : ContinuousMap.Homotopy z (box F G.base (point B)).f) :
    (sumIso M w d).hom ≫ (rightTransport M F w G.base).hom =
      M.arrow (rightProjection p) := by
  let : CompactSpace G.base.X := Schubert.compact_planes ℂ G.m G.N
  have h : Fills C(G.base.X × Unit,B.Space) :=
    fillsHomeo ((Homeomorph.prodUnique G.base.X Unit).arrowCongr (Homeomorph.refl _))
      (grass B.pt (oddExtension B F) G.m G.N)
  rw [transport_unique (P := G.base) (Q := point B) (F := F) (z := z) M w h d (rightBlockTrace F p)]
  exact rightBlockTrace_cancel M w F p


namespace OrderedBlocks
open OrderedSmash

def unitEntry (B : BU) (R : ThomRingSpec.Ring A) : level (point B) A 0 :=
  ThomFunctorSpec.mk _ _ _ () (R.η 0 (OnePoint.some 0)) (unit_support B R)

lemma unitEntry_eq (B : BU) (R : ThomRingSpec.Ring A) :
    unitEntry B R = ThomFunctorSpec.mk (point B) A 0 () (Augmentation.zeroVector A)
      (.inr ⟨_,ThomRing.first ℂ 0,0,frameZero B,rfl⟩) := by
  have ne : R.η 0 (OnePoint.some 0) ≠ A.pt 0 := by
    obtain ⟨a,_,h⟩ := R.standard 0
    rw [h]
    exact ThomRing.rep_ne A _ _
  obtain ⟨v,hv⟩ := fixedFiber (frameZero B) A _ (unit_support B R) ne
  apply OrderedSmash.Transition.mk_eq rfl
  exact hv.trans (congrArg (A.rep (ThomRing.first ℂ 0)) (Subsingleton.elim v 0))

lemma mapEntry {u : Over P Q} {f : BasedMap (level P A r) (level Q A r)}
    (hf : actsAt u f) (e : r = s) {x : P.X} {y : Q.X} {a : A.level r} {b : A.level s}
    {h : Supports P A r x a} {k : Supports Q A s y b}
    (eq : u.g x = y) (v : R.act (finCongr e) a = b) :
    castSpace (congrArg (level Q A) e) (f (ThomFunctorSpec.mk P A r x a h)) =
      ThomFunctorSpec.mk Q A s y b k := by
  subst s
  change R.act (Equiv.refl _) a = b at v
  rw [R.id] at v
  obtain ⟨_,h'⟩ := hf x a h
  change f _ = _
  rw [h']
  exact OrderedSmash.Transition.mk_eq eq v

lemma leftLevel {z : C(Unit × P.X,B.Space)} (p : Placed R (point B) P 0 r z)
    {f : BasedMap (level (target (point B) P z) A (0+r)) (level P A (0+r))}
    (hf : actsAt (leftProjection p) f) (x : level P A r) :
    castSpace (congrArg (level P A) (Nat.zero_add r))
      (f (Block.pair p.compatible (unitEntry B R) x)) = x := by
  induction x using Quot.inductionOn with
  | _ x =>
    rcases x with ⟨⟨x,a⟩,h⟩|u
    · exact mapEntry (R := R) hf (Nat.zero_add r) (x := ((),x))
        (h := p.compatible _ _ _ _ (unit_support B R) h) (k := h) rfl (R.one r a)
    · cases u
      exact (congrArg (castSpace (congrArg (level P A) (Nat.zero_add r))) f.point_eq).trans (BasedMap.point_eq _)

lemma rightLevel {z : C(P.X × Unit,B.Space)} (p : Placed R P (point B) r 0 z)
    {f : BasedMap (level (target P (point B) z) A r) (level P A r)}
    (hf : actsAt (rightProjection p) f) (x : level P A r) :
    f (Block.pair p.compatible x (unitEntry B R)) = x := by
  induction x using Quot.inductionOn with
  | _ x =>
    rcases x with ⟨⟨x,a⟩,h⟩|u
    · exact mapEntry (R := R) hf (Nat.add_zero r) (x := (x,()))
        (h := p.compatible _ _ _ _ h (unit_support B R)) (k := h) rfl
        ((R.id r _).trans (right_one R a))
    · cases u
      exact f.point_eq

lemma tripleLevel {z : C(P.X × Q.X,B.Space)} {k : C(Q.X × U.X,B.Space)}
    {l : C((P.X × Q.X) × U.X,B.Space)} {m : C(P.X × Q.X × U.X,B.Space)}
    (p : Placed R P Q r s z) (q : Placed R Q U s t k)
    (j : Placed R (target P Q z) U (r+s) t l)
    (n : Placed R P (target Q U k) r (s+t) m)
    {f : BasedMap (level (target (box F P Q) U l) A (r+s+t))
      (level (target P (box F Q U) m) A (r+s+t))}
    (hf : actsAt (rebracket F p q j n) f)
    (x : level P A r) (y : level Q A s) (u : level U A t) :
    castSpace (congrArg (level (target P (box F Q U) m) A) (Nat.add_assoc r s t))
      (f (Block.pair (P := target P Q z) (Q := U) (z := l) j.compatible (Block.pair p.compatible x y) u)) =
    Block.pair (P := P) (Q := target Q U k) (z := m) n.compatible x (Block.pair q.compatible y u) := by
  have zero : castSpace (congrArg (level (target P (box F Q U) m) A) (Nat.add_assoc r s t))
      (f (level _ _ _).point) = (level _ _ _).point := by
    rw [f.point_eq]
    exact BasedMap.point_eq _
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y =>
      induction u using Quot.inductionOn with
      | _ u =>
        rcases x with ⟨⟨x,a⟩,hx⟩|_ <;> rcases y with ⟨⟨y,b⟩,hy⟩|_ <;>
          rcases u with ⟨⟨u,c⟩,hu⟩|_ <;> try exact zero
        exact mapEntry (R := R) hf (Nat.add_assoc r s t)
          (h := j.compatible _ _ _ _ (p.compatible _ _ _ _ hx hy) hu)
          (k := n.compatible _ _ _ _ hx (q.compatible _ _ _ _ hy hu)) rfl (R.assoc _ _ _ a b c)

end OrderedBlocks
end IndexGeometry.TOP05.ThomFunctor.Exterior

namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec Block ThomLevels OrderedBlocks
open OrthogonalSpec OrthogonalComparison ConvolutionSpec Enriched EnrichedSpec
open HomotopicalAlgebra JointTopology.Homotopy
open _root_.IndexGeometry.TOP05.Convolution
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace DayUnit
open Generator
variable {B : BU} (M : Realization B) (D : DayModel) {P : Base B} {r : ℕ}

theorem project_surjective (K : Spaces.Objects.{0}) : Function.Surjective (project K) := by
  let := (approx K).property.1
  let := K.property.1
  have h := (LevelModel.boundaryTest (p := (project K).hom)).mpr
    ⟨fibration K,equivalence K⟩
  intro y
  obtain ⟨l,_,hl⟩ := h 0 (ContinuousMap.const _ (approx K).val.point) (ContinuousMap.const _ y)
    (ContinuousMap.ext fun z => Fin.elim0 z.property.choose)
  exact ⟨l (fun _ : Fin 0 => (0 : I)),DFunLike.congr_fun hl (fun _ : Fin 0 => (0 : I))⟩

def boolMap {X : BasedSpace.{0}} (x : X) : BasedMap Exterior.zeroSpace.val X := by
  letI : DiscreteTopology Exterior.zeroSpace.val := inferInstanceAs (DiscreteTopology (ULift.{0} Bool))
  exact ⟨⟨fun t : ULift.{0} Bool => if t.down then x else X.point,continuous_of_discreteTopology⟩,rfl⟩

def insertUnit (x : (generators M (point B) 0).val) :
    letI := D.tensor
    𝟙_ Sp.{0} ⟶ freeAt M (point B) 0 := by
  let _ := D.tensor
  exact (freeUnit _ D.sphere D.base D.act).hom ≫
    freeMapAt (K := Exterior.zeroSpace) (N := generators M (point B) 0) 0 (boolMap x)

theorem insertUnit_gen (x : (generators M (point B) 0).val) :
    letI := D.tensor
    (insertUnit M D x).level 0 (D.sphere 0 ⟨unit 0⟩) =
      gen 0 (generators M (point B) 0) x := by
  let _ := D.tensor
  have h : (freeUnit _ D.sphere D.base D.act).hom.level 0 (D.sphere 0 ⟨unit 0⟩) =
      gen 0 Exterior.zeroSpace ⟨true⟩ := by
    change cell Exterior.zeroSpace ((D.sphere 0).symm (D.sphere 0 ⟨unit 0⟩)).down ⟨true⟩ = _
    erw [Homeomorph.symm_apply_apply]
    rfl
  exact congrArg ((freeMapAt (K := Exterior.zeroSpace) (N := generators M (point B) 0)
    0 (boolMap x)).level 0) h

/-- Any non-basepoint in level zero of the sequential unit is its free generator. -/
lemma sphere_seq_gen :
    letI := D.tensor
    ∃ a : Enriched.S Exterior.zeroSpace ≅ restriction.obj (𝟙_ Sp.{0}),
      a.hom.hom.level 0 ⟨true⟩ = D.sphere 0 ⟨unit 0⟩ := by
  let _ := D.tensor
  let a := (suspensionIso Exterior.zeroSpace).some ≪≫
    restriction.mapIso (freeUnit _ D.sphere D.base D.act).symm
  let x := D.sphere 0 ⟨unit 0⟩
  have ne : x ≠ ((𝟙_ Sp.{0}).val.level 0).point := by
    intro h
    have eq := (D.sphere 0).injective (h.trans (D.base 0).symm)
    exact OnePoint.coe_ne_infty _ (congrArg ULift.down eq)
  have e : a.hom.hom.level 0 (a.inv.hom.level 0 x) = x :=
    congrArg (fun f : restriction.obj (𝟙_ Sp.{0}) ⟶ restriction.obj (𝟙_ Sp.{0}) =>
      f.hom.level 0 x) a.inv_hom_id
  refine ⟨a,?_⟩
  generalize a.inv.hom.level 0 x = y at e
  change ULift.{0} Bool at y
  rcases y with ⟨_|_⟩
  · exact (ne (e.symm.trans (a.hom.hom.level 0).point_eq)).elim
  · exact e

lemma sphere_seq_lift {Y : Seq.{0}} (y : Y.obj.stage 0) :
    letI := D.tensor
    ∃ f : restriction.obj (𝟙_ Sp.{0}) ⟶ Y, f.hom.level 0 (D.sphere 0 ⟨unit 0⟩) = y := by
  let _ := D.tensor
  obtain ⟨a,ha⟩ := sphere_seq_gen D
  obtain ⟨g,hg⟩ := (seqZero Exterior.zeroSpace Y).surjective (boolMap y)
  refine ⟨a.inv ≫ g,?_⟩
  have h : a.hom ≫ a.inv ≫ g = g := a.hom_inv_id_assoc _
  rw [← ha]
  exact (congrArg (fun f : Enriched.S Exterior.zeroSpace ⟶ Y => f.hom.level 0 ⟨true⟩) h).trans
    (congrArg (fun f : BasedMap Exterior.zeroSpace.val (Y.obj.stage 0) => f ⟨true⟩) hg)

lemma sphere_seq_ext {Y : Seq.{0}} :
    letI := D.tensor
    ∀ f g : restriction.obj (𝟙_ Sp.{0}) ⟶ Y,
      f.hom.level 0 (D.sphere 0 ⟨unit 0⟩) = g.hom.level 0 (D.sphere 0 ⟨unit 0⟩) → f = g := by
  let _ := D.tensor
  intro f g h
  obtain ⟨a,ha⟩ := sphere_seq_gen D
  apply (cancel_epi a.hom).mp
  apply (seqZero Exterior.zeroSpace Y).injective
  apply BasedMap.ext
  rintro ⟨_|_⟩
  · exact ((a.hom ≫ f).hom.level 0).point_eq.trans ((a.hom ≫ g).hom.level 0).point_eq.symm
  · rw [← ha] at h
    exact h


def strictComparison :
    letI := D.tensor
    orthQ.obj (𝟙_ Sp.{0}) ≅ Tobj M D (point B) :=
  letI := D.tensor
  D.compare _ ≪≫ D.e.functor.mapIso (L.mapIso (strictUnit M D))

theorem lift_comparison {X : Sp.{0}} (A : Resolution M D P)
    (i : X ⟶ A.C) (l : restriction.obj X ⟶ A.E)
    (h : restriction.map i = l ≫ A.q) :
    orthQ.map i ≫ A.iso.hom =
      (D.compare X).hom ≫ D.e.functor.map (L.map (l ≫ A.p)) := by
  have e : (D.compare A.C).hom ≫ (D.compare A.C).inv ≫ A.iso.hom = A.iso.hom :=
    Iso.hom_inv_id_assoc _ _
  conv_lhs => rw [← e,← Category.assoc,compareNatural]
  rw [h,L.map_comp,L.map_comp,D.e.functor.map_comp,D.e.functor.map_comp,
    Category.assoc,Category.assoc,A.formula]

lemma undo {X Y : BasedSpace.{0}} (e : X = Y) (x : X) :
    HEq (OrderedSmash.castSpace e x) x := by
  subst Y
  rfl

theorem insertUnit_comparison {R : ThomRingSpec.Ring M.A}
    (x : (generators M (point B) 0).val)
    (hx : project (rankSpace M (point B) 0) x = unitEntry B R) :
    letI := D.tensor
    orthQ.map (insertUnit M D x) ≫ orthQ.map (input M (point B) 0) ≫
      (resolved M D (point B)).iso.hom = (strictComparison M D).hom := by
  let _ := D.tensor
  let P := point B
  let A := resolved M D P
  let y := liftStage (Y := (M.obj P).E) (n := 0) (cofibrant (rankSpace M P 0))
    (rankLift M P 0) x
  obtain ⟨l,hl⟩ := sphere_seq_lift D (Y := A.E) y
  have h : restriction.map (insertUnit M D x ≫ input M P 0) = l ≫ A.q := by
    apply sphere_seq_ext D
    change (input M P 0).level 0 ((insertUnit M D x).level 0 _) = A.q.hom.level 0 (l.hom.level 0 _)
    rw [insertUnit_gen,hl]
    exact (stage_gen (Y := (M.obj P).E) (n := 0) (cofibrant (rankSpace M P 0))
      (rankLift M P 0) x).symm
  have g : l ≫ A.p = (strictUnit M D).hom := by
    apply sphere_seq_ext D
    change A.p.hom.level 0 (l.hom.level 0 _) = _
    rw [hl]
    refine (project_liftStage (Y := (M.obj P).E) (n := 0) (cofibrant (rankSpace M P 0))
      (rankLift M P 0) x).trans ?_
    apply eq_of_heq
    refine (castLevel_heq ((M.obj P).stages 0).1.symm (project (rankSpace M P 0) x)).trans ?_
    exact (heq_of_eq (hx.trans ((unitEntry_eq B R).trans (strictUnit_generator M D).symm))).trans
      (undo ((M.obj P).stages 0).1 _)
  rw [← Category.assoc,← Functor.map_comp,lift_comparison M D A _ l h,g]
  rfl

open Interchange.Coordinates
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

def tagL {K : Spaces.Objects.{0}} (N : Spaces.Objects.{0}) (x : K.val) :
    BasedMap N.val (spaceSmash K N).val := by
  have := N.property.1
  exact ⟨⟨SpaceBridge.smashPoint K.val N.val x,(smashQ K.val N.val).continuous.comp
    (LevelModel.mkPair continuous_const continuous_id)⟩,smashBase (.inr rfl)⟩

def tagR {K : Spaces.Objects.{0}} (N : Spaces.Objects.{0}) (x : K.val) :
    BasedMap N.val (spaceSmash N K).val := by
  have := N.property.1
  exact ⟨⟨fun y => SpaceBridge.smashPoint N.val K.val y x,(smashQ N.val K.val).continuous.comp
    (LevelModel.mkPair continuous_id continuous_const)⟩,smashBase (.inl rfl)⟩

lemma left_cast {a : ℕ} (l : OrthogonalSpec.J a (0+a))
    (h : ∀ x, realizes l x (joinV (0 : V 0) x)) : l = castJ (Nat.zero_add a).symm := by
  apply jext
  intro x
  obtain ⟨s,rfl⟩ := exists_stream x
  refine ⟨_,ofReal (h _),?_⟩
  have e : joinV (0 : V 0) (vec a s) = vec (0+a) s := by
    have z : (0 : V 0) = vec 0 s := Subsingleton.elim ..
    rw [z,vec_join]
    exact congrArg (vec (0+a)) (funext fun i => by simp [cat])
  rw [e]
  exact castJ_sends _ _

lemma right_unit {a : ℕ} (r : OrthogonalSpec.J a (a+0))
    (h : ∀ x, realizes r x (joinV x (0 : V 0))) : r = unit a := by
  apply jext
  intro x
  exact ⟨_,ofReal (h x),by rw [show joinV x (0 : V 0) = x from joinZero _ _]; exact sUnit x⟩

lemma mapHEq {X Y : Sp.{0}} (f : X ⟶ Y) {m n : ℕ} (e : m = n)
    {x : X.val.level m} {y : X.val.level n} (h : HEq x y) :
    HEq (f.level m x) (f.level n y) := by
  subst n
  rw [eq_of_heq h]

lemma invHEq {X Y : Sp.{0}} (f : X ≅ Y) {m n : ℕ} (e : m = n)
    {x : X.val.level m} {y : Y.val.level n} (h : HEq (f.hom.level m x) y) :
    HEq (f.inv.level n y) x := by
  subst n
  rw [← eq_of_heq h]
  exact heq_of_eq (congrArg (fun i : X ⟶ X => i.level m x) f.hom_inv_id)

lemma left_inv (A : Sp.{0}) (a : ℕ) (x : A.val.level a) :
    letI := D.tensor
    HEq ((show OrthogonalSpec.Map _ _ from (λ_ A).inv).level a x)
      ((D.d _ A).p 0 a (D.sphere 0 ⟨unit 0⟩) x) := by
  let _ := D.tensor
  obtain ⟨l,r,h,k⟩ := D.unitors a
  apply invHEq (λ_ A) (Nat.zero_add a)
  refine (heq_of_eq (k A x).1).trans ?_
  rw [left_cast l (fun v => (h v).1),castJ_act]
  exact undo _ _

lemma right_inv (A : Sp.{0}) (a : ℕ) (x : A.val.level a) :
    letI := D.tensor
    (show OrthogonalSpec.Map _ _ from (ρ_ A).inv).level a x =
      (D.d A _).p a 0 x (D.sphere 0 ⟨unit 0⟩) := by
  let _ := D.tensor
  obtain ⟨l,r,h,k⟩ := D.unitors a
  apply eq_of_heq
  apply invHEq (ρ_ A) (Nat.add_zero a)
  refine heq_of_eq ((k A x).2.trans ?_)
  rw [right_unit r (fun v => (h v).2),A.property.identity]

variable {K N : Spaces.Objects.{0}}

lemma left_insert (a : ℕ) (x : K.val) :
    letI := D.tensor
    ∀ i : 𝟙_ Sp.{0} ⟶ Enriched.F K 0, i.level 0 (D.sphere 0 ⟨unit 0⟩) = gen 0 K x →
      (λ_ (Enriched.F N a)).inv ≫ (i ⊗ₘ 𝟙 (Enriched.F N a)) =
        freeMapAt (K := N) (N := spaceSmash K N) a (tagL (K := K) N x) ≫
          (dayIn (D.d (Enriched.F K 0) (Enriched.F N a)) (Nat.zero_add a)).hom := by
  let _ := D.tensor
  intro i hi
  apply (freeEquiv (K := N) (a := a) (X := Enriched.F K 0 ⊗ Enriched.F N a)).injective
  apply BasedMap.ext
  intro y
  let f := i ⊗ₘ 𝟙 (Enriched.F N a)
  have h := mapHEq f (Nat.zero_add a).symm (left_inv D (Enriched.F N a) a (gen a N y))
  have g := D.maps i (𝟙 (Enriched.F N a)) 0 a (D.sphere 0 ⟨unit 0⟩) (gen a N y)
  rw [hi] at g
  exact eq_of_heq (h.trans ((heq_of_eq g).trans
    (dayIn_gen (D.d (Enriched.F K 0) (Enriched.F N a)) (Nat.zero_add a) x y).symm))

lemma right_insert (a : ℕ) (x : K.val) :
    letI := D.tensor
    ∀ i : 𝟙_ Sp.{0} ⟶ Enriched.F K 0, i.level 0 (D.sphere 0 ⟨unit 0⟩) = gen 0 K x →
      (ρ_ (Enriched.F N a)).inv ≫ (𝟙 (Enriched.F N a) ⊗ₘ i) =
        freeMapAt (K := N) (N := spaceSmash N K) a (tagR (K := K) N x) ≫
          (dayIn (D.d (Enriched.F N a) (Enriched.F K 0)) (Nat.add_zero a)).hom := by
  let _ := D.tensor
  intro i hi
  apply (freeEquiv (K := N) (a := a) (X := Enriched.F N a ⊗ Enriched.F K 0)).injective
  apply BasedMap.ext
  intro y
  let f := 𝟙 (Enriched.F N a) ⊗ₘ i
  have g := D.maps (𝟙 (Enriched.F N a)) i a 0 (gen a N y) (D.sphere 0 ⟨unit 0⟩)
  rw [hi] at g
  exact (congrArg (f.level a) (right_inv D (Enriched.F N a) a (gen a N y))).trans
    (g.trans (eq_of_heq (dayIn_gen (D.d (Enriched.F N a) (Enriched.F K 0)) (Nat.add_zero a) y x)).symm)


lemma stage_tag {T : Spaces.Objects.{0}} {a b m n : ℕ} {W : Sp.{0}}
    (d : Day (Enriched.F K a) (Enriched.F N b) W)
    (e : a+b = n) (e' : a+b = m)
    (c : liftsTrivial T) (c' : liftsTrivial (spaceSmash K N))
    (u : BasedMap T.val (spaceSmash K N).val)
    {X Y : Seq.{0}} (f : X ⟶ Y)
    (v : BasedMap (spaceSmash K N).val (X.obj.stage m)) (l : BasedMap T.val (Y.obj.stage n))
    (h : ∀ x, HEq (f.hom.level m (v (u x))) (l x)) :
    orthQ.map (freeMapAt (K := T) (N := spaceSmash K N) n u ≫ (dayIn d e).hom) ≫
      orthQ.map ((dayIn d e').inv ≫ stage (Y := X) c' v) ≫
        orthQ.map (derived.map f) = orthQ.map (stage (Y := Y) c l) := by
  subst m n
  rw [← Category.assoc,← Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc,Functor.map_comp]
  have t := stage_natural c c' (Y := X) (Z := X) (v.comp u) v u (𝟙 X) (fun _ => rfl)
  rw [derived.map_id,orthQ.map_id,Category.comp_id] at t
  rw [← t]
  exact Interchange.stage_post c (v.comp u) l f (fun x => eq_of_heq (h x))

lemma levelHEq {U V X Y : BasedSpace.{0}} (e : U = X) (d : V = Y)
    {p : BasedMap X Y} {q : BasedMap U V} (h : HEq p q)
    {x : X} {u : U} (hx : HEq x u) : HEq (p x) (q u) := by
  subst X Y
  rw [eq_of_heq h,eq_of_heq hx]

variable {R : ThomRingSpec.Ring M.A}

theorem left_product {z : C(Unit × P.X,B.Space)} (p : Placed R (point B) P 0 r z)
    (x : (generators M (point B) 0).val)
    (hx : project (rankSpace M (point B) 0) x = unitEntry B R) :
    letI := D.tensor
    orthQ.map ((λ_ (freeAt M P r)).inv ≫ (insertUnit M D x ⊗ₘ 𝟙 (freeAt M P r))) ≫
      orthQ.map (productMap (M := M) D p.compatible) ≫
        orthQ.map (derived.map (M.map (leftProjection p))) = orthQ.map (input M P r) := by
  let _ := D.tensor
  let K := generators M (point B) 0
  let N := generators M P r
  have hi := left_insert D (N := N) (K := K) (2*r) x (insertUnit M D x) (insertUnit_gen M D x)
  rw [hi]
  refine stage_tag (D.d (Enriched.F K 0) (Enriched.F N (2*r))) (Nat.zero_add _)
    (Nat.mul_add 2 0 r).symm (cofibrant _) (smashCofibrant (cofibrant _) (cofibrant _))
    (tagL (K := K) N x) (M.map (leftProjection p)) (outputLift (M := M) p.compatible)
    (rankLift M P r) ?_
  intro y
  let t := project (rankSpace M P r) y
  let a := Block.pair p.compatible (project (rankSpace M (point B) 0) x) t
  have g := levelHEq ((M.obj (target (point B) P z)).stages (0+r)).1.symm
    ((M.obj P).stages (0+r)).1.symm (M.formula (leftProjection p) (0+r)).choose_spec.1
    (castLevel_heq ((M.obj (target (point B) P z)).stages (0+r)).1.symm a)
  refine g.trans (HEq.trans ?_ (castLevel_heq ((M.obj P).stages r).1.symm t).symm)
  refine (undo (congrArg (level P M.A) (Nat.zero_add r)) _).symm.trans (heq_of_eq ?_)
  unfold a
  rw [hx]
  exact leftLevel p (M.formula (leftProjection p) (0+r)).choose_spec.2.2 t

theorem right_product {z : C(P.X × Unit,B.Space)} (p : Placed R P (point B) r 0 z)
    (x : (generators M (point B) 0).val)
    (hx : project (rankSpace M (point B) 0) x = unitEntry B R) :
    letI := D.tensor
    orthQ.map ((ρ_ (freeAt M P r)).inv ≫ (𝟙 (freeAt M P r) ⊗ₘ insertUnit M D x)) ≫
      orthQ.map (productMap (M := M) D p.compatible) ≫
        orthQ.map (derived.map (M.map (rightProjection p))) = orthQ.map (input M P r) := by
  let _ := D.tensor
  let K := generators M (point B) 0
  let N := generators M P r
  have hi := right_insert D (N := N) (K := K) (2*r) x (insertUnit M D x) (insertUnit_gen M D x)
  rw [hi]
  refine stage_tag (D.d (Enriched.F N (2*r)) (Enriched.F K 0)) (Nat.add_zero _)
    (Nat.mul_add 2 r 0).symm (cofibrant _) (smashCofibrant (cofibrant _) (cofibrant _))
    (tagR (K := K) N x) (M.map (rightProjection p)) (outputLift (M := M) p.compatible)
    (rankLift M P r) ?_
  intro y
  let t := project (rankSpace M P r) y
  let a := Block.pair p.compatible t (project (rankSpace M (point B) 0) x)
  have g := levelHEq ((M.obj (target P (point B) z)).stages r).1.symm
    ((M.obj P).stages r).1.symm (M.formula (rightProjection p) r).choose_spec.1
    (castLevel_heq ((M.obj (target P (point B) z)).stages r).1.symm a)
  refine g.trans (HEq.trans (heq_of_eq ?_) (castLevel_heq ((M.obj P).stages r).1.symm t).symm)
  unfold a
  rw [hx]
  exact rightLevel p (M.formula (rightProjection p) r).choose_spec.2.2 t


def evalRank (P : Base B) (r : ℕ) :
    orthQ.obj (freeAt M P r) ⟶ Tobj M D P :=
  orthQ.map (input M P r) ≫ (resolved M D P).iso.hom

lemma evalRank_iso (w : M.Invariance) (h : Presented P r) :
    IsIso (evalRank M D P r) := by
  have : IsIso (orthQ.map (input M P r)) := orthWeak.Q_inverts _
    (inputOfStable M h (Augmentation.stableInputs M w P))
  unfold evalRank
  infer_instance

variable (F : BottSystem B)

lemma left_eval (ext : ExtType F M D) (P : Base B) (r : ℕ)
    (x : (generators M (point B) 0).val)
    (hx : project (rankSpace M (point B) 0) x = unitEntry B R) :
    letI := D.tensor
    letI := D.derivedTensor
    ((sphereUnit M D).hom ⊗ₘ evalRank M D P r) ≫ (ext _ _).hom =
      (λ_ _).hom ≫ orthQ.map ((λ_ (freeAt M P r)).inv ≫
        (insertUnit M D x ⊗ₘ 𝟙 (freeAt M P r))) ≫
      orthQ.map (input M (point B) 0 ⊗ₘ input M P r) ≫
      (onModels F M D (resolved M D) ext (point B) P).hom ≫
        (resolved M D (box F (point B) P)).iso.hom := by
  let _ := D.mc
  let _ := D.tensor
  let _ := D.sym
  let _ := D.cm
  let _ := D.derivedTensor
  let _ := D.derivedSym
  let _ := D.braided
  let G := CofibrantObject.ι ⋙ orthQ.{0}
  let N : CofibrantObject Sp.{0} := ⟨freeAt M P r,freeAt_cof M D P r⟩
  let i := insertUnit M D x ≫ input M (point B) 0
  have hu : (sphereUnit M D).hom =
      Functor.LaxMonoidal.ε G ≫ orthQ.map i ≫ (resolved M D (point B)).iso.hom := by
    rw [show orthQ.map i = _ from orthQ.map_comp _ _,Category.assoc,insertUnit_comparison M D x hx]
    rfl
  have h := onModels_apply F M D (resolved M D) ext (P := point B) (Q := P)
    (show IsCofibrant (𝟙_ Sp.{0}) from (𝟙_ (CofibrantObject Sp.{0})).property)
    (freeAt_cof M D P r) i (input M P r)
  have k : (λ_ (orthQ.obj (freeAt M P r))).inv ≫
      Functor.LaxMonoidal.ε G ▷ orthQ.obj (freeAt M P r) ≫
      (D.cofibrantTensor (X := 𝟙_ Sp.{0}) (𝟙_ (CofibrantObject Sp.{0})).property
        (freeAt_cof M D P r)).hom = orthQ.map (λ_ (freeAt M P r)).inv :=
    Functor.LaxMonoidal.left_unitality_inv G N
  rw [← Category.assoc] at k
  apply (cancel_epi (λ_ (orthQ.obj (freeAt M P r))).inv).mp
  rw [Iso.inv_hom_id_assoc,hu,evalRank,← Category.id_comp (orthQ.map (input M P r) ≫ _),
    ← tensorHom_comp_tensorHom,tensorHom_id,Category.assoc,h,← Category.assoc,← Category.assoc,k]
  conv_rhs => rw [orthQ.map_comp,Category.assoc,← Category.assoc (orthQ.map (_ ⊗ₘ _)),
    ← orthQ.map_comp,tensorHom_comp_tensorHom,Category.id_comp]

lemma right_eval (ext : ExtType F M D) (P : Base B) (r : ℕ)
    (x : (generators M (point B) 0).val)
    (hx : project (rankSpace M (point B) 0) x = unitEntry B R) :
    letI := D.tensor
    letI := D.derivedTensor
    (evalRank M D P r ⊗ₘ (sphereUnit M D).hom) ≫ (ext _ _).hom =
      (ρ_ _).hom ≫ orthQ.map ((ρ_ (freeAt M P r)).inv ≫
        (𝟙 (freeAt M P r) ⊗ₘ insertUnit M D x)) ≫
      orthQ.map (input M P r ⊗ₘ input M (point B) 0) ≫
      (onModels F M D (resolved M D) ext P (point B)).hom ≫
        (resolved M D (box F P (point B))).iso.hom := by
  let _ := D.mc
  let _ := D.tensor
  let _ := D.sym
  let _ := D.cm
  let _ := D.derivedTensor
  let _ := D.derivedSym
  let _ := D.braided
  let G := CofibrantObject.ι ⋙ orthQ.{0}
  let N : CofibrantObject Sp.{0} := ⟨freeAt M P r,freeAt_cof M D P r⟩
  let i := insertUnit M D x ≫ input M (point B) 0
  have hu : (sphereUnit M D).hom =
      Functor.LaxMonoidal.ε G ≫ orthQ.map i ≫ (resolved M D (point B)).iso.hom := by
    rw [show orthQ.map i = _ from orthQ.map_comp _ _,Category.assoc,insertUnit_comparison M D x hx]
    rfl
  have h := onModels_apply F M D (resolved M D) ext (P := P) (Q := point B)
    (freeAt_cof M D P r) (show IsCofibrant (𝟙_ Sp.{0}) from (𝟙_ (CofibrantObject Sp.{0})).property)
    (input M P r) i
  have k : (ρ_ (orthQ.obj (freeAt M P r))).inv ≫
      orthQ.obj (freeAt M P r) ◁ Functor.LaxMonoidal.ε G ≫
      (D.cofibrantTensor (Y := 𝟙_ Sp.{0}) (freeAt_cof M D P r)
        (𝟙_ (CofibrantObject Sp.{0})).property).hom = orthQ.map (ρ_ (freeAt M P r)).inv :=
    Functor.LaxMonoidal.right_unitality_inv G N
  rw [← Category.assoc] at k
  apply (cancel_epi (ρ_ (orthQ.obj (freeAt M P r))).inv).mp
  rw [Iso.inv_hom_id_assoc,hu,evalRank,← Category.id_comp (orthQ.map (input M P r) ≫ _),
    ← tensorHom_comp_tensorHom,id_tensorHom,Category.assoc,h,← Category.assoc,← Category.assoc,k]
  conv_rhs => rw [orthQ.map_comp,Category.assoc,← Category.assoc (orthQ.map (_ ⊗ₘ _)),
    ← orthQ.map_comp,tensorHom_comp_tensorHom,Category.id_comp]

variable {Q : Base B} {s : ℕ}

/-- Computation of a derived pairing at specified ranks, before taking the
existential quantifiers in Generator.Matches. -/
def Computes (w : M.Invariance) (ext : ExtType F M D)
    {z : C(P.X × Q.X,B.Space)} (p : Placed R P Q r s z)
    (d : ContinuousMap.Homotopy z (box F P Q).f) : Prop :=
  letI := D.tensor
  orthQ.map (input M P r ⊗ₘ input M Q s) ≫
    (onModels F M D (resolved M D) ext P Q).hom ≫
      (resolved M D (box F P Q)).iso.hom = transportedProduct D w p d

theorem left_of_computes (w : M.Invariance) (ext : ExtType F M D)
    {z : C(Unit × P.X,B.Space)} (p : Placed R (point B) P 0 r z)
    (d : ContinuousMap.Homotopy z (box F (point B) P).f)
    (hd : (sumIso M w d).hom ≫ (leftTransport M F w P).hom = M.arrow (leftProjection p))
    (hp : Presented P r) (h : Computes M D F w ext p d) :
    letI := D.derivedTensor
    ext (point B) P = leftExterior M F D.e w (sphereUnit M D) P := by
  let _ := D.tensor
  let _ := D.derivedTensor
  obtain ⟨x,hx⟩ := project_surjective (rankSpace M (point B) 0) (unitEntry B R)
  have := evalRank_iso M D w hp
  apply Iso.ext
  apply (cancel_epi ((sphereUnit M D).hom ⊗ₘ evalRank M D P r)).mp
  apply (cancel_mono (D.e.functor.map (leftTransport M F w P).hom)).mp
  unfold Computes at h
  rw [left_eval M D F ext P r x hx,h,transportedProduct]
  simp only [Category.assoc]
  rw [← D.e.functor.map_comp,hd,← resolvedNatural]
  have k := left_product M D p x hx
  erw [reassoc_of% k]
  simp [leftExterior,evalRank,MonoidalCategory.tensorHom_def']

theorem right_of_computes (w : M.Invariance) (ext : ExtType F M D)
    {z : C(P.X × Unit,B.Space)} (p : Placed R P (point B) r 0 z)
    (d : ContinuousMap.Homotopy z (box F P (point B)).f)
    (hd : (sumIso M w d).hom ≫ (rightTransport M F w P).hom = M.arrow (rightProjection p))
    (hp : Presented P r) (h : Computes M D F w ext p d) :
    letI := D.derivedTensor
    ext P (point B) = rightExterior M F D.e w (sphereUnit M D) P := by
  let _ := D.tensor
  let _ := D.derivedTensor
  obtain ⟨x,hx⟩ := project_surjective (rankSpace M (point B) 0) (unitEntry B R)
  have := evalRank_iso M D w hp
  apply Iso.ext
  apply (cancel_epi (evalRank M D P r ⊗ₘ (sphereUnit M D).hom)).mp
  apply (cancel_mono (D.e.functor.map (rightTransport M F w P).hom)).mp
  unfold Computes at h
  rw [right_eval M D F ext P r x hx,h,transportedProduct]
  simp only [Category.assoc]
  rw [← D.e.functor.map_comp,hd,← resolvedNatural]
  have k := right_product M D p x hx
  erw [reassoc_of% k]
  simp [rightExterior,evalRank,MonoidalCategory.tensorHom_def]

end DayUnit

namespace DayTriple
open Generator DayUnit Interchange.Coordinates SpaceBridge
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private continuous_kprod_lift_left from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
variable {B : BU} (M : Realization B) (D : DayModel) {P Q U : Base B} {r s t : ℕ}

lemma cat_assoc (a b : ℕ) (x y z : Stream) :
    cat a x (cat b y z) = cat (a+b) (cat a x y) z := by
  funext i
  simp only [cat]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

lemma assoc_cast {a b c : ℕ} (j : OrthogonalSpec.J (a+(b+c)) (a+b+c))
    (h : ∀ x y z, realizes j (joinV x (joinV y z)) (joinV (joinV x y) z)) :
    j = castJ (Nat.add_assoc a b c).symm := by
  apply jext
  intro v
  obtain ⟨u,w,rfl⟩ := decomp v
  obtain ⟨y,z,rfl⟩ := decomp w
  obtain ⟨x,rfl⟩ := exists_stream u
  obtain ⟨p,rfl⟩ := exists_stream y
  obtain ⟨q,rfl⟩ := exists_stream z
  refine ⟨_,ofReal (h _ _ _),?_⟩
  rw [vec_join,vec_join,vec_join,vec_join,cat_assoc]
  exact castJ_sends _ _

lemma assoc_gen (A B C : Sp.{0}) {a b c : ℕ} (x : A.val.level a) (y : B.val.level b)
    (z : C.val.level c) :
    letI := D.tensor
    HEq ((show OrthogonalSpec.Map _ _ from (α_ A B C).hom).level _
      ((D.d (A ⊗ B) C).p _ c ((D.d A B).p a b x y) z))
      ((D.d A (B ⊗ C)).p a _ x ((D.d B C).p b c y z)) := by
  let _ := D.tensor
  obtain ⟨j,h,k⟩ := D.assoc a b c
  rw [k,assoc_cast j h,castJ_act]
  exact undo _ _

variable {K N T : Spaces.Objects.{0}}

def assocSmash (K N T : Spaces.Objects.{0}) :
    BasedMap (spaceSmash (spaceSmash K N) T).val (spaceSmash K (spaceSmash N T)).val := by
  let Y := (spaceSmash K (spaceSmash N T)).val
  let g (z : T.val) : BasedMap (spaceSmash K N).val Y :=
    smashMap (BasedMap.id _) (tagR (K := T) N z)
  refine smashDesc (fun p z => g z p) ?_ (fun z => (g z).point_eq) ?_
  · have := T.property.1
    have := LevelModel.prodCG K.val N.val
    apply continuous_kprod_lift_left (smashQ K.val N.val)
    have := LevelModel.prodCG (Spaces.product K.val N.val) T.val
    have c := LevelModel.rawPair (Spaces.product K.val N.val) T.val
    have d := (LevelModel.rawPair K.val N.val).comp c.fst
    exact (smashQ K.val (spaceSmash N T).val).continuous.comp
      (LevelModel.mkPair d.fst ((smashQ N.val T.val).continuous.comp
        (LevelModel.mkPair d.snd c.snd)))
  · rintro ⟨x,y⟩
    exact smashBase (.inr (smashBase (.inr rfl)))

variable {R : ThomRingSpec.Ring M.A} {z : C(P.X × Q.X,B.Space)}

def blockLift (h : Compatible R P Q r s z) :
    BasedMap (spaceSmash (generators M P r) (generators M Q s)).val
      (generators M (target P Q z) (r+s)).val :=
  let Y := rankSpace M (target P Q z) (r+s)
  (smashCofibrant (cofibrant (rankSpace M P r)) (cofibrant (rankSpace M Q s))
    (approx Y) Y (project Y) (fibration Y) (equivalence Y)
    ((smashPair h).comp (smashMap (project (rankSpace M P r)) (project (rankSpace M Q s))))).choose

lemma blockLift_pair (h : Compatible R P Q r s z) (x : (generators M P r).val)
    (y : (generators M Q s).val) :
    project (rankSpace M (target P Q z) (r+s))
      (blockLift M h (smashPoint (generators M P r).val (generators M Q s).val x y)) =
    Block.pair h (project (rankSpace M P r) x) (project (rankSpace M Q s) y) := by
  let Y := rankSpace M (target P Q z) (r+s)
  exact congrArg (fun f : BasedMap (spaceSmash (generators M P r) (generators M Q s)).val Y.val =>
    f (smashPoint _ _ x y))
    (smashCofibrant (cofibrant (rankSpace M P r)) (cofibrant (rankSpace M Q s))
    (approx Y) Y (project Y) (fibration Y) (equivalence Y)
    ((smashPair h).comp (smashMap (project (rankSpace M P r)) (project (rankSpace M Q s))))).choose_spec

def combine (h : Compatible R P Q r s z) :
    letI := D.tensor
    freeAt M P r ⊗ freeAt M Q s ⟶ freeAt M (target P Q z) (r+s) :=
  letI := D.tensor
  (dayIn (D.d (freeAt M P r) (freeAt M Q s)) (Nat.mul_add 2 r s).symm).inv ≫
    freeMapAt (K := spaceSmash (generators M P r) (generators M Q s))
      (N := generators M (target P Q z) (r+s)) (2*(r+s)) (blockLift M h)

lemma combine_input (h : Compatible R P Q r s z) :
    letI := D.tensor
    orthQ.map (combine M D h) ≫ orthQ.map (input M (target P Q z) (r+s)) =
      orthQ.map (productMap (M := M) D h) := by
  let _ := D.tensor
  let X := (M.obj (target P Q z)).E
  have k := stage_natural (smashCofibrant (cofibrant (rankSpace M P r)) (cofibrant (rankSpace M Q s)))
    (cofibrant (rankSpace M (target P Q z) (r+s))) (Y := X) (Z := X) (n := 2*(r+s))
    (outputLift (M := M) h) (rankLift M (target P Q z) (r+s)) (blockLift M h) (𝟙 X) (by
      rintro ⟨x,y⟩
      exact congrArg (OrderedSmash.castSpace ((M.obj (target P Q z)).stages (r+s)).1.symm)
        (blockLift_pair M h x y).symm)
  rw [derived.map_id,orthQ.map_id,Category.comp_id] at k
  rw [combine,productMap,orthQ.map_comp,orthQ.map_comp,Category.assoc]
  exact congrArg (fun g => _ ≫ g) k.symm


variable {a b c i j n : ℕ}

def leftIn (K N T : Spaces.Objects.{0}) (e : a+b = i) (h : i+c = n) :
    letI := D.tensor
    Enriched.F (spaceSmash (spaceSmash K N) T) n ≅
      (Enriched.F K a ⊗ Enriched.F N b) ⊗ Enriched.F T c :=
  letI := D.tensor
  dayIn (D.d (Enriched.F (spaceSmash K N) i) (Enriched.F T c)) h ≪≫
    whiskerRightIso (dayIn (D.d (Enriched.F K a) (Enriched.F N b)) e) _

def rightIn (K N T : Spaces.Objects.{0}) (e : b+c = j) (h : a+j = n) :
    letI := D.tensor
    Enriched.F (spaceSmash K (spaceSmash N T)) n ≅
      Enriched.F K a ⊗ Enriched.F N b ⊗ Enriched.F T c :=
  letI := D.tensor
  dayIn (D.d (Enriched.F K a) (Enriched.F (spaceSmash N T) j)) h ≪≫
    whiskerLeftIso _ (dayIn (D.d (Enriched.F N b) (Enriched.F T c)) e)

abbrev sp (K N : Spaces.Objects.{0}) := smashPoint K.val N.val

lemma leftIn_gen (e : a+b = i) (h : i+c = n) (x : K.val) (y : N.val) (z : T.val) :
    letI := D.tensor
    HEq ((leftIn D K N T e h).hom.level n
      (gen n (spaceSmash (spaceSmash K N) T) (sp (spaceSmash K N) T (sp K N x y) z)))
      ((D.d (Enriched.F K a ⊗ Enriched.F N b) (Enriched.F T c)).p _ _
        ((D.d (Enriched.F K a) (Enriched.F N b)).p _ _ (gen a K x) (gen b N y)) (gen c T z)) := by
  let _ := D.tensor
  subst i n
  let d := D.d (Enriched.F K a) (Enriched.F N b)
  let f := (dayIn d rfl).hom
  let g := 𝟙 (Enriched.F T c)
  have t := D.maps f g _ _ (gen _ (spaceSmash K N) (sp K N x y)) (gen c T z)
  have r : f.level _ (gen _ (spaceSmash K N) (sp K N x y)) = _ := eq_of_heq (dayIn_gen d rfl x y)
  rw [r,tensorHom_id] at t
  exact heq_of_eq ((congrArg ((show OrthogonalSpec.Map _ _ from f ▷ Enriched.F T c).level _)
    (eq_of_heq (dayIn_gen (D.d (Enriched.F (spaceSmash K N) (a+b)) (Enriched.F T c))
      rfl (sp K N x y) z))).trans t)

lemma rightIn_gen (e : b+c = j) (h : a+j = n) (x : K.val) (y : N.val) (z : T.val) :
    letI := D.tensor
    HEq ((rightIn D K N T e h).hom.level n
      (gen n (spaceSmash K (spaceSmash N T)) (sp K (spaceSmash N T) x (sp N T y z))))
      ((D.d (Enriched.F K a) (Enriched.F N b ⊗ Enriched.F T c)).p _ _
        (gen a K x) ((D.d (Enriched.F N b) (Enriched.F T c)).p _ _ (gen b N y) (gen c T z))) := by
  let _ := D.tensor
  subst j n
  let d := D.d (Enriched.F N b) (Enriched.F T c)
  let f := (dayIn d rfl).hom
  let g := 𝟙 (Enriched.F K a)
  have t := D.maps g f _ _ (gen a K x) (gen _ (spaceSmash N T) (sp N T y z))
  have r : f.level _ (gen _ (spaceSmash N T) (sp N T y z)) = _ := eq_of_heq (dayIn_gen d rfl y z)
  rw [r,id_tensorHom] at t
  exact heq_of_eq ((congrArg ((show OrthogonalSpec.Map _ _ from Enriched.F K a ◁ f).level _)
    (eq_of_heq (dayIn_gen (D.d (Enriched.F K a) (Enriched.F (spaceSmash N T) (b+c)))
      rfl x (sp N T y z)))).trans t)

lemma associate (K N T : Spaces.Objects.{0}) (e : a+b = i) (h : i+c = n)
    (e' : b+c = j) (h' : a+j = n) :
    letI := D.tensor
    (leftIn D K N T e h).hom ≫ (α_ _ _ _).hom =
      freeMapAt (K := spaceSmash (spaceSmash K N) T) (N := spaceSmash K (spaceSmash N T))
        n (assocSmash K N T) ≫ (rightIn D K N T e' h').hom := by
  let _ := D.tensor
  let A := Enriched.F K a
  let B := Enriched.F N b
  let C := Enriched.F T c
  apply (freeEquiv (K := spaceSmash (spaceSmash K N) T) (a := n) (X := A ⊗ B ⊗ C)).injective
  apply BasedMap.ext
  rintro ⟨⟨x,y⟩,z⟩
  exact eq_of_heq ((mapHEq (α_ A B C).hom (show n = a+b+c by omega)
    (leftIn_gen D (K := K) (N := N) (T := T) e h x y z)).trans
      ((assoc_gen D A B C (gen a K x) (gen b N y) (gen c T z)).trans
        (rightIn_gen D (K := K) (N := N) (T := T) e' h' x y z).symm))

variable {V : Spaces.Objects.{0}}

lemma leftIn_combine (K N T V : Spaces.Objects.{0}) (e : a+b = i) (h : i+c = n)
    (u : BasedMap (spaceSmash K N).val V.val) :
    letI := D.tensor
    (leftIn D K N T e h).hom ≫
      (((dayIn (D.d (Enriched.F K a) (Enriched.F N b)) e).inv ≫
        freeMapAt (K := spaceSmash K N) (N := V) i u) ▷ Enriched.F T c) =
      freeMapAt (K := spaceSmash (spaceSmash K N) T) (N := spaceSmash V T) n
        (smashMap u (BasedMap.id _)) ≫
      (dayIn (D.d (Enriched.F V i) (Enriched.F T c)) h).hom := by
  let _ := D.tensor
  rw [leftIn,Iso.trans_hom,whiskerRightIso_hom,Category.assoc,← comp_whiskerRight,
    Iso.hom_inv_id_assoc,← tensorHom_id]
  refine dayIn_natural _ _ h u (BasedMap.id _) _
    (by rw [show freeMapAt (K := T) (N := T) c (.id _) = 𝟙 _ from (freeFunctor c).map_id T]; exact D.maps _ _)

lemma rightIn_combine (K N T V : Spaces.Objects.{0}) (e : b+c = j) (h : a+j = n)
    (u : BasedMap (spaceSmash N T).val V.val) :
    letI := D.tensor
    (rightIn D K N T e h).hom ≫
      (Enriched.F K a ◁ ((dayIn (D.d (Enriched.F N b) (Enriched.F T c)) e).inv ≫
        freeMapAt (K := spaceSmash N T) (N := V) j u)) =
      freeMapAt (K := spaceSmash K (spaceSmash N T)) (N := spaceSmash K V) n
        (smashMap (BasedMap.id _) u) ≫
      (dayIn (D.d (Enriched.F K a) (Enriched.F V j)) h).hom := by
  let _ := D.tensor
  rw [rightIn,Iso.trans_hom,whiskerLeftIso_hom,Category.assoc,← whiskerLeft_comp,
    Iso.hom_inv_id_assoc,← id_tensorHom]
  refine dayIn_natural _ _ h (BasedMap.id _) u _
    (by rw [show freeMapAt (K := K) (N := K) a (.id _) = 𝟙 _ from (freeFunctor a).map_id K]; exact D.maps _ _)

lemma freeMap_comp {K N T : Spaces.Objects.{0}} (n : ℕ)
    (u : BasedMap K.val N.val) (v : BasedMap N.val T.val) :
    freeMapAt (K := K) (N := N) n u ≫ freeMapAt (K := N) (N := T) n v =
      freeMapAt (K := K) (N := T) n (v.comp u) :=
  ((freeFunctor n).map_comp (X := K) (Y := N) (Z := T) u v).symm

lemma stage_pair {L : Spaces.Objects.{0}} {m o : ℕ} {W W' : Sp.{0}}
    (d : Day (Enriched.F K a) (Enriched.F N b) W)
    (d' : Day (Enriched.F T i) (Enriched.F V j) W')
    (e : a+b = n) (e' : i+j = n)
    (p : a+b = m) (p' : i+j = o)
    (c : liftsTrivial L) (c₁ : liftsTrivial (spaceSmash K N)) (c₂ : liftsTrivial (spaceSmash T V))
    (u : BasedMap L.val (spaceSmash K N).val) (v : BasedMap L.val (spaceSmash T V).val)
    {X Y : Seq.{0}} (f : X ⟶ Y)
    (g : BasedMap (spaceSmash K N).val (X.obj.stage m))
    (g' : BasedMap (spaceSmash T V).val (Y.obj.stage o))
    (h : ∀ x, HEq (f.hom.level m (g (u x))) (g' (v x))) :
    orthQ.map (freeMapAt (K := L) (N := spaceSmash K N) n u ≫ (dayIn d e).hom) ≫
      orthQ.map ((dayIn d p).inv ≫ stage (Y := X) c₁ g) ≫ orthQ.map (derived.map f) =
    orthQ.map (freeMapAt (K := L) (N := spaceSmash T V) n v ≫ (dayIn d' e').hom) ≫
      orthQ.map ((dayIn d' p').inv ≫ stage (Y := Y) c₂ g') := by
  have eq := p'.symm.trans e'
  cases eq
  have k := stage_tag d' e' p' c c₂ v (𝟙 Y) g' (g'.comp v) (fun _ => HEq.rfl)
  rw [derived.map_id,orthQ.map_id,Category.comp_id] at k
  exact (stage_tag d e p c c₁ u f g (g'.comp v) h).trans k.symm


variable (F : BottSystem B)
variable {k : C(Q.X × U.X,B.Space)} {l : C((P.X × Q.X) × U.X,B.Space)}
    {m : C(P.X × Q.X × U.X,B.Space)}
    (p : Placed R P Q r s z) (q : Placed R Q U s t k)
    (j₁ : Placed R (target P Q z) U (r+s) t l)
    (j₂ : Placed R P (target Q U k) r (s+t) m)

local notation "K₁" => generators M P r
local notation "K₂" => generators M Q s
local notation "K₃" => generators M U t
local notation "K₁₂" => generators M (target P Q z) (r+s)
local notation "K₂₃" => generators M (target Q U k) (s+t)
local notation "E₁" => freeAt M P r
local notation "E₂" => freeAt M Q s
local notation "E₃" => freeAt M U t

lemma triple_value (x : (K₁).val) (y : (K₂).val) (u : (K₃).val) :
    HEq ((M.map (rebracket F p q j₁ j₂)).hom.level (2*(r+s+t))
      (outputLift (M := M) j₁.compatible
        (sp K₁₂ K₃ (blockLift M p.compatible (sp K₁ K₂ x y)) u)))
      (outputLift (M := M) j₂.compatible
        (sp K₁ K₂₃ x (blockLift M q.compatible (sp K₂ K₃ y u)))) := by
  let L := target (target P Q z) U l
  let G := target P (target Q U k) m
  let a := Block.pair j₁.compatible (project (rankSpace M (target P Q z) (r+s))
    (blockLift M p.compatible (sp K₁ K₂ x y))) (project (rankSpace M U t) u)
  let b := Block.pair j₂.compatible (project (rankSpace M P r) x)
    (project (rankSpace M (target Q U k) (s+t)) (blockLift M q.compatible (sp K₂ K₃ y u)))
  have g := levelHEq ((M.obj L).stages (r+s+t)).1.symm
    ((M.obj G).stages (r+s+t)).1.symm (M.formula (rebracket F p q j₁ j₂) (r+s+t)).choose_spec.1
    (castLevel_heq ((M.obj L).stages (r+s+t)).1.symm a)
  refine g.trans (HEq.trans ?_ (castLevel_heq ((M.obj G).stages (r+(s+t))).1.symm b).symm)
  refine (undo (congrArg (level G M.A) (Nat.add_assoc r s t)) _).symm.trans (heq_of_eq ?_)
  unfold a b sp
  rw [blockLift_pair,blockLift_pair]
  exact tripleLevel F p q j₁ j₂ (M.formula (rebracket F p q j₁ j₂) (r+s+t)).choose_spec.2.2 _ _ _

/-- Comparison on the actual iterated Day products, after applying the
ordered rebracketing to the left output. -/
theorem day_triple :
    letI := D.tensor
    orthQ.map (combine M D p.compatible ▷ E₃) ≫
      orthQ.map (productMap (M := M) D j₁.compatible) ≫
      orthQ.map (derived.map (M.map (rebracket F p q j₁ j₂))) =
    orthQ.map (α_ E₁ E₂ E₃).hom ≫ orthQ.map (E₁ ◁ combine M D q.compatible) ≫
      orthQ.map (productMap (M := M) D j₂.compatible) := by
  let _ := D.tensor
  let e := (Nat.mul_add 2 r s).symm
  let e' := (Nat.mul_add 2 s t).symm
  let h := (Nat.mul_add 2 (r+s) t).symm
  have h' : 2*r + 2*(s+t) = 2*(r+s+t) := by omega
  have a := associate D K₁ K₂ K₃ e h e' h'
  have b := leftIn_combine D K₁ K₂ K₃ K₁₂ e h (blockLift M p.compatible)
  have c := rightIn_combine D K₁ K₂ K₃ K₂₃ e' h' (blockLift M q.compatible)
  apply (cancel_epi (orthQ.map (leftIn D K₁ K₂ K₃ e h).hom)).mp
  unfold combine
  rw [← Category.assoc,← orthQ.map_comp,b]
  conv_rhs => rw [← Category.assoc,← orthQ.map_comp,a,
    ← Category.assoc,← orthQ.map_comp,Category.assoc,c,← Category.assoc,freeMap_comp]
  refine stage_pair (D.d (freeAt M (target P Q z) (r+s)) E₃)
    (D.d E₁ (freeAt M (target Q U k) (s+t))) h h' h (Nat.mul_add 2 r (s+t)).symm
    (smashCofibrant (smashCofibrant (cofibrant _) (cofibrant _)) (cofibrant _))
    (smashCofibrant (cofibrant _) (cofibrant _)) (smashCofibrant (cofibrant _) (cofibrant _))
    _ _ (M.map (rebracket F p q j₁ j₂))
    (outputLift (M := M) j₁.compatible) (outputLift (M := M) j₂.compatible) ?_
  rintro ⟨⟨x,y⟩,u⟩
  exact triple_value M F p q j₁ j₂ x y u


open CategoryTheory.Functor.LaxMonoidal

lemma mapped_assoc {C E : Type*} [Category C] [Category E]
    [MonoidalCategory C] [MonoidalCategory E] (G : C ⥤ E) [G.LaxMonoidal]
    {X Y Z S T : C} {U : E} (f : X ⊗ Y ⟶ S) (g : Y ⊗ Z ⟶ T)
    (u : G.obj (S ⊗ Z) ⟶ U) (v : G.obj (X ⊗ T) ⟶ U)
    (h : G.map (f ▷ Z) ≫ u = G.map (α_ X Y Z).hom ≫ G.map (X ◁ g) ≫ v) :
    ((μ G X Y ≫ G.map f) ▷ G.obj Z) ≫ μ G S Z ≫ u =
    (α_ _ _ _).hom ≫ (G.obj X ◁ (μ G Y Z ≫ G.map g)) ≫ μ G X T ≫ v := by
  rw [comp_whiskerRight,Category.assoc,μ_natural_left_assoc,h,
    associativity_assoc,whiskerLeft_comp,Category.assoc,μ_natural_right_assoc]

def binary (h : Compatible R P Q r s z) :
    letI := D.derivedTensor
    orthQ.obj E₁ ⊗ orthQ.obj E₂ ⟶ orthQ.obj (freeAt M (target P Q z) (r+s)) :=
  letI := D.tensor
  (D.cofibrantTensor (freeAt_cof M D P r) (freeAt_cof M D Q s)).hom ≫
    orthQ.map (combine M D h)

lemma binary_eval (h : Compatible R P Q r s z) :
    letI := D.tensor
    letI := D.derivedTensor
    binary M D h ≫ evalRank M D (target P Q z) (r+s) =
      (D.cofibrantTensor (freeAt_cof M D P r) (freeAt_cof M D Q s)).hom ≫
      orthQ.map (productMap (M := M) D h) ≫ (resolved M D (target P Q z)).iso.hom := by
  let _ := D.tensor
  let _ := D.derivedTensor
  rw [binary,DayUnit.evalRank,Category.assoc,← Category.assoc _ (orthQ.map (input M _ _)),combine_input]

lemma on_computes (w : M.Invariance) (ext : ExtType F M D) (p : Placed R P Q r s z)
    (d : ContinuousMap.Homotopy z (box F P Q).f) (h : Computes M D F w ext p d) :
    letI := D.derivedTensor
    (evalRank M D P r ⊗ₘ evalRank M D Q s) ≫ (ext P Q).hom =
      binary M D p.compatible ≫ evalRank M D (target P Q z) (r+s) ≫
        D.e.functor.map (sumIso M w d).hom := by
  let _ := D.tensor
  let _ := D.derivedTensor
  refine (onModels_apply F M D (resolved M D) ext (P := P) (Q := Q)
    (freeAt_cof M D P r) (freeAt_cof M D Q s) (input M P r) (input M Q s)).trans ?_
  unfold Computes at h
  rw [h,transportedProduct,← Category.assoc (binary M D p.compatible),binary_eval,
    Category.assoc,Category.assoc]

theorem derived_triple :
    letI := D.derivedTensor
    (binary M D p.compatible ▷ orthQ.obj E₃) ≫
      binary M D j₁.compatible ≫ evalRank M D (target (target P Q z) U l) (r+s+t) ≫
      D.e.functor.map (M.arrow (rebracket F p q j₁ j₂)) =
    (α_ _ _ _).hom ≫ (orthQ.obj E₁ ◁ binary M D q.compatible) ≫
      binary M D j₂.compatible ≫ evalRank M D (target P (target Q U k) m) (r+(s+t)) := by
  let _ := D.mc
  let _ := D.tensor
  let _ := D.sym
  let _ := D.cm
  let _ := D.derivedTensor
  let _ := D.derivedSym
  let _ := D.braided
  let G := CofibrantObject.ι ⋙ orthQ.{0}
  let X : CofibrantObject Sp.{0} := ⟨E₁,freeAt_cof M D P r⟩
  let Y : CofibrantObject Sp.{0} := ⟨E₂,freeAt_cof M D Q s⟩
  let Z : CofibrantObject Sp.{0} := ⟨E₃,freeAt_cof M D U t⟩
  let S : CofibrantObject Sp.{0} := ⟨_,freeAt_cof M D (target P Q z) (r+s)⟩
  let T : CofibrantObject Sp.{0} := ⟨_,freeAt_cof M D (target Q U k) (s+t)⟩
  let a : X ⊗ Y ⟶ S := ObjectProperty.homMk (combine M D p.compatible)
  let b : Y ⊗ Z ⟶ T := ObjectProperty.homMk (combine M D q.compatible)
  let L := target (target P Q z) U l
  let H := target P (target Q U k) m
  let u := orthQ.map (productMap (M := M) D j₁.compatible)
  let v := orthQ.map (productMap (M := M) D j₂.compatible)
  let f := rebracket F p q j₁ j₂
  rw [← Category.assoc (binary M D j₁.compatible),binary_eval,binary_eval,Category.assoc,
    Category.assoc,← resolvedNatural]
  refine mapped_assoc G a b
    (u ≫ orthQ.map (derived.map (M.map f)) ≫ (resolved M D H).iso.hom)
    (v ≫ (resolved M D H).iso.hom) ?_
  have h := day_triple M D F p q j₁ j₂
  exact (show _ from by
    have h' := congrArg (fun i => i ≫ (resolved M D H).iso.hom) h
    simp only [Category.assoc] at h'
    exact h')

end DayTriple

namespace TriplePath
open BottAssociativity
variable {B : BU} (M : Realization B) (D : DayModel) {F : BottSystem B}
  {P Q U : Base B} {z : C(P.X × Q.X,B.Space)}
  (w : M.Invariance)

section
variable {X : Type} [TopologicalSpace X] {a b c : C(X,B.Space)}

def atX (d : ContinuousMap.Homotopy a b) (x : X) : Path (a x) (b x) :=
  ⟨⟨fun t => d (t,x),by fun_prop⟩,d.apply_zero _,d.apply_one _⟩

lemma trans_at (d : ContinuousMap.Homotopy a b) (e : ContinuousMap.Homotopy b c)
    (t : I) (x : X) : d.trans e (t,x) = ((atX d x).trans (atX e x)) t := by
  rw [ContinuousMap.Homotopy.trans_apply,Path.trans_apply]
  split <;> rfl

lemma first_part (d : ContinuousMap.Homotopy a b) (e : ContinuousMap.Homotopy b c)
    (t : I) (x : X) : d.trans e (avg t 0,x) = d (t,x) :=
  (trans_at d e _ x).trans (firstHalf (atX d x) (atX e x) t)

lemma last_part (d : ContinuousMap.Homotopy a b) (e : ContinuousMap.Homotopy b c)
    (t : I) (x : X) : d.trans e (avg 1 t,x) = e (t,x) :=
  (trans_at d e _ x).trans (lastHalf (atX d x) (atX e x) t)

lemma avg0 : avg 0 0 = 0 := Subtype.ext (by simp [avg])
lemma avg1 : avg 1 1 = 1 := Subtype.ext (by norm_num [avg])

def earlier [T2Space X] (d : ContinuousMap.Homotopy a b) (e : ContinuousMap.Homotopy b c) :
    Over (pathBase d.toContinuousMap) (pathBase (d.trans e).toContinuousMap) :=
  ⟨⟨fun x => (avg x.1 0,x.2),by unfold avg; fun_prop⟩,fun x => first_part d e _ _⟩

end

local notation "T" => Tobj M D


def outerL (U : Base B) (d : ContinuousMap.Homotopy z (box F P Q).f) :
    ContinuousMap.Homotopy (box F (target P Q z) U).f (box F (box F P Q) U).f where
  toFun x := F.sum (d (x.1,x.2.1),U.f x.2.2)
  continuous_toFun := by fun_prop
  map_zero_left x := congrArg (fun a => F.sum (a,U.f x.2)) (d.apply_zero _)
  map_one_left x := congrArg (fun a => F.sum (a,U.f x.2)) (d.apply_one _)

def outerR (U : Base B) (d : ContinuousMap.Homotopy z (box F P Q).f) :
    ContinuousMap.Homotopy (box F U (target P Q z)).f (box F U (box F P Q)).f where
  toFun x := F.sum (U.f x.2.1,d (x.1,x.2.2))
  continuous_toFun := by fun_prop
  map_zero_left x := congrArg (fun a => F.sum (U.f x.1,a)) (d.apply_zero _)
  map_one_left x := congrArg (fun a => F.sum (U.f x.1,a)) (d.apply_one _)

variable (ext : ExtType F M D) (nat : Natural F M D ext)
include nat

lemma natL (u : Over P Q) (U : Base B) :
    letI := D.derivedTensor
    (D.e.functor.map (M.arrow u) ▷ T U) ≫ (ext Q U).hom =
    (ext P U).hom ≫ D.e.functor.map (M.arrow (boxMap F u (.id U))) := by
  let _ := D.derivedTensor
  unfold Natural at nat
  have h := nat u (.id U)
  have i : M.arrow (.id U) = 𝟙 _ := by unfold Realization.arrow; rw [M.identity,L.map_id]; rfl
  rwa [i,D.e.functor.map_id,tensorHom_id] at h

lemma natR (u : Over P Q) (U : Base B) :
    letI := D.derivedTensor
    (T U ◁ D.e.functor.map (M.arrow u)) ≫ (ext U Q).hom =
    (ext U P).hom ≫ D.e.functor.map (M.arrow (boxMap F (.id U) u)) := by
  let _ := D.derivedTensor
  unfold Natural at nat
  have h := nat (.id U) u
  have i : M.arrow (.id U) = 𝟙 _ := by unfold Realization.arrow; rw [M.identity,L.map_id]; rfl
  rwa [i,D.e.functor.map_id,id_tensorHom] at h

lemma moveL {l : C((P.X × Q.X) × U.X,B.Space)}
    (d : ContinuousMap.Homotopy z (box F P Q).f)
    (a : ContinuousMap.Homotopy l (box F (target P Q z) U).f) :
    letI := D.derivedTensor
    (D.e.functor.map (sumIso M w d).hom ▷ T U) ≫ (ext (box F P Q) U).hom =
    (ext (target P Q z) U).hom ≫ D.e.functor.map (sumIso M w a).inv ≫
      D.e.functor.map (sumIso (P := box F P Q) (Q := U) (F := F) M w (a.trans (outerL U d))).hom := by
  let _ := D.derivedTensor
  let b := outerL U d
  let c := a.trans b
  let i : Over (box F (pathBase d.toContinuousMap) U) (pathBase c.toContinuousMap) :=
    ⟨⟨fun x => (avg 1 x.1.1,x.1.2,x.2),by unfold avg; fun_prop⟩,
      fun x => last_part a b x.1.1 (x.1.2,x.2)⟩
  let j := earlier a b
  let v := lastFace (F := F) (P := box F P Q) (Q := U) c
  let u := firstFace (F := F) (P := box F P Q) (Q := U) c
  have e : v = (boxMap F (lastFace d) (.id U)).thenMap i :=
    overExt (fun x => Prod.ext avg1.symm rfl)
  have g : u = (firstFace (P := target P Q z) (Q := U) (F := F) a).thenMap j := overExt (fun x => Prod.ext avg0.symm rfl)
  have s := arrowSquare M (boxMap F (firstFace d) (.id U)) i (lastFace a) j (fun _ => rfl)
  have : IsIso (M.arrow v) := w v (sectionWeak _ 1)
  apply (cancel_mono (D.e.functor.map (M.arrow v))).mp
  have k : D.e.functor.map (sumIso (P := box F P Q) (Q := U) (F := F) M w c).hom ≫
      D.e.functor.map (M.arrow v) = D.e.functor.map (M.arrow u) := by
    rw [← D.e.functor.map_comp,sumIso_face]
  rw [Category.assoc,Category.assoc,Category.assoc,k,e,g,arrowThen,arrowThen,
    D.e.functor.map_comp (M.arrow (boxMap _ _ _)),D.e.functor.map_comp,
    ← Category.assoc (ext _ _).hom,← natL M D ext nat,← Category.assoc,← Category.assoc,
    ← comp_whiskerRight,← D.e.functor.map_comp,sumIso_face,natL M D ext nat,
    Category.assoc,← D.e.functor.map_comp,s,D.e.functor.map_comp]
  have r := sumIso_face (P := target P Q z) (Q := U) (F := F) M w a
  rw [← r,D.e.functor.map_comp,Category.assoc,← Category.assoc (D.e.functor.map (sumIso (P := target P Q z) (Q := U) (F := F) M w a).inv),
    ← D.e.functor.map_comp,← D.e.functor.map_comp,Iso.inv_hom_id,D.e.functor.map_id,Category.id_comp]

lemma moveR {l : C(U.X × P.X × Q.X,B.Space)}
    (d : ContinuousMap.Homotopy z (box F P Q).f)
    (a : ContinuousMap.Homotopy l (box F U (target P Q z)).f) :
    letI := D.derivedTensor
    (T U ◁ D.e.functor.map (sumIso M w d).hom) ≫ (ext U (box F P Q)).hom =
    (ext U (target P Q z)).hom ≫ D.e.functor.map (sumIso M w a).inv ≫
      D.e.functor.map (sumIso (P := U) (Q := box F P Q) (F := F) M w (a.trans (outerR U d))).hom := by
  let _ := D.derivedTensor
  let b := outerR U d
  let c := a.trans b
  let i : Over (box F U (pathBase d.toContinuousMap)) (pathBase c.toContinuousMap) :=
    ⟨⟨fun x => (avg 1 x.2.1,x.1,x.2.2),by unfold avg; fun_prop⟩,
      fun x => last_part a b x.2.1 (x.1,x.2.2)⟩
  let j := earlier a b
  let v := lastFace (F := F) (P := U) (Q := box F P Q) c
  let u := firstFace (F := F) (P := U) (Q := box F P Q) c
  have e : v = (boxMap F (.id U) (lastFace d)).thenMap i :=
    overExt (fun x => Prod.ext avg1.symm rfl)
  have g : u = (firstFace (P := U) (Q := target P Q z) (F := F) a).thenMap j := overExt (fun x => Prod.ext avg0.symm rfl)
  have s := arrowSquare M (boxMap F (.id U) (firstFace d)) i (lastFace a) j (fun _ => rfl)
  have : IsIso (M.arrow v) := w v (sectionWeak _ 1)
  apply (cancel_mono (D.e.functor.map (M.arrow v))).mp
  have k : D.e.functor.map (sumIso (P := U) (Q := box F P Q) (F := F) M w c).hom ≫
      D.e.functor.map (M.arrow v) = D.e.functor.map (M.arrow u) := by
    rw [← D.e.functor.map_comp,sumIso_face]
  rw [Category.assoc,Category.assoc,Category.assoc,k,e,g,arrowThen,arrowThen,
    D.e.functor.map_comp (M.arrow (boxMap _ _ _)),D.e.functor.map_comp,
    ← Category.assoc (ext _ _).hom,← natR M D ext nat,← Category.assoc,← Category.assoc,
    ← whiskerLeft_comp,← D.e.functor.map_comp,sumIso_face,natR M D ext nat,
    Category.assoc,← D.e.functor.map_comp,s,D.e.functor.map_comp]
  have r := sumIso_face (P := U) (Q := target P Q z) (F := F) M w a
  rw [← r,D.e.functor.map_comp,Category.assoc,← Category.assoc (D.e.functor.map (sumIso (P := U) (Q := target P Q z) (F := F) M w a).inv),
    ← D.e.functor.map_comp,← D.e.functor.map_comp,Iso.inv_hom_id,D.e.functor.map_id,Category.id_comp]



open DayTriple DayUnit Generator
variable {R : ThomRingSpec.Ring M.A} {r s t : ℕ}

lemma productL {l : C((P.X × Q.X) × U.X,B.Space)}
    (p : Placed R P Q r s z) (j : Placed R (target P Q z) U (r+s) t l)
    (d : ContinuousMap.Homotopy z (box F P Q).f)
    (a : ContinuousMap.Homotopy l (box F (target P Q z) U).f)
    (h : Computes M D F w ext p d) (k : Computes M D F w ext j a) :
    letI := D.derivedTensor
    ((evalRank M D P r ⊗ₘ evalRank M D Q s) ⊗ₘ evalRank M D U t) ≫
      ((ext P Q).hom ▷ T U) ≫ (ext (box F P Q) U).hom =
    (binary M D p.compatible ▷ orthQ.obj (freeAt M U t)) ≫ binary M D j.compatible ≫
      evalRank M D (target (target P Q z) U l) (r+s+t) ≫
      D.e.functor.map (sumIso (P := box F P Q) (Q := U) (F := F) M w (a.trans (outerL U d))).hom := by
  let _ := D.derivedTensor
  rw [tensorHom_comp_whiskerRight_assoc,on_computes M D F w ext p d h,
    ← whiskerRight_comp_tensorHom_assoc,← tensorHom_comp_whiskerRight_assoc,
    moveL M D w ext nat d a,← Category.assoc (_ ⊗ₘ _),on_computes M D F w ext j a k]
  simp only [Category.assoc,← D.e.functor.map_comp,Iso.hom_inv_id_assoc]

lemma productR {l : C(U.X × P.X × Q.X,B.Space)}
    (p : Placed R P Q r s z) (j : Placed R U (target P Q z) t (r+s) l)
    (d : ContinuousMap.Homotopy z (box F P Q).f)
    (a : ContinuousMap.Homotopy l (box F U (target P Q z)).f)
    (h : Computes M D F w ext p d) (k : Computes M D F w ext j a) :
    letI := D.derivedTensor
    (evalRank M D U t ⊗ₘ (evalRank M D P r ⊗ₘ evalRank M D Q s)) ≫
      (T U ◁ (ext P Q).hom) ≫ (ext U (box F P Q)).hom =
    (orthQ.obj (freeAt M U t) ◁ binary M D p.compatible) ≫ binary M D j.compatible ≫
      evalRank M D (target U (target P Q z) l) (t+(r+s)) ≫
      D.e.functor.map (sumIso (P := U) (Q := box F P Q) (F := F) M w (a.trans (outerR U d))).hom := by
  let _ := D.derivedTensor
  rw [tensorHom_comp_whiskerLeft_assoc,on_computes M D F w ext p d h,
    ← whiskerLeft_comp_tensorHom_assoc,← tensorHom_comp_whiskerLeft_assoc,
    moveR M D w ext nat d a,← Category.assoc (_ ⊗ₘ _),on_computes M D F w ext j a k]
  simp only [Category.assoc,← D.e.functor.map_comp,Iso.hom_inv_id_assoc]

variable {k : C(Q.X × U.X,B.Space)} {l : C((P.X × Q.X) × U.X,B.Space)}
    {m : C(P.X × Q.X × U.X,B.Space)}

theorem assoc_of_computes
    (p : Placed R P Q r s z) (q : Placed R Q U s t k)
    (j₁ : Placed R (target P Q z) U (r+s) t l)
    (j₂ : Placed R P (target Q U k) r (s+t) m)
    (d : ContinuousMap.Homotopy z (box F P Q).f)
    (e : ContinuousMap.Homotopy k (box F Q U).f)
    (a : ContinuousMap.Homotopy l (box F (target P Q z) U).f)
    (b : ContinuousMap.Homotopy m (box F P (target Q U k)).f)
    (hp : Presented P r) (hq : Presented Q s) (hu : Presented U t)
    (c₁ : Computes M D F w ext p d) (c₂ : Computes M D F w ext q e)
    (c₃ : Computes M D F w ext j₁ a) (c₄ : Computes M D F w ext j₂ b)
    (h : (sumIso (P := box F P Q) (Q := U) (F := F) M w (a.trans (outerL U d))).hom ≫
        M.arrow (assocLeft F P Q U) = M.arrow (rebracket F p q j₁ j₂) ≫
        (sumIso (P := P) (Q := box F Q U) (F := F) M w (b.trans (outerR P e))).hom ≫
        M.arrow (assocRight F P Q U)) :
    letI := D.derivedTensor
    ((ext P Q).hom ▷ T U) ≫ (ext _ _).hom ≫ D.e.functor.map (M.arrow (assocLeft F P Q U)) =
    (α_ _ _ _).hom ≫ (T P ◁ (ext Q U).hom) ≫ (ext _ _).hom ≫
      D.e.functor.map (M.arrow (assocRight F P Q U)) := by
  let _ := D.derivedTensor
  have := evalRank_iso M D w hp
  have := evalRank_iso M D w hq
  have := evalRank_iso M D w hu
  apply (cancel_epi ((evalRank M D P r ⊗ₘ evalRank M D Q s) ⊗ₘ evalRank M D U t)).mp
  rw [associator_naturality_assoc]
  have hl := productL M D w ext nat p j₁ d a c₁ c₃
  have hr := productR M D w ext nat q j₂ e b c₂ c₄
  erw [reassoc_of% hl,reassoc_of% hr]
  rw [← D.e.functor.map_comp,h,D.e.functor.map_comp,D.e.functor.map_comp]
  have ht := derived_triple M D F p q j₁ j₂
  erw [reassoc_of% ht]

end TriplePath

namespace Construction
open Filtration Filtration.Reedy Generator OrthogonalComparison OrthogonalSpec
variable {F : BottSystem B} {M : Realization B} (C : Construction F M) {P Q : Base B}

/-- At any covering stage the actual binary model computes using precisely
that stage's ranks, placement and homotopy. -/
theorem computes_at (w : M.Invariance) (i : Filtration.Index)
    (a : Covered C.exhaustion P i) (b : Covered C.exhaustion Q i) :
    DayUnit.Computes M C.day F w (C.toBinaryModel w).ext
      (Placed.pull (sectionAtStage C.exhaustion a) (sectionAtStage C.exhaustion b)
        (Placed.pull (classify C.exhaustion P i) (classify C.exhaustion Q i) (C.charts.placed i)))
      (restrictSum (restrictSum (C.charts.path i) (classify C.exhaustion P i)
        (classify C.exhaustion Q i)) (sectionAtStage C.exhaustion a)
          (sectionAtStage C.exhaustion b)) := by
  let _ := C.day.tensor
  let j := sectionAtStage C.exhaustion a
  let k := sectionAtStage C.exhaustion b
  let u := inc C.exhaustion P i
  let v := inc C.exhaustion Q i
  have q : M.arrow (boxMap F j k) ≫ M.arrow (boxMap F u v) = 𝟙 _ := by
    rw [← arrowThen,show (boxMap F j k).thenMap (boxMap F u v) = Over.id (box F P Q)
      from overExt (fun _ => rfl)]
    unfold Realization.arrow
    rw [M.identity,CategoryTheory.Functor.map_id]
    rfl
  have h := congrArg (fun f => orthQ.map (reindex M j (C.charts.rank i) ⊗ₘ
    reindex M k (C.charts.rank i)) ≫ f) (C.onGenerators w P Q i)
  unfold ChartsAt.product at h
  rw [← Category.assoc,← inputs_natural,Category.assoc,← Category.assoc (orthQ.map (derived.map (M.map j) ⊗ₘ derived.map (M.map k))),← Functor.map_comp,tensorHom_comp_tensorHom,
    retraction M j u (fun _ => rfl),retraction M k v (fun _ => rfl),id_tensorHom_id,
    CategoryTheory.Functor.map_id,Category.id_comp,← Category.assoc (orthQ.map (reindex M j (C.charts.rank i) ⊗ₘ reindex M k (C.charts.rank i))),transported_natural,
    Category.assoc,← Functor.map_comp,q,CategoryTheory.Functor.map_id,Category.comp_id] at h
  exact h


theorem computes_cofinal (w : M.Invariance) (N : ℕ)
    (hp : CompactSpace P.X ∨ ∃ r, Presented P r)
    (hq : CompactSpace Q.X ∨ ∃ s, Presented Q s) :
    ∃ (r : ℕ) (z : C(P.X × Q.X,B.Space)) (p : Placed C.ring P Q r r z)
      (d : ContinuousMap.Homotopy z (box F P Q).f),
      N ≤ r ∧ Presented P r ∧ Presented Q r ∧ Presented (target P Q z) (r+r) ∧
      DayUnit.Computes M C.day F w (C.toBinaryModel w).ext p d := by
  obtain ⟨i,a⟩ := eventuallyCovered C.exhaustion P hp
  obtain ⟨j,b⟩ := eventuallyCovered C.exhaustion Q hq
  let n : Filtration.Index := max (max i j) ⟨N⟩
  have hn : StrictMono (fun m : ℕ => C.charts.rank ⟨m⟩) :=
    fun _ _ h => C.charts.increasing h
  have e := C.computes_at w n (a n (le_trans (le_max_left _ _) (le_max_left _ _)))
    (b n (le_trans (le_max_right _ _) (le_max_left _ _)))
  refine ⟨_,_,_,_,le_trans (hn.id_le N) (C.charts.increasing.monotone (le_max_right _ _)),
    ?_,?_,?_,e⟩
  · exact ((C.charts.pres n).pull (classify C.exhaustion P n)).pull
      (sectionAtStage C.exhaustion (a n (le_trans (le_max_left _ _) (le_max_left _ _))))
  · exact ((C.charts.pres n).pull (classify C.exhaustion Q n)).pull
      (sectionAtStage C.exhaustion (b n (le_trans (le_max_right _ _) (le_max_left _ _))))
  · exact ((C.charts.sum n).pull (mapTarget (classify C.exhaustion P n)
      (classify C.exhaustion Q n) _)).pull (mapTarget (sectionAtStage C.exhaustion
        (a n (le_trans (le_max_left _ _) (le_max_left _ _)))) (sectionAtStage C.exhaustion
        (b n (le_trans (le_max_right _ _) (le_max_left _ _)))) _)

end Construction

namespace DayUnit
open Generator OrthogonalComparison OrthogonalSpec
variable {F : BottSystem B} {M : Realization B} {D : DayModel} {P Q : Base B}
    {R : ThomRingSpec.Ring M.A} {w : M.Invariance} {ext : ExtType F M D}

/-- Reduce computation at arbitrary presentation ranks to the change of
free inputs from one known computation. -/
theorem computes_iff_change (x y : Ranks M P Q)
    {z z' : C(P.X × Q.X,B.Space)}
    (p : Placed R P Q x.r x.s z) (d : ContinuousMap.Homotopy z (box F P Q).f)
    (q : Placed R P Q y.r y.s z') (e : ContinuousMap.Homotopy z' (box F P Q).f)
    (known : Computes M D F w ext q e) :
    Computes M D F w ext p d ↔
      (x.change D y).hom ≫ transportedProduct D w q e = transportedProduct D w p d := by
  let _ := D.tensor
  unfold Computes at known ⊢
  rw [← known]
  let f := (onModels F M D (resolved M D) ext P Q).hom ≫ (resolved M D (box F P Q)).iso.hom
  change (x.inputs D).hom ≫ f = _ ↔
    ((x.inputs D).hom ≫ (y.inputs D).inv) ≫ (y.inputs D).hom ≫ f = _
  rw [Category.assoc,Iso.inv_hom_id_assoc]

end DayUnit

namespace Interchange.Mixed
open Coordinates
set_option maxHeartbeats 1600000

/-- From the ordered list of blocks k,l,r,s to their positions in k,r,l,s. -/
def blocks (r s k l : ℕ) : Equiv.Perm (Fin (r+k+(s+l))) where
  toFun i := ⟨if i.val < k then i.val else if i.val < k+l then i.val+r else
    if i.val < k+l+r then i.val-l else i.val, by split_ifs <;> omega⟩
  invFun i := ⟨if i.val < k then i.val else if i.val < k+r then i.val+l else
    if i.val < k+r+l then i.val-r else i.val, by split_ifs <;> omega⟩
  left_inv i := by apply Fin.ext; simp only; split_ifs <;> omega
  right_inv i := by apply Fin.ext; simp only; split_ifs <;> omega

theorem blocks_vec (r s k l : ℕ) (a b x y : Stream) :
    permute (Coordinates.twice (blocks r s k l))
      (vec (2*(r+k+(s+l))) (cat (2*(r+k)) (cat (2*k) a x) (cat (2*l) b y))) =
    vec (2*(r+k+(s+l))) (cat (2*k) a (cat (2*l) b (cat (2*r) x y))) := by
  ext i
  change cat _ _ _ (Coordinates.twice (blocks r s k l) i).val = cat _ _ _ i.val
  have h : (Coordinates.twice (blocks r s k l) i).val =
      if i.val < 2*k then i.val else if i.val < 2*(k+l) then i.val+2*r else
        if i.val < 2*(k+l+r) then i.val-2*l else i.val := by
    rw [twice_val]
    simp only [blocks,Equiv.coe_fn_mk]
    split_ifs <;> omega
  rw [h]
  split_ifs <;> simp only [cat] <;> split_ifs <;> try omega
  all_goals first | rfl | congr 1 <;> omega

theorem total (r s k l : ℕ) : 2*(r+s+l+k) = 2*(r+k+(s+l)) := by omega

theorem ramps (r s k l : ℕ) (j : OrthogonalSpec.J (2*(r+k+(s+l))) (2*(r+k+(s+l))))
    (h : ∀ x, sends j x (permute (Coordinates.twice (blocks r s k l)) x)) (t u : Times) :
    compose j (compose (castJ (Nat.mul_add 2 (r+k) (s+l)).symm)
      (directSum (ramp r t k) (ramp s u l))) =
    compose (castJ (total r s k l)) (compose (ramp (r+s+l) t k)
      (compose (ramp (r+s) u l) (castJ (Nat.mul_add 2 r s).symm))) := by
  rcases ramp_cases t k with ht|⟨a,ha⟩
  · simp [ht]
  rcases ramp_cases u l with hu|⟨b,hb⟩
  · simp [hu]
  apply jext
  intro z
  obtain ⟨v,w,rfl⟩ := decomp z
  obtain ⟨x,rfl⟩ := exists_stream v
  obtain ⟨y,rfl⟩ := exists_stream w
  have e := (ha r x).ds (hb s y)
  rw [vec_join,vec_join] at e
  rw [vec_join]
  have hj := h (vec (2*(r+k+(s+l))) (cat (2*(r+k)) (cat (2*k) a x) (cat (2*l) b y)))
  rw [blocks_vec] at hj
  refine ⟨_,(e.comp (castJ_sends (Nat.mul_add 2 (r+k) (s+l)).symm _)).comp hj,?_⟩
  exact (((castJ_sends (Nat.mul_add 2 r s).symm _).comp (hb (r+s) _)).comp
    (ha (r+s+l) _)).comp (castJ_sends _ _)

def paired {A B T : Sp.{0}} (d : Day A B T) (r s : ℕ)
    (x : A.val.level (2*r)) (y : B.val.level (2*s)) : T.val.level (2*(r+s)) :=
  OrderedSmash.castSpace (congrArg T.val.level (Nat.mul_add 2 r s).symm) (d.p _ _ x y)

/-- One path works simultaneously for all spectra, Day pairings and suspension parameters. -/
theorem shuffle (r s k l : ℕ) :
    ∃ p : C(I,OrthogonalSpec.J (2*(r+k+(s+l))) (2*(r+k+(s+l)))), p 0 = unit _ ∧
      ∀ (A B T : Sp.{0}) (d : Day A B T) (t u : Times)
        (x : A.val.level (2*r)) (y : B.val.level (2*s)),
      T.val.act (p 1) (paired d (r+k) (s+l) (rise A r t x k) (rise B s u y l)) =
        OrderedSmash.castSpace (congrArg T.val.level (total r s k l))
          (rise T (r+s+l) t (rise T (r+s) u (paired d r s x y) l) k) := by
  obtain ⟨p,h,hp⟩ := path_perm _ (twice_sign (blocks r s k l))
  refine ⟨p,h,?_⟩
  intro A B T d t u x y
  have e := congrArg (fun i => T.val.act i (d.p (2*r) (2*s) x y)) (ramps r s k l _ hp t u)
  simp only [T.property.composition,castJ_act,ramp_act] at e
  rw [← ramp_act,← ramp_act]
  unfold paired
  rw [show d.p _ _ (A.val.act (ramp r t k) x) (B.val.act (ramp s u l) y) = _ from (pairing d).nat (ramp r t k) (ramp s u l) x y]
  exact e


open Generator
variable {B : BU} (M : Realization B) (D : DayModel) {P Q : Base B} {r s : ℕ}

abbrev sourceFree (P Q : Base B) (r s : ℕ) :=
  Enriched.F (Cell.rankSmash M P Q r s) (2*(r+s))

def enter (P Q : Base B) (r s : ℕ) : letI := D.tensor
    sourceFree M P Q r s ≅ plain M P r ⊗ plain M Q s :=
  letI := D.tensor
  dayIn (D.d (plain M P r) (plain M Q s)) (Nat.mul_add 2 r s).symm

abbrev element (P Q : Base B) (r s : ℕ) (x : level P M.A r) (y : level Q M.A s) :=
  gen (2*(r+s)) (Cell.rankSmash M P Q r s)
    (SpaceBridge.smashPoint (level P M.A r) (level Q M.A s) x y)

lemma enter_element (x : level P M.A r) (y : level Q M.A s) :
    (enter M D P Q r s).hom.level _ (element M P Q r s x y) =
      paired (D.d (plain M P r) (plain M Q s)) r s
        (gen _ (rankSpace M P r) x) (gen _ (rankSpace M Q s) y) := by
  have aux {A : Sp.{0}} {a b : ℕ} (e : a = b) (z : A.val.level a) :
      HEq (OrderedSmash.castSpace (congrArg A.val.level e) z) z := by subst b; rfl
  exact eq_of_heq ((dayIn_gen (D.d (plain M P r) (plain M Q s))
    (Nat.mul_add 2 r s).symm x y).trans (aux (A := _) (Nat.mul_add 2 r s).symm _).symm)

lemma paired_map {A B T A' B' T' : Sp.{0}} (d : Day A B T) (d' : Day A' B' T')
    (f : A ⟶ A') (g : B ⟶ B') (h : T ⟶ T') (w : PushoutProductSpec.induced d d' f g h)
    (x : A.val.level (2*r)) (y : B.val.level (2*s)) :
    h.level _ (paired d r s x y) = paired d' r s (f.level _ x) (g.level _ y) := by
  exact (OrderedSmash.map_cast (restriction.map h) (Nat.mul_add 2 r s).symm _).trans
    (congrArg (OrderedSmash.castSpace (congrArg T'.val.level (Nat.mul_add 2 r s).symm)) (w _ _ x y))

def descend (hp : Presented P r) (hq : Presented Q s) (k l : ℕ) :
    letI := D.tensor
    sourceFree M P Q (r+k) (s+l) ⟶ plain M P r ⊗ plain M Q s :=
  letI := D.tensor
  (enter M D P Q (r+k) (s+l)).hom ≫
    (down M hp (Nat.le_add_right r k) ⊗ₘ down M hq (Nat.le_add_right s l))

/-- The transition of free Day inputs can be represented after localization
by a map with the exact ordered suspension formula on all generators. -/
theorem ordered_descend (hp : Presented P r) (hq : Presented Q s) (k l : ℕ) :
    letI := D.tensor
    let T := plain M P r ⊗ plain M Q s
    ∃ f : sourceFree M P Q (r+k) (s+l) ⟶ T,
      orthQ.map f = orthQ.map (descend M D hp hq k l) ∧
      ∀ (t u : Times) (x : level P M.A r) (y : level Q M.A s),
        f.level _ (element M P Q (r+k) (s+l) (raiseBy (M.obj P) r t x k)
          (raiseBy (M.obj Q) s u y l)) =
        OrderedSmash.castSpace (congrArg T.val.level (total r s k l))
          (rise T (r+s+l) t (rise T (r+s) u
            ((enter M D P Q r s).hom.level _ (element M P Q r s x y)) l) k) := by
  letI := D.tensor
  obtain ⟨p,h,e⟩ := shuffle r s k l
  let f := descend M D hp hq k l
  refine ⟨rotate p f ≫ Paths.eval _ 1,?_,?_⟩
  · rw [Functor.map_comp,← Paths.eq,← Functor.map_comp,rotate_start _ h]
  intro t u x y
  let d := D.d (plain M P r) (plain M Q s)
  rw [rotate_eval,enter_element]
  unfold f descend
  change (plain M P r ⊗ plain M Q s).val.act (p 1) ((down M hp (Nat.le_add_right r k) ⊗ₘ down M hq (Nat.le_add_right s l)).level _
    ((enter M D P Q (r+k) (s+l)).hom.level _ (element M P Q (r+k) (s+l) (raiseBy (M.obj P) r t x k) (raiseBy (M.obj Q) s u y l)))) = _
  rw [enter_element,paired_map _ d _ _ _ (D.maps _ _),down_gen,down_gen]
  exact e _ _ _ d t u _ _

/-- Express the change of ranks on the unreplaced sequential free cells.
The legs and the canonical free inputs are both inverted here. -/
def identify (x : Ranks M P Q) : letI := D.tensor
    orthQ.obj (tens D (Cell.cell M P x.r) (Cell.cell M Q x.s)) ≅
    orthQ.obj (freeAt M P x.r ⊗ freeAt M Q x.s) := by
  let _ := D.tensor
  have h : IsIso (orthQ.map (tm D (Cell.leg M P x.r) (Cell.leg M Q x.s))) :=
    orthWeak.Q_inverts _ (tm_weak D (Cell.baseLeg_weak M x.left) (Cell.baseLeg_weak M x.right))
  exact asIso (orthQ.map (tm D (Cell.leg M P x.r) (Cell.leg M Q x.s))) ≪≫ (x.inputs D).symm

theorem identify_change (x y : Ranks M P Q) (a : x.r ≤ y.r) (b : x.s ≤ y.s) :
    (identify M D y).hom ≫ (y.change D x).hom =
    orthQ.map (tm D (Cell.lower M x.left a) (Cell.lower M x.right b)) ≫
      (identify M D x).hom := by
  let _ := D.tensor
  change (orthQ.map (tm D (Cell.leg M P y.r) (Cell.leg M Q y.s)) ≫ (y.inputs D).inv) ≫ (y.inputs D).hom ≫ (x.inputs D).inv =
    _ ≫ orthQ.map (tm D (Cell.leg M P x.r) (Cell.leg M Q x.s)) ≫ (x.inputs D).inv
  rw [Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc,← Functor.map_comp,
    tm_comp,Cell.lower_leg,Cell.lower_leg]

def liftInputs (P Q : Base B) (r s : ℕ) :=
  letI := D.tensor
  Cell.left (2*r) (generators M P r) ⊗ₘ Cell.left (2*s) (generators M Q s)

theorem identify_input (x : Ranks M P Q) :
    orthQ.map (tm D (fromApprox M P x.r) (fromApprox M Q x.s)) ≫ (identify M D x).hom =
      orthQ.map (liftInputs M D P Q x.r x.s) := by
  let _ := D.tensor
  apply (cancel_mono (x.inputs D).hom).mp
  rw [Category.assoc]
  change _ ≫ (orthQ.map (tm D (Cell.leg M P x.r) (Cell.leg M Q x.s)) ≫ (x.inputs D).inv) ≫ (x.inputs D).hom =
    _ ≫ orthQ.map (input M P x.r ⊗ₘ input M Q x.s)
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  symm
  unfold liftInputs tm
  rw [← Functor.map_comp,← Functor.map_comp,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  apply tensorCongr D _ _ ⟨derivedCof D _,derivedCof D _,derivedCof D _,derivedCof D _⟩
  · rw [Functor.map_comp,Functor.map_comp]
    exact Cell.input_formula M P x.r
  · rw [Functor.map_comp,Functor.map_comp]
    exact Cell.input_formula M Q x.s

def toPlain (x : Ranks M P Q) :
    letI := D.tensor
    orthQ.obj (freeAt M P x.r ⊗ freeAt M Q x.s) ⟶
      orthQ.obj (plain M P x.r ⊗ plain M Q x.s) :=
  letI := D.tensor
  (identify M D x).inv ≫ orthQ.map
    (Cell.left (2*x.r) (rankSpace M P x.r) ⊗ₘ Cell.left (2*x.s) (rankSpace M Q x.s))

theorem toPlain_eq (x : Ranks M P Q) :
    letI := D.tensor
    toPlain M D x = orthQ.map (onFree M P x.r ⊗ₘ onFree M Q x.s) := by
  let _ := D.tensor
  have : IsIso (orthQ.map (liftInputs M D P Q x.r x.s)) :=
    invertedTensor D _ _ (Cell.left_weak _ (Generator.cofibrant (rankSpace M P x.r)))
      (Cell.left_weak _ (Generator.cofibrant (rankSpace M Q x.s)))
      ⟨derivedCof D _,freeAt_cof M D P _,derivedCof D _,freeAt_cof M D Q _⟩
  apply (cancel_epi (orthQ.map (liftInputs M D P Q x.r x.s))).mp
  unfold toPlain
  conv_lhs => rw [← identify_input M D x,Category.assoc,Iso.hom_inv_id_assoc]
  unfold tm liftInputs onFree fromApprox
  rw [← Functor.map_comp,← Functor.map_comp,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
    Cell.left_natural,Cell.left_natural]

theorem change_plain (x y : Ranks M P Q) (a : x.r ≤ y.r) (b : x.s ≤ y.s) :
    letI := D.tensor
    (y.change D x).hom ≫ orthQ.map (onFree M P x.r ⊗ₘ onFree M Q x.s) =
      orthQ.map (onFree M P y.r ⊗ₘ onFree M Q y.s) ≫
        orthQ.map (down M x.left a ⊗ₘ down M x.right b) := by
  let _ := D.tensor
  rw [← toPlain_eq M D x,← toPlain_eq M D y]
  apply (cancel_epi (identify M D y).hom).mp
  unfold toPlain
  rw [← Category.assoc,identify_change M D x y a b,Category.assoc,Iso.hom_inv_id_assoc,
    ← Category.assoc (identify M D y).hom,Iso.hom_inv_id_assoc,← Functor.map_comp,← Functor.map_comp]
  unfold tm
  rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,down_left,down_left]

def projectSmash (P Q : Base B) (r s : ℕ) :=
  freeMapAt (K := spaceSmash (generators M P r) (generators M Q s))
    (N := Cell.rankSmash M P Q r s) (2*(r+s))
    (smashMap (project (rankSpace M P r)) (project (rankSpace M Q s)))

theorem projected_change (x : Ranks M P Q) (k l : ℕ) :
    letI := D.tensor
    let y : Ranks M P Q := ⟨x.r+k,x.s+l,x.left.later (Nat.le_add_right _ _),
      x.right.later (Nat.le_add_right _ _),x.a,x.b⟩
    orthQ.map (dayIn (D.d (freeAt M P y.r) (freeAt M Q y.s)) (Nat.mul_add 2 y.r y.s).symm).hom ≫
      (y.change D x).hom ≫ orthQ.map (onFree M P x.r ⊗ₘ onFree M Q x.s) =
    orthQ.map (projectSmash M P Q y.r y.s) ≫ orthQ.map (descend M D x.left x.right k l) := by
  let _ := D.tensor
  let y : Ranks M P Q := ⟨x.r+k,x.s+l,x.left.later (Nat.le_add_right _ _),
      x.right.later (Nat.le_add_right _ _),x.a,x.b⟩
  have e := dayIn_natural (D.d (freeAt M P y.r) (freeAt M Q y.s))
    (D.d (plain M P y.r) (plain M Q y.s)) (Nat.mul_add 2 y.r y.s).symm
    (project (rankSpace M P y.r)) (project (rankSpace M Q y.s))
    (onFree M P y.r ⊗ₘ onFree M Q y.s) (D.maps _ _)
  dsimp only
  rw [change_plain M D x y (Nat.le_add_right _ k) (Nat.le_add_right _ l),
    ← Category.assoc,← Functor.map_comp,e,Functor.map_comp,Category.assoc,← Functor.map_comp]
  rfl

open Generator.Cell
variable {K N : Spaces.Objects.{0}} {n : ℕ} {Y : Seq.{0}}

lemma stage_left (a : BasedMap K.val N.val) (c : liftsTrivial K) :
    stage (Y := seq n N) c ((unitAt n N).comp a) ≫ left n N =
      freeMapAt (K := K) (N := N) n a := by
  apply (cancel_mono (Cell.freeIso n N).hom).mp
  unfold Cell.left
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply (freeEquiv (a := n) (K := K) (X := prolongFunctor.obj (seq n N))).injective
  apply BasedMap.ext
  intro x
  exact (stage_reduce (Y := seq n N) c ((unitAt n N).comp a) x).trans
    (prolongFreeIso_gen (free n N) (a x)).symm

theorem left_of_test (a : BasedMap K.val N.val) (c : liftsTrivial K)
    (h : SpaceTest K N a) (m : ℕ) : IsIso (orthQ.map (left m N)) := by
  have w := stage_of_zero (K := K) (N := N) (Y := seq m N) a c
    (spaceTest_weak a h 0) (unitAt m N) (free m N)
  apply orthWeak.Q_inverts
  apply weak_comp_left _ _ w
  rw [stage_left]
  exact spaceTest_weak a h m

lemma pair_test (P Q : Base B) (r s : ℕ) :
    SpaceTest (spaceSmash (generators M P r) (generators M Q s)) (rankSmash M P Q r s)
      (smashMap (project (rankSpace M P r)) (project (rankSpace M Q s))) := by
  have h : SmashPreservation := preservationOfSmashWeak smashWeak
  have c := Generator.cofibrant (rankSpace M P r)
  have d := Generator.cofibrant (rankSpace M Q s)
  have z := h (A := generators M P r) (B := rankSpace M P r) (C := generators M Q s)
    (D := rankSpace M Q s) _ _ (wellPointed_of_lifts c) (Rank.wellPointed P M.A r)
    (wellPointed_of_lifts d) (Rank.wellPointed Q M.A s)
    (Generator.equivalence _) (Generator.equivalence _)
  exact spaceTest_of_preservation h _ (wellPointed_of_lifts (smashCofibrant c d)) z.1 z.2

def rawIso (P Q : Base B) (r s : ℕ) :=
  letI := left_of_test _ (smashCofibrant (Generator.cofibrant _) (Generator.cofibrant _))
    (pair_test M P Q r s) (2*(r+s))
  asIso (orthQ.map (left (2*(r+s)) (rankSmash M P Q r s)))

variable {M} {R : ThomRingSpec.Ring M.A} {z : C(P.X × Q.X,B.Space)}

def rawProduct (h : Compatible R P Q r s z) :=
  (rawIso M P Q r s).inv ≫ orthQ.map (sumLeg (M := M) h)

lemma output_raw (h : Compatible R P Q r s z) :
    orthQ.map (output (M := M) h) = orthQ.map (projectSmash M P Q r s) ≫ rawProduct (M := M) h := by
  let K := spaceSmash (generators M P r) (generators M Q s)
  have c : liftsTrivial K := smashCofibrant (Generator.cofibrant _) (Generator.cofibrant _)
  have : IsIso (orthQ.map (left (2*(r+s)) K)) := orthWeak.Q_inverts _ (left_weak _ c)
  apply (cancel_epi (orthQ.map (left (2*(r+s)) K))).mp
  unfold rawProduct projectSmash
  rw [output_formula]
  conv_rhs => rw [← Category.assoc,← Functor.map_comp,left_natural,Functor.map_comp,Category.assoc]
  congr 1
  exact (Iso.hom_inv_id_assoc (rawIso M P Q r s) _).symm

theorem product_raw (h : Compatible R P Q r s z) :
    letI := D.tensor
    orthQ.map (productMap (M := M) D h) =
      orthQ.map (onFree M P r ⊗ₘ onFree M Q s) ≫
        orthQ.map (enter M D P Q r s).inv ≫ rawProduct (M := M) h := by
  let _ := D.tensor
  let i := dayIn (D.d (freeAt M P r) (freeAt M Q s)) (Nat.mul_add 2 r s).symm
  have e : i.hom ≫ (onFree M P r ⊗ₘ onFree M Q s) =
      projectSmash M P Q r s ≫ (enter M D P Q r s).hom :=
    dayIn_natural _ _ _ (project (rankSpace M P r)) (project (rankSpace M Q s)) _ (D.maps _ _)
  apply (cancel_epi (orthQ.map i.hom)).mp
  change orthQ.map i.hom ≫ orthQ.map (i.inv ≫ _) = _
  rw [← Functor.map_comp,Iso.hom_inv_id_assoc,output_raw,← Category.assoc,
    ← Functor.map_comp,e,Functor.map_comp,Category.assoc,← Category.assoc (orthQ.map (enter M D P Q r s).hom),
    ← Functor.map_comp,Iso.hom_inv_id,CategoryTheory.Functor.map_id,Category.id_comp]

variable {F : BottSystem B} {w : M.Invariance} {ext : ExtType F M D}

def rawTransport (w : M.Invariance) (p : Placed R P Q r s z)
    (d : ContinuousMap.Homotopy z (box F P Q).f) :=
  rawProduct (M := M) p.compatible ≫
    (resolved M D (target P Q z)).iso.hom ≫ D.e.functor.map (sumIso M w d).hom

lemma transported_raw (p : Placed R P Q r s z)
    (d : ContinuousMap.Homotopy z (box F P Q).f) :
    letI := D.tensor
    transportedProduct D w p d = orthQ.map (onFree M P r ⊗ₘ onFree M Q s) ≫
      orthQ.map (enter M D P Q r s).inv ≫ rawTransport D w p d := by
  let _ := D.tensor
  unfold transportedProduct rawTransport
  rw [product_raw,Category.assoc,Category.assoc]

lemma transported_in (p : Placed R P Q r s z)
    (d : ContinuousMap.Homotopy z (box F P Q).f) :
    letI := D.tensor
    orthQ.map (dayIn (D.d (freeAt M P r) (freeAt M Q s)) (Nat.mul_add 2 r s).symm).hom ≫
      transportedProduct D w p d = orthQ.map (projectSmash M P Q r s) ≫ rawTransport D w p d := by
  let _ := D.tensor
  unfold transportedProduct productMap rawTransport
  rw [← Category.assoc,← Functor.map_comp,Iso.hom_inv_id_assoc,output_raw,Category.assoc]

/-- The comparison at lower ranks is exactly a comparison on the actual
smash of the two high Thom spaces. The map descend may be replaced by
the endpoint of ordered_descend. -/
theorem computes_iff_raw (x : Ranks M P Q) (k l : ℕ) {z' : C(P.X × Q.X,B.Space)}
    (p : Placed R P Q x.r x.s z) (d : ContinuousMap.Homotopy z (box F P Q).f)
    (q : Placed R P Q (x.r+k) (x.s+l) z') (e : ContinuousMap.Homotopy z' (box F P Q).f)
    (known : DayUnit.Computes M D F w ext q e) :
    DayUnit.Computes M D F w ext p d ↔
      orthQ.map (descend M D x.left x.right k l) ≫
        orthQ.map (enter M D P Q x.r x.s).inv ≫ rawTransport D w p d =
      rawTransport D w q e := by
  let _ := D.tensor
  let y : Ranks M P Q := ⟨x.r+k,x.s+l,x.left.later (Nat.le_add_right _ _),
      x.right.later (Nat.le_add_right _ _),x.a,x.b⟩
  let i := dayIn (D.d (freeAt M P y.r) (freeAt M Q y.s)) (Nat.mul_add 2 y.r y.s).symm
  have : IsIso (orthQ.map (projectSmash M P Q y.r y.s)) :=
    orthWeak.Q_inverts _ (spaceTest_weak _ (pair_test M P Q y.r y.s) _)
  rw [DayUnit.computes_iff_change x y p d q e known,← cancel_epi (y.change D x).hom]
  have a : (y.change D x).hom ≫ (x.change D y).hom = 𝟙 _ := (x.change D y).inv_hom_id
  rw [← Category.assoc,a,Category.id_comp,eq_comm,← cancel_epi (orthQ.map i.hom)]
  have h := projected_change M D x k l
  change orthQ.map i.hom ≫ (y.change D x).hom ≫ orthQ.map (onFree M P x.r ⊗ₘ onFree M Q x.s) =
    orthQ.map (projectSmash M P Q y.r y.s) ≫ orthQ.map (descend M D x.left x.right k l) at h
  rw [transported_in,transported_raw,← Category.assoc (y.change D x).hom,
    ← Category.assoc,h,Category.assoc,cancel_epi]

open OrderedSmash

abbrev pairSeq (M : Realization B) (P Q : Base B) (r s : ℕ) :=
  seq (2*(r+s)) (rankSmash M P Q r s)

abbrev seed (M : Realization B) (P Q : Base B) (r s : ℕ)
    (x : level P M.A r) (y : level Q M.A s) :=
  unitAt (2*(r+s)) (rankSmash M P Q r s)
    (pairClass (X := level P M.A r) (Y := level Q M.A s) x y)

def Lowers (M : Realization B) (P Q : Base B) (r s k l : ℕ)
    (g : pairSeq M P Q (r+k) (s+l) ⟶ pairSeq M P Q r s) : Prop :=
  ∀ t u x y, g.hom.level _ (seed M P Q (r+k) (s+l)
      (raiseBy (M.obj P) r t x k) (raiseBy (M.obj Q) s u y l)) =
    castSpace (congrArg (pairSeq M P Q r s).obj.stage (total r s k l))
      (up (pairSeq M P Q r s) (r+s+l) t (up (pairSeq M P Q r s) (r+s) u (seed M P Q r s x y) l) k)

def atRank (M : Realization B) (P Q : Base B) (r s k l : ℕ)
    (z : C(P.X × Q.X,B.Space)) (m : Block.Family M P Q r s z) :
    pairSeq M P Q (r+k) (s+l) ⟶ (M.obj (target P Q z)).E :=
  let A := M.obj (target P Q z)
  extend (Y := A.E) (K := rankSmash M P Q (r+k) (s+l)) (n := 2*(r+k+(s+l)))
    ((castSpace (congrArg A.E.obj.stage (total r s k l))).comp
      ((castSpace (A.stages (r+s+l+k)).1.symm).comp (m k l)))

theorem factor_family (hz : Presented (target P Q z) (r+s)) (m : Block.Family M P Q r s z)
    (o : Ordered M R P Q r s z m) (k l : ℕ) :
    ∃ g : pairSeq M P Q (r+k) (s+l) ⟶ pairSeq M P Q r s,
      Lowers M P Q r s k l g ∧
        g ≫ atRank M P Q r s 0 0 z m = atRank M P Q r s k l z m := by
  let A := M.obj (target P Q z)
  let a : pairSeq M P Q r s ⟶ A.E := atRank M P Q r s 0 0 z m
  let b := atRank M P Q r s k l z m
  let H := rankSmash M P Q (r+k) (s+l)
  let n := 2*(r+k+(s+l))
  have h : Triangles.invertible (a.hom.level n) := by
    apply extend_tail _ _ (presentedTail M hz) (by unfold n; omega)
    exact cast_inv _ (cast_inv _ (invertibleOfHomeo (o.1 0 0)))
  obtain ⟨v,hv,j⟩ := h
  let g := extend (K := H) (Y := pairSeq M P Q r s) (n := n)
    (v.comp ((b.hom.level n).comp (unitAt n H)))
  have eg : g ≫ a = b := by
    apply (free n H _).injective
    apply BasedMap.ext
    intro x
    change a.hom.level n (g.hom.level n (unitAt n H x)) = b.hom.level n (unitAt n H x)
    unfold g
    rw [extend_apply]
    exact j _
  refine ⟨g,?_,eg⟩
  intro t u x y
  apply hv.injective
  have eq (w : H.val) : a.hom.level n (g.hom.level n (unitAt n H w)) =
      b.hom.level n (unitAt n H w) :=
    congrArg (fun f : pairSeq M P Q (r+k) (s+l) ⟶ A.E => f.hom.level n (unitAt n H w)) eg
  unfold seed
  rw [eq]
  dsimp only [n]
  erw [map_cast a (total r s k l),map_up,map_up]
  unfold a b atRank
  erw [extend_apply,extend_apply]
  change castSpace (congrArg A.E.obj.stage (total r s k l))
      (castSpace (A.stages (r+s+l+k)).1.symm (m k l _)) =
    castSpace (congrArg A.E.obj.stage (total r s k l))
      (up A.E (r+s+l) t (up A.E (r+s) u (castSpace (A.stages (r+s)).1.symm (m 0 0 _)) l) k)
  rw [up_stage A (r+s) u,up_stage A (r+s+l) t]
  exact congrArg (fun w => castSpace (congrArg A.E.obj.stage (total r s k l))
    (castSpace (A.stages (r+s+l+k)).1.symm w)) (o.2.2 k l t u x y)

abbrev seqIso (M : Realization B) (P Q : Base B) (r s : ℕ) :=
  Cell.freeIso (2*(r+s)) (rankSmash M P Q r s)

lemma seq_element (x : level P M.A r) (y : level Q M.A s) :
    (seqIso M P Q r s).hom.level _ (element M P Q r s x y) =
    (kanAdjunction.unit.app (pairSeq M P Q r s)).hom.level _ (seed M P Q r s x y) :=
  prolongFreeIso_gen (free (2*(r+s)) (rankSmash M P Q r s)) _

def raised (Y : Seq.{0}) (r s k l : ℕ) (t u : Times) (x : Y.obj.stage (2*(r+s))) :=
  castSpace (congrArg Y.obj.stage (total r s k l))
    (up Y (r+s+l) t (up Y (r+s) u x l) k)

lemma map_raised {X Y : Seq.{0}} (f : X ⟶ Y) (r s k l : ℕ) (t u : Times)
    (x : X.obj.stage (2*(r+s))) :
    f.hom.level _ (raised X r s k l t u x) =
      raised Y r s k l t u (f.hom.level _ x) := by
  unfold raised
  rw [map_cast f (total r s k l),map_up,map_up]

theorem lower_raw (hp : Presented P r) (hq : Presented Q s) (k l : ℕ)
    {g : pairSeq M P Q (r+k) (s+l) ⟶ pairSeq M P Q r s} (hg : Lowers M P Q r s k l g) :
    orthQ.map (descend M D hp hq k l) ≫ orthQ.map (enter M D P Q r s).inv ≫
      (rawIso M P Q r s).inv =
    (rawIso M P Q (r+k) (s+l)).inv ≫ orthQ.map (derived.map g) := by
  let _ := D.tensor
  obtain ⟨f,ef,hf⟩ := ordered_descend M D hp hq k l
  let i := enter M D P Q r s
  let a := seqIso M P Q r s
  let b := seqIso M P Q (r+k) (s+l)
  let X := pairSeq M P Q r s
  let Y := pairSeq M P Q (r+k) (s+l)
  let j := kanAdjunction.unit.app X
  have e : f ≫ i.inv ≫ a.hom = b.hom ≫ prolongFunctor.map g := by
    apply (freeEquiv (K := rankSmash M P Q (r+k) (s+l)) (a := 2*(r+k+(s+l)))
      (X := prolongFunctor.obj X)).injective
    apply BasedMap.ext
    rintro ⟨x,y⟩
    obtain ⟨t,x,rfl⟩ := raiseOnto (M.obj P) hp k x
    obtain ⟨u,y,rfl⟩ := raiseOnto (M.obj Q) hq l y
    let v := element M P Q r s x y
    let w := seed M P Q (r+k) (s+l) (raiseBy (M.obj P) r t x k) (raiseBy (M.obj Q) s u y l)
    let z := element M P Q (r+k) (s+l) (raiseBy (M.obj P) r t x k) (raiseBy (M.obj Q) s u y l)
    let h := i.inv ≫ a.hom
    change (restriction.map h).hom.level _ (f.level _ z) =
      (prolongFunctor.map g).level _ (b.hom.level _ z)
    have l₁ : (restriction.map h).hom.level _ (i.hom.level _ v) = j.hom.level _ (seed M P Q r s x y) :=
      (congrArg (fun m : sourceFree M P Q r s ⟶ prolongFunctor.obj X => m.level _ v)
        (i.hom_inv_id_assoc a.hom)).trans (seq_element x y)
    unfold z
    rw [hf]
    refine (map_raised (restriction.map h) r s k l t u (i.hom.level _ v)).trans ?_
    rw [l₁]
    refine (map_raised j r s k l t u (seed M P Q r s x y)).symm.trans ?_
    refine (congrArg (j.hom.level _) (hg t u x y).symm).trans ?_
    refine (congrArg (fun m : Y ⟶ restriction.obj (prolongFunctor.obj X) =>
      m.hom.level _ w) (kanAdjunction.unit.naturality g)).trans ?_
    exact congrArg ((prolongFunctor.map g).level _) (seq_element _ _).symm
  rw [← ef]
  apply (cancel_mono (rawIso M P Q r s).hom).mp
  apply (cancel_epi (rawIso M P Q (r+k) (s+l)).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Iso.hom_inv_id_assoc]
  change orthQ.map (Cell.left (2*(r+k+(s+l))) (rankSmash M P Q (r+k) (s+l))) ≫ orthQ.map f ≫ orthQ.map i.inv =
    orthQ.map (derived.map g) ≫ orthQ.map (Cell.left (2*(r+s)) (rankSmash M P Q r s))
  simp only [← Functor.map_comp]
  apply congrArg orthQ.map
  apply (cancel_mono a.hom).mp
  change ((reduce Y ≫ b.inv) ≫ f ≫ i.inv) ≫ a.hom =
    (derived.map g ≫ reduce X ≫ a.inv) ≫ a.hom
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,e,Iso.inv_hom_id_assoc]
  exact (reduce_natural g).symm

lemma atRank_zero (p : Placed R P Q r s z) (m : Block.Family M P Q r s z)
    (a : m 0 0 = smashPair p.compatible) :
    derived.map (atRank M P Q r s 0 0 z m) = sumLeg (M := M) p.compatible := by
  unfold atRank
  rw [a]
  rfl

def familyTransport (w : M.Invariance) (m : Block.Family M P Q r s z) (k l : ℕ)
    (d : ContinuousMap.Homotopy z (box F P Q).f) :=
  orthQ.map (derived.map (atRank M P Q r s k l z m)) ≫
    (resolved M D (target P Q z)).iso.hom ≫ D.e.functor.map (sumIso M w d).hom

theorem computes_iff_family (x : Ranks M P Q) (k l : ℕ) {z' : C(P.X × Q.X,B.Space)}
    (p : Placed R P Q x.r x.s z) (d : ContinuousMap.Homotopy z (box F P Q).f)
    (q : Placed R P Q (x.r+k) (x.s+l) z') (e : ContinuousMap.Homotopy z' (box F P Q).f)
    (known : DayUnit.Computes M D F w ext q e) (hz : Presented (target P Q z) (x.r+x.s))
    (m : Block.Family M P Q x.r x.s z) (o : Ordered M R P Q x.r x.s z m)
    (a : m 0 0 = smashPair p.compatible) :
    DayUnit.Computes M D F w ext p d ↔
      familyTransport D w m k l d =
        orthQ.map (sumLeg (M := M) q.compatible) ≫ (resolved M D (target P Q z')).iso.hom ≫
          D.e.functor.map (sumIso M w e).hom := by
  obtain ⟨g,hg,eg⟩ := factor_family hz m o k l
  rw [computes_iff_raw D x k l p d q e known]
  unfold rawTransport rawProduct familyTransport
  simp only [Category.assoc]
  erw [← Category.assoc _ (rawIso M P Q x.r x.s).inv,← Category.assoc,
    lower_raw D x.left x.right k l hg, Category.assoc, ← atRank_zero p m a,
    ← Category.assoc (orthQ.map (derived.map g)),← Functor.map_comp,← Functor.map_comp,eg,
    cancel_epi]

end Interchange.Mixed

namespace MixedMotion
open OrderedSmash.Transition OrderedSmash.Transition.AmbientAction
open OrderedSmash.Transition.Coordinates JointTopology.Bundles JointTopology.Bundles.Frames
open JointTopology.Bundles.Grass JointTopology.Bundles.Grass.Models OrderedSmash
variable {B : BU} {P Q : Base B} {r s : ℕ}
variable {N W L J D k l : ℕ}

def prefixSlots (k : ℕ) {X : Type} (i : X ↪ Fin L) : (Fin k ⊕ X) ↪ Fin (k+L) :=
  (Function.Embedding.sumMap (Function.Embedding.refl _) i).trans finSumFinEquiv.toEmbedding

lemma prefix_values {X : Type} (i : X ↪ Fin L) (a : Std ℂ k) (b : X → ℂ) :
    Fin.append a (Function.extend i b 0) =
      Function.extend (prefixSlots k i) (Sum.elim a b) 0 := by
  apply extZero
  · rintro (j|j)
    · exact Fin.append_left _ _ j
    · exact (Fin.append_right _ _ (i j)).trans (i.injective.extend_apply b 0 j)
  · intro j
    refine Fin.addCases (fun n _ => ⟨.inl n,rfl⟩) (fun n => ?_) j
    rw [Fin.append_right]
    by_cases hn : ∃ x, i x = n
    · obtain ⟨x,rfl⟩ := hn
      exact fun _ => ⟨.inr x,rfl⟩
    rw [Function.extend_apply' _ _ _ hn]
    exact fun h => (h rfl).elim

abbrev Indices (k l N W : ℕ) := Fin k ⊕ Fin l ⊕ Fin (N+W)

def splitSlots (k l N W : ℕ) : Indices k l N W ≃ Fin (k+N+(l+W)) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)).trans
    ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumSumSumComm _ _ _ _).trans
      ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)))

lemma split_values (a : Std ℂ k) (b : Std ℂ l) (c : Std ℂ N) (d : Std ℂ W) :
    Fin.append (Fin.append a c) (Fin.append b d) =
      Function.extend (splitSlots k l N W).toEmbedding (Sum.elim a (Sum.elim b (Fin.append c d))) 0 := by
  apply extZero
  · rintro (x|x|x)
    · exact (Fin.append_left _ _ (Fin.castAdd N x)).trans (Fin.append_left _ _ x)
    · exact (Fin.append_right _ _ (Fin.castAdd W x)).trans (Fin.append_left _ _ x)
    · obtain ⟨y,rfl⟩ := (finSumFinEquiv (m := N) (n := W)).surjective x
      unfold splitSlots
      simp only [Equiv.toEmbedding_apply, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.symm_apply_apply]
      cases y with
      | inl j => exact ((Fin.append_left _ _ (Fin.natAdd k j)).trans
          (Fin.append_right _ _ j)).trans (Fin.append_left c d j).symm
      | inr j => exact ((Fin.append_right _ _ (Fin.natAdd l j)).trans
          (Fin.append_right _ _ j)).trans (Fin.append_right c d j).symm
  exact fun j _ => (splitSlots k l N W).surjective j

def Alignment (p : C(I,Frame ℂ D D)) (i : Fin (N+W) ↪ Fin L)
    (j : Fin (k+N+(l+W)) ↪ Fin J) (h : J ≤ D) (g : k+(l+L) ≤ D) :=
  ∀ (a : Std ℂ k) (b : Std ℂ l) (c : Std ℂ N) (d : Std ℂ W) (n : Fin D),
    (p 1).eval (Function.extend (pad h) (AmbientAction.join j (Fin.append a c) (Fin.append b d)) 0)
      n.val = Function.extend (pad g) (Fin.append a (Fin.append b (AmbientAction.join i c d))) 0 n

lemma align (i : Fin (N+W) ↪ Fin L) (j : Fin (k+N+(l+W)) ↪ Fin J)
    (h : J ≤ D) (g : k+(l+L) ≤ D) :
    ∃ p : C(I,Frame ℂ D D), (∀ v (a : Fin D), (p 0).eval v a.val = v a) ∧ Alignment p i j h g := by
  let f := (splitSlots k l N W).toEmbedding.trans j
  let e := prefixSlots k (prefixSlots l i)
  obtain ⟨perm,hperm⟩ := Equiv.Perm.exists_extending_pair _ _
    (f.trans (pad h)).injective (e.trans (pad g)).injective
  letI := squareConnected D
  obtain ⟨p⟩ := PathConnectedSpace.joined
    (coordinateFrame (K := ℂ) (Function.Embedding.refl (Fin D))) (coordinateFrame perm.toEmbedding)
  refine ⟨p.toContinuousMap,?_,?_⟩
  · intro v a
    change (p 0).eval v a.val = _
    rw [p.source]
    exact (zeroPad_fin _ _).trans ((Function.Embedding.refl (Fin D)).injective.extend_apply v 0 a)
  · intro a b c d n
    let v := Sum.elim a (Sum.elim b (Fin.append c d))
    have compose {X : Type} {m n : ℕ} (u : X ↪ Fin m) (w : Fin m ↪ Fin n) (v : X → ℂ) :
        Function.extend w (Function.extend u v 0) 0 = Function.extend (u.trans w) v 0 :=
      u.injective.extend_comp w.injective v (0 : Std ℂ n) |>.symm
    unfold AmbientAction.join
    rw [split_values,prefix_values,prefix_values,compose,compose,compose]
    change (p 1).eval (Function.extend (f.trans (pad h)) v 0) n.val = _
    rw [p.target]
    change zeroPad (ThomLevels.place perm.toEmbedding (Function.extend (f.trans (pad h)) v 0)) n.val = _
    rw [zeroPad_fin,Coordinates.transport _ (e.trans (pad g)) perm hperm]


variable (T : Realization B) {R' : ThomRingSpec.Ring T.A}
  {p : C(I,Frame ℂ D D)} {i : Fin (N+W) ↪ Fin L}
  {j : Fin (k+N+(l+W)) ↪ Fin J} {h : J ≤ D} {g : k+(l+L) ≤ D}

theorem compareVectors (H : Action T.A (r+k+(s+l)) p)
    (hi : ProdRule R' r s i) (hj : ProdRule R' (r+k) (s+l) j)
    (hp : Alignment p i j h g) (a b : Times)
    {q : P.X} {q' : Q.X} {m : Frame ℂ r N} {n : Frame ℂ s W}
    (hm : At P q m) (hn : At Q q' n)
    {x : T.A.level r} {y : T.A.level s}
    (hx : Supports P T.A r q x) (hy : Supports Q T.A s q' y) :
    H.map (1,R'.mul (r+k) (s+l) (addLines T r a x k) (addLines T s b y l)) =
      castSpace (congrArg T.A.level (show r+s+l+k = r+k+(s+l) by omega))
        (addLines T (r+s+l) a (addLines T (r+s) b (R'.mul r s x y) l) k) := by
  by_cases ex : x = T.A.pt r
  · rw [ex,add_pt,R'.left,H.fixed,R'.left,add_pt,add_pt,cast_pt]; omega
  by_cases ey : y = T.A.pt s
  · rw [ey,add_pt,R'.right,H.fixed,R'.right,add_pt,add_pt,cast_pt]; omega
  by_cases ha : valid a k
  swap
  · rw [add_invalid T a _ k ha,R'.left,H.fixed,add_invalid T a _ k ha,cast_pt]; omega
  by_cases hb : valid b l
  swap
  · rw [add_invalid T b _ l hb,R'.right,H.fixed,add_invalid T b _ l hb,add_pt,cast_pt]; omega
  obtain ⟨v,rfl⟩ := coords hm hx ex
  obtain ⟨w,rfl⟩ := coords hn hy ey
  have X := basic T.A m v
  have Y := basic T.A n w
  have high := (add_valid T _ X k ha).prod (add_valid T _ Y l hb) hj
  have low := add_valid T _ (add_valid T _ (X.prod Y hi) l hb) k ha
  have e : r+s+l+k = r+k+(s+l) := by omega
  refine Rep.congr ((high.padded h).rotate H 1) ((low.changeRank e).padded g)
    (fun z => (z.1.1,z.2.1,z.1.2,z.2.2)) ?_ rfl ?_
  · rintro ⟨t,u,c,d⟩
    exact ⟨((t,c),(u,d)),rfl⟩
  · rintro ⟨⟨t,c⟩,u,d⟩ z
    exact congrFun (congrArg Models.zeroPad (funext (hp t u
      (fun a => m.eval c a.val) (fun a => n.eval d a.val)))) z

lemma rankOrder (a b c d : ℕ) : a+b+d+c = a+c+(b+d) := by omega

variable {z z' : C(P.X × Q.X,B.Space)}

structure Motion (T : Realization B) (R : ThomRingSpec.Ring T.A)
    (r s k l : ℕ) (z z' : C(P.X × Q.X,B.Space)) where
  path : ContinuousMap.Homotopy z' z
  act : C(I × T.A.level (r+k+(s+l)),T.A.level (r+k+(s+l)))
  fixed : ∀ t, act (t,T.A.pt _) = T.A.pt _
  start : ∀ x, act (0,x) = x
  support : ∀ t x v, Supports (target P Q z') T.A (r+k+(s+l)) x v →
    Supports (target P Q (path.toContinuousMap.comp (sliceAt _ t))) T.A (r+k+(s+l)) x (act (t,v))
  finish : ∀ a b q q' x y, Supports P T.A r q x → Supports Q T.A s q' y →
    act (1,R.mul (r+k) (s+l) (addLines T r a x k) (addLines T s b y l)) =
      castSpace (congrArg T.A.level (rankOrder r s k l))
        (addLines T (r+s+l) a (addLines T (r+s) b (R.mul r s x y) l) k)

lemma frames (hp : Presented P r) :
    ∃ N, ∀ x : P.X, ∃ m : Frame ℂ r N, At P x m := by
  obtain ⟨N,f,hf⟩ := hp
  refine ⟨N,fun x => ?_⟩
  obtain ⟨m,e⟩ := JointTopology.Bundles.Grass.Charts.span_surjective (f x)
  exact ⟨m,by unfold At; rw [e,hf]⟩

theorem makeMotion (hp : Presented P r) (hq : Presented Q s)
    (lo : Placed R' P Q r s z) (hi : Placed R' P Q (r+k) (s+l) z')
    (hz : Presented (target P Q z') (r+k+(s+l))) :
    Nonempty (Motion (P := P) (Q := Q) T R' r s k l z z') := by
  obtain ⟨N,m'⟩ := frames hp
  obtain ⟨W,n'⟩ := frames hq
  choose m hm using m'
  choose n hn using n'
  obtain ⟨L,i,u⟩ := R'.product r s N W
  obtain ⟨J,j,v⟩ := R'.product (r+k) (s+l) (k+N) (l+W)
  obtain ⟨p,start,finish⟩ := align i j (le_max_left J (k+(l+L))) (le_max_right _ _)
  obtain ⟨H⟩ := action T.A (r+k+(s+l)) p
  have cmp := fun a b q q' {x y} => compareVectors (x := x) (y := y) T H (R' := R') u v finish a b (hm q) (hn q')
  have last : ∀ x, orbit p hz (1,x) = z x := by
    rintro ⟨q,q'⟩
    obtain ⟨c,hc,hc'⟩ := exists_between (show (0 : I) < 1 from zero_lt_one)
    let a : Times := fun _ => (c,c)
    have va (d : ℕ) : valid a d := fun _ _ => ⟨hc.ne',hc'.ne,hc.ne',hc'.ne⟩
    have hx : Supports P T.A r q (T.A.rep (m q) 0) := .inr ⟨_,_,_,hm q,rfl⟩
    have hy : Supports Q T.A s q' (T.A.rep (n q') 0) := .inr ⟨_,_,_,hn q',rfl⟩
    have high := hi.compatible q q' _ _ (add_support T hx a k) (add_support T hy a l)
    let U := target P Q ((orbit p hz).comp (sliceAt _ 1))
    have moved := H.support hz (Q := U) 1 (y := (q,q')) rfl high
    rw [cmp a a q q' hx hy] at moved
    have e : r+s+l+k = r+k+(s+l) := by omega
    have low := cast_support (add_support T (add_support T
      (lo.compatible q q' _ _ hx hy) a l) a k) e
    have rep := (basic T.A (m q) 0).prod (basic T.A (n q') 0) (R := R') u
    exact same_base moved low ((add_valid T _ (add_valid T _ rep l (va l)) k (va k)).changeRank e).nonpoint
  refine ⟨⟨⟨orbit p hz,orbit_start hz start,last⟩,H.map,H.fixed,H.initial start,?_,?_⟩⟩
  · exact fun t x v hv => H.support hz t rfl hv
  · exact fun a b q q' _ _ hx hy => cmp a b q q' hx hy


variable {T} (H : Motion (P := P) (Q := Q) T R' r s k l z z')

def Motion.initialFace : Over (target P Q z') (pathBase H.path.toContinuousMap) :=
  ⟨sliceAt _ 0,H.path.map_zero_left⟩

def Motion.finalFace : Over (target P Q z) (pathBase H.path.toContinuousMap) :=
  ⟨sliceAt _ 1,H.path.map_one_left⟩

def orderedLevel (m : Block.Family T P Q r s z) (k l : ℕ) :=
  (castSpace (congrArg (level (target P Q z) T.A) (rankOrder r s k l))).comp (m k l)

theorem Motion.cylinder (hp : Presented P r) (hq : Presented Q s)
    (hi : Placed R' P Q (r+k) (s+l) z') (m : Block.Family T P Q r s z)
    (o : Ordered T R' P Q r s z m) :
    ((component T H.initialFace (r+k+(s+l))).comp (smashPair hi.compatible)).hom.HomotopicRel
      ((component T H.finalFace (r+k+(s+l))).comp (orderedLevel m k l)).hom
      {(Block.source P Q T.A (r+k) (s+l)).point} := by
  let X := target P Q z'
  let Y := pathBase H.path.toContinuousMap
  let n := r+k+(s+l)
  obtain ⟨f,pt,ev⟩ := liftLevel (P := X) (Q := Y) (A := T.A) (r := n) (s := n)
    (.id _) H.act H.fixed H.support
  let b := smashPair hi.compatible
  let g : C(I × Block.source P Q T.A (r+k) (s+l),level Y T.A n) :=
    ⟨fun w => f (w.1,b w.2),f.continuous.comp (continuous_fst.prodMk
      (b.hom.continuous.comp continuous_snd))⟩
  have start (x : level X T.A n) : f (0,x) = component T H.initialFace n x := by
    rcases levelCases x with rfl|⟨q,v,hv,rfl⟩
    · exact (pt 0).trans (BasedMap.point_eq _).symm
    obtain ⟨_,e⟩ := componentActs T H.initialFace n q v hv
    rw [ev,e]
    exact mk_eq rfl (H.start v)
  refine ⟨⟨⟨g,fun x => start (b x),?_⟩,?_⟩⟩
  · rintro ⟨x,y⟩
    obtain ⟨a,x,rfl⟩ := raiseOnto (T.obj P) hp k x
    obtain ⟨u,y,rfl⟩ := raiseOnto (T.obj Q) hq l y
    change f (1,b (pairClass (X := level P T.A (r+k)) (Y := level Q T.A (s+l))
        (raiseBy (T.obj P) r a x k) (raiseBy (T.obj Q) s u y l))) =
      component T H.finalFace n (castSpace (congrArg (level (target P Q z) T.A) (rankOrder r s k l))
        (m k l (pairClass (X := level P T.A (r+k)) (Y := level Q T.A (s+l))
          (raiseBy (T.obj P) r a x k) (raiseBy (T.obj Q) s u y l))))
    rw [o.2.2]
    by_cases h : x = (level P T.A r).point ∨ y = (level Q T.A s).point
    · have e : raiseBy (T.obj P) r a x k = (level P T.A (r+k)).point ∨
          raiseBy (T.obj Q) s u y l = (level Q T.A (s+l)).point := by
        rcases h with rfl|rfl
        · exact .inl (Transition.Motion.raise_point ..)
        · exact .inr (Transition.Motion.raise_point ..)
      rw [show pairClass (X := level P T.A (r+k)) (Y := level Q T.A (s+l))
          (raiseBy (T.obj P) r a x k) (raiseBy (T.obj Q) s u y l) =
          (Block.source P Q T.A (r+k) (s+l)).point from Quot.sound ⟨e,.inl rfl⟩,
        show pairClass (X := level P T.A r) (Y := level Q T.A s) x y =
          (Block.source P Q T.A r s).point from Quot.sound ⟨h,.inl rfl⟩]
      erw [BasedMap.point_eq b,pt,BasedMap.point_eq (m 0 0),Transition.Motion.raise_point,
        Transition.Motion.raise_point,BasedMap.point_eq,BasedMap.point_eq]
    obtain ⟨q,v,hv,rfl⟩ := (levelCases x).resolve_left (fun e => h (.inl e))
    obtain ⟨q',w,hw,rfl⟩ := (levelCases y).resolve_left (fun e => h (.inr e))
    obtain ⟨hv',e⟩ := raise_mk T r a q v hv k
    obtain ⟨hw',d⟩ := raise_mk T s u q' w hw l
    obtain ⟨hc,c⟩ := o.2.1 q q' v w hv hw
    obtain ⟨hd,p⟩ := raise_mk T _ u _ _ hc l
    obtain ⟨he,j⟩ := raise_mk T _ a _ _ hd k
    obtain ⟨hf,i⟩ := cast_mk (rankOrder r s k l) _ _ he
    obtain ⟨_,t⟩ := componentActs T H.finalFace n _ _ hf
    rw [e,d,c,p,j,i,t]
    exact (ev 1 (q,q') _ (hi.compatible q q' _ _ hv' hw')).trans
      (mk_eq rfl (H.finish a u q q' v w hv hw))
  · rintro t _ rfl
    change f (t,b _) = _
    rw [BasedMap.point_eq,pt]
    exact (BasedMap.point_eq _).symm


open Generator Generator.Cell LevelModel SeqPaths

theorem freeHomotopy {K : Spaces.Objects.{0}} {X : Seq.{0}} {n : ℕ}
    (a b : Generator.Cell.seq n K ⟶ X)
    (h : ((a.hom.level n).comp (unitAt n K)).hom.HomotopicRel
      ((b.hom.level n).comp (unitAt n K)).hom {K.val.point}) :
    orthQ.map (derived.map a) = orthQ.map (derived.map b) := by
  obtain ⟨p⟩ := h
  let m (t : I) : BasedMap K.val (X.obj.stage n) :=
    ⟨⟨fun x => p (t,x),p.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      (p.prop' t K.val.point rfl).trans (BasedMap.point_eq _)⟩
  let f := Generator.Cell.extend (n := n) (Y := paths X) (K := K)
    (liftBased K.property m (p.continuous.comp continuous_swap))
  have endpt (t : I) (c : Generator.Cell.seq n K ⟶ X)
      (e : ∀ x, p (t,x) = c.hom.level n (unitAt n K x)) : f ≫ atT X t = c := by
    apply (Generator.Cell.free n K X).injective
    apply BasedMap.ext
    intro x
    change (atT X t).hom.level n (f.hom.level n (unitAt n K x)) = _
    unfold f
    rw [extend_apply]
    exact e x
  let G := derived ⋙ orthQ
  have : IsIso (G.map (SeqPaths.const X)) :=
    orthWeak.Q_inverts _ (derivedWeak _ (constWeak X))
  have ev : G.map (atT X 0) = G.map (atT X 1) := by
    rw [← cancel_epi (G.map (SeqPaths.const X)),← G.map_comp,← G.map_comp,const_at,const_at]
  change G.map a = G.map b
  rw [← endpt 0 a p.map_zero_left,← endpt 1 b p.map_one_left,G.map_comp,G.map_comp,ev]


open Interchange.Mixed
open private castLevel castLevel_nat from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomDayInterchange

lemma castStage {K : BasedSpace.{0}} {U : Base B} {a b : ℕ} (e : a = b)
    (d : 2*a = 2*b) (f : BasedMap K (level U T.A a)) :
    (castSpace (congrArg (T.obj U).E.obj.stage d)).comp
      ((castSpace ((T.obj U).stages a).1.symm).comp f) =
    (castLevel ((T.obj U).stages b).1.symm).comp
      ((castSpace (congrArg (level U T.A) e)).comp f) := by
  subst b
  rfl

lemma afterFace {K : Spaces.Objects.{0}} {U V : Base B} (u : Over U V)
    (f : BasedMap K.val (level U T.A r)) :
    HEq (((Generator.Cell.extend (Y := (T.obj U).E) (n := 2*r) (K := K)
      ((castLevel ((T.obj U).stages r).1.symm).comp f) ≫ T.map u).hom.level (2*r)).comp
        (unitAt (2*r) K)) ((component T u r).comp f) := by
  have eq : ((Generator.Cell.extend (Y := (T.obj U).E) (n := 2*r) (K := K)
      ((castLevel ((T.obj U).stages r).1.symm).comp f) ≫ T.map u).hom.level (2*r)).comp
        (unitAt (2*r) K) = (castLevel ((T.obj V).stages r).1.symm).comp
          ((component T u r).comp f) := by
    apply BasedMap.ext
    intro x
    change (T.map u).hom.level _ ((Generator.Cell.extend (Y := (T.obj U).E)
      (n := 2*r) (K := K) ((castLevel ((T.obj U).stages r).1.symm).comp f)).hom.level _
        (unitAt (2*r) K x)) = _
    rw [extend_apply]
    exact castLevel_nat _ _ _ (component T u r) (T.formula u r).choose_spec.1 (f x)
  rw [eq]
  have he {X Y : BasedSpace.{0}} (e : X = Y) (g : BasedMap K.val X) :
      HEq ((castLevel e).comp g) g := by subst Y; rfl
  exact he _ _

theorem Motion.legs (hp : Presented P r) (hq : Presented Q s)
    (hi : Placed R' P Q (r+k) (s+l) z') (m : Block.Family T P Q r s z)
    (o : Ordered T R' P Q r s z m) :
    orthQ.map (sumLeg (M := T) hi.compatible) ≫ orthQ.map (derived.map (T.map H.initialFace)) =
      orthQ.map (derived.map (atRank T P Q r s k l z m)) ≫
        orthQ.map (derived.map (T.map H.finalFace)) := by
  unfold sumLeg attach Cell.right Interchange.Mixed.atRank
  dsimp only
  rw [castStage (T := T) (rankOrder r s k l) (Interchange.Mixed.total r s k l),← Functor.map_comp,← Functor.map_comp,
    ← Functor.map_comp,← Functor.map_comp]
  apply freeHomotopy
  exact homCongr rfl ((T.obj (pathBase H.path.toContinuousMap)).stages (r+k+(s+l))).1
    (afterFace (T := T) (K := rankSmash T P Q (r+k) (s+l)) H.initialFace (smashPair hi.compatible))
    (afterFace (T := T) (K := rankSmash T P Q (r+k) (s+l)) H.finalFace (orderedLevel m k l))
    (H.cylinder hp hq hi m o)


open TriplePath BottAssociativity
variable {F : BottSystem B} (D : DayModel) (w : T.Invariance)

theorem Motion.transport (hp : Presented P r) (hq : Presented Q s)
    (hi : Placed R' P Q (r+k) (s+l) z') (m : Block.Family T P Q r s z)
    (o : Ordered T R' P Q r s z m) (e : ContinuousMap.Homotopy z' (box F P Q).f) :
    familyTransport D w m k l (H.path.symm.trans e) =
      orthQ.map (sumLeg (M := T) hi.compatible) ≫ (resolved T D (target P Q z')).iso.hom ≫
        D.e.functor.map (sumIso T w e).hom := by
  let d := H.path.symm.trans e
  let j : Over (pathBase H.path.toContinuousMap) (pathBase d.toContinuousMap) :=
    ⟨⟨fun x => (avg (unitInterval.symm x.1) 0,x.2),by unfold avg; fun_prop⟩,fun x => by
      change d (avg (unitInterval.symm x.1) 0,x.2) = H.path (x.1,x.2)
      unfold d; rw [first_part]
      change H.path (unitInterval.symm (unitInterval.symm x.1),x.2) = _
      simp⟩
  let i : Over (pathBase e.toContinuousMap) (pathBase d.toContinuousMap) :=
    ⟨⟨fun x => (avg 1 x.1,x.2),by unfold avg; fun_prop⟩,fun x => last_part H.path.symm e x.1 x.2⟩
  have last : lastFace (P := P) (Q := Q) (F := F) d = (lastFace e).thenMap i :=
    overExt (fun _ => Prod.ext avg1.symm rfl)
  have first : firstFace (P := P) (Q := Q) (F := F) d = H.finalFace.thenMap j := by
    apply overExt
    intro x
    exact Prod.ext (by change 0 = avg (unitInterval.symm 1) 0; simp [avg0]) rfl
  have mid := arrowSquare T (firstFace e) i H.initialFace j
    (fun x => Prod.ext (by change avg 1 0 = avg (unitInterval.symm 0) 0; simp) rfl)
  have eq := congrArg (fun f => f ≫ (resolved T D (pathBase H.path.toContinuousMap)).iso.hom)
    (H.legs hp hq hi m o)
  rw [Category.assoc,Category.assoc,resolvedNatural,resolvedNatural] at eq
  haveI : IsIso (T.arrow (lastFace (P := P) (Q := Q) (F := F) d)) :=
    w _ (sectionWeak _ 1)
  apply (cancel_mono (D.e.functor.map (T.arrow (lastFace (P := P) (Q := Q) (F := F) d)))).mp
  unfold familyTransport
  simp only [Category.assoc]
  rw [← D.e.functor.map_comp,sumIso_face,first,arrowThen,last,arrowThen,
    ← D.e.functor.map_comp,← Category.assoc (sumIso T w e).hom,sumIso_face,mid,
    D.e.functor.map_comp,D.e.functor.map_comp]
  simpa only [Category.assoc] using congrArg (fun f => f ≫ D.e.functor.map (T.arrow j)) eq.symm


def Motion.pull {S V : Base B} (u : Over S P) (v : Over V Q) :
    Motion (P := S) (Q := V) T R' r s k l (z.comp (onPair u v)) (z'.comp (onPair u v)) where
  path := ⟨⟨fun x => H.path (x.1,onPair u v x.2),
    H.path.continuous.comp (continuous_fst.prodMk ((onPair u v).continuous.comp continuous_snd))⟩,
    fun x => H.path.apply_zero _,fun x => H.path.apply_one _⟩
  act := H.act
  fixed := H.fixed
  start := H.start
  support t x a ha := H.support t (onPair u v x) a ha
  finish a b x y c d hc hd := H.finish a b (u.g x) (v.g y) c d
    (by unfold Supports at *; rw [u.over]; exact hc)
    (by unfold Supports at *; rw [v.over]; exact hd)

theorem Motion.lower (hp : Presented P r) (hq : Presented Q s)
    (lo : Placed R' P Q r s z) (hz : Presented (target P Q z) (r+s))
    (hi : Placed R' P Q (r+k) (s+l) z')
    (e : ContinuousMap.Homotopy z' (box F P Q).f) {ext : ExtType F T D}
    (known : DayUnit.Computes T D F w ext hi e) :
    DayUnit.Computes T D F w ext lo (H.path.symm.trans e) := by
  let x : Ranks T P Q := ⟨r,s,hp,hq,Augmentation.stableInputs T w P,Augmentation.stableInputs T w Q⟩
  obtain ⟨m,o,a⟩ := familyOfPlacement T hp hq hz lo
  exact (computes_iff_family D x k l lo _ hi e known hz m o a).mpr (H.transport D w hp hq hi m o e)

end MixedMotion

namespace Construction
open Filtration Filtration.Reedy MixedMotion
open JointTopology.Bundles.Grass
variable {B : BU} {P Q : Base B} {F : BottSystem B} {M : Realization B}
    (C : Construction F M) (w : M.Invariance) {r s k l : ℕ}

theorem computes_via (i : Filtration.Index) (u : Over P (compactBase C.exhaustion i))
    (v : Over Q (compactBase C.exhaustion i)) :
    DayUnit.Computes M C.day F w (C.toBinaryModel w).ext
      (Placed.pull u v (C.charts.placed i)) (restrictSum (C.charts.path i) u v) := by
  have lift {S : Base B} (a : Over S (compactBase C.exhaustion i)) :
      ∃ h : Covered C.exhaustion S i, a = (sectionAtStage C.exhaustion h).thenMap
        (classify C.exhaustion S i) := by
    have h : Covered C.exhaustion S i := fun x => by
      rw [← a.over x]
      exact (a.g x).property
    exact ⟨h,overExt (fun x => Subtype.ext (a.over x))⟩
  obtain ⟨a,rfl⟩ := lift u
  obtain ⟨b,rfl⟩ := lift v
  exact C.computes_at w i a b

def ComputesOn {z : C(P.X × Q.X,B.Space)} (p : Placed C.ring P Q r s z)
    (d : ContinuousMap.Homotopy z (box F P Q).f) : Prop :=
  ∀ {S V : Base B} (u : Over S P) (v : Over V Q),
    DayUnit.Computes M C.day F w (C.toBinaryModel w).ext
      (Placed.pull u v p) (restrictSum d u v)

theorem lowerOn {z z' : C(P.X × Q.X,B.Space)}
    (hp : Presented P r) (hq : Presented Q s) (lo : Placed C.ring P Q r s z)
    (hz : Presented (target P Q z) (r+s))
    (hi : Placed C.ring P Q (r+k) (s+l) z')
    (hz' : Presented (target P Q z') (r+k+(s+l)))
    (e : ContinuousMap.Homotopy z' (box F P Q).f) (known : C.ComputesOn w hi e) :
    ∃ d, C.ComputesOn w lo d := by
  obtain ⟨H⟩ := makeMotion M hp hq lo hi hz'
  refine ⟨H.path.symm.trans e,?_⟩
  intro S V u v
  have eq : restrictSum (H.path.symm.trans e) u v =
      (H.pull u v).path.symm.trans (restrictSum e u v) := by
    ext x
    rw [ContinuousMap.Homotopy.trans_apply]
    change (H.path.symm.trans e) (x.1,onPair u v x.2) = _
    rw [ContinuousMap.Homotopy.trans_apply]
    split <;> rfl
  rw [eq]
  exact (H.pull u v).lower C.day w (hp.pull u) (hq.pull v) (Placed.pull u v lo)
    (hz.pull (mapTarget u v z)) (Placed.pull u v hi) _ (known u v)

theorem computesOn (hp : Presented P r) (hq : Presented Q s) {z : C(P.X × Q.X,B.Space)}
    (lo : Placed C.ring P Q r s z) (hz : Presented (target P Q z) (r+s)) :
    ∃ d, C.ComputesOn w lo d := by
  obtain ⟨i,a⟩ := eventuallyCovered C.exhaustion P (.inr ⟨r,hp⟩)
  obtain ⟨j,b⟩ := eventuallyCovered C.exhaustion Q (.inr ⟨s,hq⟩)
  let n : Filtration.Index := max (max i j) ⟨max r s⟩
  let u := (sectionAtStage C.exhaustion (a n (le_trans (le_max_left _ _) (le_max_left _ _)))).thenMap
    (classify C.exhaustion P n)
  let v := (sectionAtStage C.exhaustion (b n (le_trans (le_max_right _ _) (le_max_left _ _)))).thenMap
    (classify C.exhaustion Q n)
  have hn : StrictMono (fun m : ℕ => C.charts.rank ⟨m⟩) := fun _ _ h => C.charts.increasing h
  have le : max r s ≤ C.charts.rank n :=
    le_trans (hn.id_le _) (C.charts.increasing.monotone (le_max_right _ _))
  have aux (a b : ℕ) (ha : r ≤ a) (hb : s ≤ b) {z' : C(P.X × Q.X,B.Space)}
      (hi : Placed C.ring P Q a b z') (hz' : Presented (target P Q z') (a+b))
      (e : ContinuousMap.Homotopy z' (box F P Q).f) (known : C.ComputesOn w hi e) :
      ∃ d, C.ComputesOn w lo d := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hb
    exact C.lowerOn w hp hq lo hz hi hz' e known
  refine aux _ _ (le_trans (le_max_left _ _) le) (le_trans (le_max_right _ _) le)
    (Placed.pull u v (C.charts.placed n)) ((C.charts.sum n).pull (mapTarget u v _))
    (restrictSum (C.charts.path n) u v) ?_
  exact fun x y => C.computes_via w n (x.thenMap u) (y.thenMap v)

end Construction

namespace Construction
open SquareFilling JointTopology.Bundles.Grass
variable {B : BU} {P Q U : Base B} {F : BottSystem B} {M : Realization B}
    (C : Construction F M) (w : M.Invariance) {r s t : ℕ}

theorem chartFor (hp : Presented P r) :
    ∃ G : FiniteChartBase B, Presented G.base r ∧ Nonempty (Over P G.base) := by
  obtain ⟨N,f,hf⟩ := hp
  exact ⟨⟨r,N,planeHaus r N,⟨fun x => B.tower.inc r (extendPlane le_top x),
    (B.tower.emb r).continuous.comp (StableGrass.extendCont r N)⟩,fun _ => rfl⟩,
    ⟨N,.id _,fun _ => rfl⟩,⟨⟨f,fun x => (hf x).symm⟩⟩⟩

theorem presentedTarget (hp : Presented P r) (hq : Presented Q s)
    {z : C(P.X × Q.X,B.Space)} (p : Placed C.ring P Q r s z) :
    Presented (target P Q z) (r+s) := by
  obtain ⟨N,f,hf⟩ := hp
  obtain ⟨W,g,hg⟩ := hq
  obtain ⟨L,i,hi⟩ := C.ring.product r s N W
  obtain ⟨a,ha⟩ := blockOnPlanes r s N W L i
  refine ⟨L,a.comp ⟨fun x => (f x.1,g x.2),
    (f.continuous.comp continuous_fst).prodMk (g.continuous.comp continuous_snd)⟩,?_⟩
  rintro ⟨x,y⟩
  obtain ⟨b,hb⟩ := JointTopology.Bundles.Grass.Charts.span_surjective (f x)
  obtain ⟨c,hc⟩ := JointTopology.Bundles.Grass.Charts.span_surjective (g y)
  obtain ⟨d,hd,eq⟩ := hi b c
  have l : At P x b := by unfold At; rw [hb,hf]
  have j : At Q y c := by unfold At; rw [hc,hg]
  have h := p.compatible x y _ _ (.inr ⟨_,b,0,l,rfl⟩) (.inr ⟨_,c,0,j,rfl⟩)
  rw [eq] at h
  change z (x,y) = B.tower.inc _ (extendPlane le_top (a (f x,g y)))
  rw [← hb,← hc,ha,← joined_eq hd]
  let S : Base B := ⟨Unit,.const _ (B.tower.inc _ (extendPlane le_top (spanMap d)))⟩
  exact OrderedSmash.Transition.AmbientAction.same_base h
    (Q := S) (u := ()) (.inr ⟨_,d,_,rfl,rfl⟩) (ThomRing.rep_ne M.A _ _)

theorem chartProduct (hp : Presented P r) (hq : Presented Q s) :
    ∃ (z : C(P.X × Q.X,B.Space)) (p : Placed C.ring P Q r s z)
      (d : ContinuousMap.Homotopy z (box F P Q).f),
      Presented (target P Q z) (r+s) ∧ C.ComputesOn w p d := by
  obtain ⟨N,f,hf⟩ := hp
  obtain ⟨W,g,hg⟩ := hq
  obtain ⟨z,p⟩ := placement (P := P) (Q := Q) C.ring f g hf hg
  have hp : Presented P r := ⟨_,f,hf⟩
  have hq : Presented Q s := ⟨_,g,hg⟩
  have hz := C.presentedTarget hp hq p
  obtain ⟨d,e⟩ := C.computesOn w hp hq p hz
  exact ⟨z,p,d,hz,e⟩

theorem ComputesOn.changePath [CompactSpace P.X] [CompactSpace Q.X]
    {z : C(P.X × Q.X,B.Space)} {p : Placed C.ring P Q r s z}
    {d : ContinuousMap.Homotopy z (box F P Q).f}
    (known : C.ComputesOn w p d) (e : ContinuousMap.Homotopy z (box F P Q).f)
    (h : Fills C(P.X × Q.X,B.Space)) : C.ComputesOn w p e := by
  obtain ⟨H,a,b⟩ := paths_square h d e
  intro S V u v
  have eq : sumIso M w (restrictSum d u v) = sumIso M w (restrictSum e u v) := by
    refine sumIso_square F M w _ _ ⟨⟨fun x => H (x.1,x.2.1,onPair u v x.2.2),
      by fun_prop⟩,fun x => H.apply_zero _,fun x => H.apply_one _⟩
      (fun t x => a t _) (fun t x => (b t _).trans ((boxMap F u v).over x))
  have c := known u v
  unfold DayUnit.Computes Generator.transportedProduct at c ⊢
  rwa [← eq]

end Construction

namespace Construction
open SquareFilling JointTopology.Bundles.Grass
variable {B : BU} {P Q U : Base B} {F : BottSystem B} {M : Realization B}
    (C : Construction F M) (w : M.Invariance) {r s t : ℕ}

theorem pointPresentation (B : BU) : Presented (point B) 0 :=
  ⟨0,.const _ (spanMap (ThomRing.first ℂ 0)),fun _ => frameZero B⟩

theorem presentedLeft (hp : Presented P r) :
    letI := C.day.derivedTensor
    (C.toBinaryModel w).ext (point B) P =
      leftExterior M F C.day.e w (C.toBinaryModel w).u P := by
  obtain ⟨G,hG,⟨u⟩⟩ := chartFor hp
  let : CompactSpace G.base.X := Schubert.compact_planes ℂ G.m G.N
  obtain ⟨z,p,d,_,c⟩ := C.chartProduct w (pointPresentation B) hG
  have h : Fills C(Unit × G.base.X,B.Space) :=
    fillsHomeo ((Homeomorph.uniqueProd Unit G.base.X).arrowCongr (Homeomorph.refl _))
      (grass B.pt (oddExtension B F) G.m G.N)
  have a := ComputesOn.changePath C w (p := p) c (leftBlockTrace F p) h (.id (point B)) u
  let q := Placed.pull (.id (point B)) u p
  have trace : restrictSum (leftBlockTrace F p) (.id (point B)) u = leftBlockTrace F q := by
    ext x
    exact congrArg (fun z => F.left (unitInterval.symm x.1,z)) (u.over x.2.2)
  rw [trace] at a
  exact DayUnit.left_of_computes M C.day F w (C.toBinaryModel w).ext q
    (leftBlockTrace F q) (leftBlockTrace_cancel M w F q) hp a

theorem presentedRight (hp : Presented P r) :
    letI := C.day.derivedTensor
    (C.toBinaryModel w).ext P (point B) =
      rightExterior M F C.day.e w (C.toBinaryModel w).u P := by
  obtain ⟨G,hG,⟨u⟩⟩ := chartFor hp
  let : CompactSpace G.base.X := Schubert.compact_planes ℂ G.m G.N
  obtain ⟨z,p,d,_,c⟩ := C.chartProduct w hG (pointPresentation B)
  have h : Fills C(G.base.X × Unit,B.Space) :=
    fillsHomeo ((Homeomorph.prodUnique G.base.X Unit).arrowCongr (Homeomorph.refl _))
      (grass B.pt (oddExtension B F) G.m G.N)
  have a := ComputesOn.changePath C w (p := p) c (rightBlockTrace F p) h u (.id (point B))
  let q := Placed.pull u (.id (point B)) p
  have trace : restrictSum (rightBlockTrace F p) u (.id (point B)) = rightBlockTrace F q := by
    ext x
    exact congrArg (fun z => F.right (unitInterval.symm x.1,z)) (u.over x.2.1)
  rw [trace] at a
  exact DayUnit.right_of_computes M C.day F w (C.toBinaryModel w).ext q
    (rightBlockTrace F q) (rightBlockTrace_cancel M w F q) hp a

open TriplePath

theorem presentedAssoc (hp : Presented P r) (hq : Presented Q s) (hu : Presented U t) :
    let A := C.toBinaryModel w
    letI := A.day.derivedTensor
    ((A.ext P Q).hom ▷ Tobj M A.day U) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocLeft F P Q U)) =
      (α_ _ _ _).hom ≫ (Tobj M A.day P ◁ (A.ext Q U).hom) ≫ (A.ext _ _).hom ≫
        A.day.e.functor.map (M.arrow (assocRight F P Q U)) := by
  obtain ⟨G,hG,⟨u⟩⟩ := chartFor hp
  obtain ⟨J,hJ,⟨v⟩⟩ := chartFor hq
  obtain ⟨K,hK,⟨b⟩⟩ := chartFor hu
  let : CompactSpace G.base.X := Schubert.compact_planes ℂ G.m G.N
  let : CompactSpace J.base.X := Schubert.compact_planes ℂ J.m J.N
  let : CompactSpace K.base.X := Schubert.compact_planes ℂ K.m K.N
  obtain ⟨z,p,d,hz,cp⟩ := C.chartProduct w hG hJ
  obtain ⟨y,q,e,hy,cq⟩ := C.chartProduct w hJ hK
  obtain ⟨l,i,a,_,ci⟩ := C.chartProduct w hz hK
  obtain ⟨m,j,f,_,cj⟩ := C.chartProduct w hG hy
  let x := mapTarget u v z
  let o := mapTarget v b y
  have h : Fills C(G.base.X × J.base.X × K.base.X,B.Space) :=
    fillsTriple F G.m J.m K.m G.N J.N K.N
  refine assoc_of_computes M C.day w (C.toBinaryModel w).ext (C.toBinaryModel w).natural
    (Placed.pull u v p) (Placed.pull v b q) (Placed.pull x b i) (Placed.pull u o j)
    (restrictSum d u v) (restrictSum e v b) (restrictSum a x b) (restrictSum f u o)
    hp hq hu (cp u v) (cq v b) (ci x b) (cj u o) ?_
  refine assocTransportPull F M w _ _ _ _ h (OrderedBlocks.triple p q i j)
    (a.trans (outerL K.base d)) (f.trans (outerR G.base e)) u v b _ _ ?_ ?_
  · intro t c g k
    rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
    split
    · rfl
    · exact congrArg (fun z => F.sum (_,z)) (b.over k).symm
  · intro t c g k
    rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
    split
    · rfl
    · exact congrArg (fun z => F.sum (z,_)) (u.over c).symm

end Construction

variable {B : BU} (F : BottSystem B) (M : Realization B) (w : M.Invariance)

theorem presentedCoherence :
    let A := (construction F M w).toBinaryModel w
    letI := A.day.derivedTensor
    (∀ P, (∃ r, Presented P r) → A.ext (point B) P = leftExterior M F A.day.e w A.u P) ∧
    (∀ P, (∃ r, Presented P r) → A.ext P (point B) = rightExterior M F A.day.e w A.u P) ∧
    ∀ P Q U, (∃ r, Presented P r) → (∃ s, Presented Q s) → (∃ t, Presented U t) →
      ((A.ext P Q).hom ▷ Tobj M A.day U) ≫ (A.ext _ _).hom ≫
          A.day.e.functor.map (M.arrow (assocLeft F P Q U)) =
        (α_ _ _ _).hom ≫ (Tobj M A.day P ◁ (A.ext Q U).hom) ≫ (A.ext _ _).hom ≫
          A.day.e.functor.map (M.arrow (assocRight F P Q U)) := by
  let C := construction F M w
  refine ⟨?_,?_,?_⟩
  · rintro P ⟨r,hp⟩
    exact C.presentedLeft w hp
  · rintro P ⟨r,hp⟩
    exact C.presentedRight w hp
  · rintro P Q U ⟨r,hp⟩ ⟨s,hq⟩ ⟨t,hu⟩
    exact C.presentedAssoc w hp hq hu

include w in
theorem presentedModel : ∃ A : BinaryModel F M, PresentedFaces F M A := by
  let A := (construction F M w).toBinaryModel w
  letI := A.day.derivedTensor
  obtain ⟨l,r,a⟩ := presentedCoherence F M w
  refine ⟨A,?_,?_,a⟩
  · intro P hp b hb
    rw [l P hp]
    exact leftExterior_unit M F A.day.e A.u w P b hb
  · intro P hp b hb
    rw [r P hp]
    exact rightExterior_unit M F A.day.e A.u w P b hb

end IndexGeometry.TOP05.ThomFunctor.Exterior
