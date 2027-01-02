import Mathlib.Topology.Algebra.Module.Equiv.Pi
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BottSpace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomRealization
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointTopology.Bundles.Grass
open Topology TopologicalSpace
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomFunctor
open BottSpaceSpec ThomLevels ThomFunctorSpec
open private collapse_isCGWH compactlyGenerated_kification continuous_from_kification_id
  continuous_to_kification compactlyGenerated_prod_compact from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def KSpace (X : Type) [TopologicalSpace X] := X
instance : TopologicalSpace (KSpace X) := compactlyGenerated.{0} X
instance : UCompactlyGeneratedSpace.{0} (KSpace X) := @compactlyGenerated_kification X _
def outK : KSpace X → X := id
def inK : X → KSpace X := id
theorem forget : Continuous (outK (X := X)) := @continuous_from_kification_id X _
theorem intoK [UCompactlyGeneratedSpace.{0} X] {f : X → Y} (h : Continuous f) :
    Continuous (inK ∘ f) :=
  continuous_from_uCompactlyGeneratedSpace _ fun S g =>
    continuous_to_kification (K := S) ⟨_,h.comp g.continuous⟩

variable {B : BU} {P Q R : Base B} {A : Utower} {r : ℕ}

def q (P : Base B) (A : Utower) (r : ℕ) : KSpace (Raw P A r) → level P A r :=
  Quot.mk _

theorem levelCG (P : Base B) (A : Utower) (r : ℕ) : IsCGWH (level P A r) := by
  let := (A.U r).cw
  have ht : T2Space (A.level r) := inferInstanceAs (T2Space (A.U r).space)
  have ht' : T2Space (KSpace (Raw P A r)) :=
    T2Space.of_injective_continuous (f := outK (X := Raw P A r)) (fun _ _ e => e) (forget (X := Raw P A r))
  apply collapse_isCGWH (A := KSpace (Raw P A r)) weakHausdorff_of_t2
    (s := infinity P A r)
  apply IsClosed.preimage (forget (X := Raw P A r)) (t := {z | infinity P A r z})
  rw [isClosed_sum_iff]
  exact ⟨isClosed_eq continuous_subtype_val.snd continuous_const,
    show IsClosed Set.univ from isClosed_univ⟩

theorem q_pt {z : Raw P A r} (h : infinity P A r z) :
    q P A r z = (level P A r).point :=
  Quot.sound (r := collapseRel (infinity P A r)) ⟨h,trivial⟩

theorem levelCases (y : level P A r) :
    y = (level P A r).point ∨ ∃ x z h, y = mk P A r x z h := by
  refine Quot.inductionOn y ?_
  rintro (⟨⟨x,z⟩,h⟩|⟨⟩)
  · exact .inr ⟨x,z,h,rfl⟩
  · exact .inl rfl

structure Line (A : Utower) where
  d : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1))
  formula : ∀ r N (a : Frame ℂ r N), ∃ b, addsLine a b ∧
    ∀ (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ v,
      d r (suspMk _ t (suspMk _ u (A.rep a v))) =
        A.rep b (Fin.cons (⟨chart t, chart u⟩ : ℂ) v)

def Line.act (D : Line A) (r : ℕ) (t u : I) (y : A.level r) :=
  D.d r (suspMk _ t (suspMk _ u y))

theorem Line.zero (D : Line A) (r : ℕ) (t u : I) (y : A.level r)
    (h : t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1 ∨ y = A.pt r) :
    D.act r t u y = A.pt (r+1) := by
  unfold Line.act
  rw [suspMk_eq_point (show t = 0 ∨ t = 1 ∨ suspMk _ u y = _ from
    h.imp_right (Or.imp_right fun a => suspMk_eq_point a))]
  exact (D.d r).point_eq


section
variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {s : ℕ}

theorem liftLevel (g : C(Z × P.X,Q.X)) (f : C(Z × A.level r,A.level s))
    (pt : ∀ z, f (z,A.pt r) = A.pt s)
    (res : ∀ z x y, Supports P A r x y → Supports Q A s (g (z,x)) (f (z,y))) :
    ∃ m : C(Z × level P A r,level Q A s),
      (∀ z, m (z,(level P A r).point) = (level Q A s).point) ∧
      ∀ z x y h, m (z,mk P A r x y h) =
        mk Q A s (g (z,x)) (f (z,y)) (res z x y h) := by
  let a : Z × Raw P A r → Raw Q A s := fun p => match p.2 with
    | .inl b => .inl ⟨(g (p.1,b.val.1),f (p.1,b.val.2)),res _ _ _ b.property⟩
    | .inr _ => .inr ()
  have ca : Continuous a := by
    apply Homeomorph.prodSumDistrib.symm.isQuotientMap.continuous_iff.mpr
    apply continuous_sum_dom.mpr
    refine ⟨?_,continuous_const⟩
    exact continuous_inl.comp (((g.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd).fst)).prodMk
      (f.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
        continuous_snd).snd))).subtype_mk _)
  have hz (z : Z) (b : Raw P A r) (h : infinity P A r b) :
      q Q A s (a (z,b)) = (level Q A s).point := by
    apply q_pt
    cases b with
    | inl b =>
      change b.val.2 = A.pt r at h
      change f (z,b.val.2) = A.pt s
      rw [h,pt]
    | inr => trivial
  let m : Z × level P A r → level Q A s := fun p =>
    Quot.lift (fun b => q Q A s (a (p.1,b))) (fun b c h =>
      (hz _ b h.1).trans (hz _ c h.2).symm) p.2
  have cm : Continuous m := by
    have hq : IsQuotientMap (q P A r) := isQuotientMap_quot_mk
    apply hq.continuous_lift_prod_right
    let e := Homeomorph.prodComm (KSpace (Raw P A r)) Z
    let : UCompactlyGeneratedSpace.{0} (KSpace (Raw P A r) × Z) :=
      compactlyGenerated_prod_compact Z
    let : UCompactlyGeneratedSpace.{0} (Z × KSpace (Raw P A r)) :=
      uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced
    have cq : Continuous (q Q A s) := continuous_quot_mk
    exact cq.comp (intoK (ca.comp (continuous_fst.prodMk (forget.comp continuous_snd))))
  exact ⟨⟨m,cm⟩,fun _ => rfl,fun _ _ _ _ => rfl⟩
end

theorem push (u : Over P Q) (A : Utower) (r : ℕ) :
    ∃ m : BasedMap (level P A r) (level Q A r),
      ∀ x y h, ∃ h', m (mk P A r x y h) = mk Q A r (u.g x) y h' := by
  obtain ⟨m,hm,e⟩ := liftLevel (Z := Unit) (P := P) (Q := Q) (A := A) (r := r)
    (s := r) (u.g.comp .snd) .snd (fun _ => rfl) (by
      intro _ x y h
      change Supports Q A r (u.g x) y
      unfold Supports at *
      rw [u.over]
      exact h)
  exact ⟨⟨⟨fun y => m ((),y),m.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    hm ()⟩,fun x y h => ⟨_,e () x y h⟩⟩

theorem doubleDesc {U V : BasedSpace.{0}} (m : C((I × I) × U,V))
    (h : ∀ t u x, t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1 ∨ x = U.point → m ((t,u),x) = V.point) :
    ∃ d : BasedMap (suspension (suspension U)) V,
      ∀ t u x, d (suspMk _ t (suspMk _ u x)) = m ((t,u),x) := by
  let a : C(I × suspension U,V) := liftInterval
    (r := collapseRel (fun p : I × U => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = U.point))
    (m.comp ⟨_,(Homeomorph.prodAssoc I I U).symm.continuous⟩)
    (fun t x y e => (h t x.1 x.2 (.inr (.inr e.1))).trans
      (h t y.1 y.2 (.inr (.inr e.2))).symm)
  refine ⟨suspDesc a ?_,fun _ _ _ => rfl⟩
  rintro ⟨t,x⟩
  change t = 0 ∨ t = 1 ∨ x = (suspension U).point → a (t,x) = V.point
  rintro (ht|ht|rfl)
  · induction x using Quot.inductionOn with
    | _ z => exact h t z.1 z.2 (.inl ht)
  · induction x using Quot.inductionOn with
    | _ z => exact h t z.1 z.2 (.inr (.inl ht))
  · exact h t 0 U.point (.inr (.inr (.inl rfl)))

theorem step (fixLine : BottSpaceSpec.lineCompatibility) (D : Line A) (P : Base B) (r : ℕ) :
    ∃ d : BasedMap (suspension (suspension (level P A r))) (level P A (r+1)),
    ∀ t u x y h, ∃ h', d (suspMk _ t (suspMk _ u (mk P A r x y h))) =
      mk P A (r+1) x (D.act r t u y) h' := by
  let f : C((I × I) × A.level r,A.level (r+1)) :=
    ⟨fun p => D.act r p.1.1 p.1.2 p.2,(D.d r).hom.continuous.comp
      ((continuous_suspMk _).comp (continuous_fst.fst.prodMk
        ((continuous_suspMk _).comp (continuous_fst.snd.prodMk continuous_snd))))⟩
  have res (z : I × I) x y (h : Supports P A r x y) :
      Supports P A (r+1) x (f (z,y)) := by
    by_cases hz : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1 ∨ y = A.pt r
    · exact .inl (D.zero r z.1 z.2 y hz)
    push Not at hz
    obtain ⟨a,b,c,d,e⟩ := hz
    obtain ⟨N,w,v,hx,rfl⟩ := h.resolve_left e
    obtain ⟨w',hw',eq⟩ := D.formula r N w
    exact .inr ⟨_,w',_,hx.trans (fixLine B w w' hw').symm,eq z.1 z.2 a b c d v⟩
  obtain ⟨m,pt,eq⟩ := liftLevel (P := P) (Q := P) (A := A) (r := r) (s := r+1)
    .snd f (fun z => D.zero r z.1 z.2 _ (.inr (.inr (.inr (.inr rfl))))) res
  have hm (t u : I) (x : level P A r)
      (h : t = 0 ∨ t = 1 ∨ u = 0 ∨ u = 1 ∨ x = (level P A r).point) :
      m ((t,u),x) = (level P A (r+1)).point := by
    by_cases hp : x = (level P A r).point
    · rw [hp,pt]
    obtain ⟨a,y,hy,rfl⟩ := (levelCases x).resolve_left hp
    rw [eq]
    exact q_pt (z := .inl ⟨(a,f ((t,u),y)),res _ a y hy⟩)
      (D.zero r t u y (h.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
        (fun e => (hp e).elim))))))
  obtain ⟨d,hd⟩ := doubleDesc m hm
  exact ⟨d,fun t u x y h => ⟨_,(hd _ _ _).trans (eq _ x y h)⟩⟩

theorem ranks (fixLine : BottSpaceSpec.lineCompatibility) (interp : interpolation.{0})
    (D : Line A) (P : Base B) : ∃ M : RankModel P A, ∀ r t u x y h, ∃ h',
      M.d r (suspMk _ t (suspMk _ u (mk P A r x y h))) =
        mk P A (r+1) x (D.act r t u y) h' := by
  choose d hd using step fixLine D P
  obtain ⟨E,hE⟩ := interp (level P A) (levelCG P A) d
  refine ⟨⟨d,E,hE,?_⟩,hd⟩
  intro r N a
  obtain ⟨b,hb,e⟩ := D.formula r N a
  refine ⟨b,hb,?_⟩
  intro x _ t u ht ht' hu hu' v h
  have w := hd r t u x (A.rep a v) h
  unfold Line.act at w
  rw [e _ _ ht ht' hu hu'] at w
  exact w

section
variable {U V W Z U' V' W' Z' : BasedSpace.{0}}

theorem move {f : BasedMap U V} (a : U' = U) (b : V' = V) :
    ∃ g : BasedMap U' V', HEq g f := by
  subst U' V'
  exact ⟨f,HEq.rfl⟩

theorem square {f : BasedMap U V} {g : BasedMap W Z}
    {d : BasedMap (suspension U) W} {e : BasedMap (suspension V) Z}
    {f' : BasedMap U' V'} {g' : BasedMap W' Z'}
    {d' : BasedMap (suspension U') W'} {e' : BasedMap (suspension V') Z'}
    (a : U' = U) (b : V' = V) (c : W' = W) (l : Z' = Z)
    (hf : HEq f' f) (hg : HEq g' g) (hd : HEq d' d) (he : HEq e' e)
    (h : ∀ t x, g (d (suspMk _ t x)) = e (suspMk _ t (f x))) :
    ∀ t x, g' (d' (suspMk _ t x)) = e' (suspMk _ t (f' x)) := by
  subst U' V' W' Z'
  cases hf
  cases hg
  cases hd
  cases he
  exact h

theorem same {f g : BasedMap U V} {m : BasedMap U' V'}
    (a : HEq f m) (b : HEq g m) : f = g := eq_of_heq (a.trans b.symm)
end

theorem mapInterleaved {X Y : ℕ → BasedSpace.{0}} {d e}
    {E F : Sequential.SequentialSpectrum.{0}} (hE : interleaves X d E) (hF : interleaves Y e F)
    (m : ∀ r, BasedMap (X r) (Y r))
    (comm : ∀ r t x, m (r+1) (d r (suspMk _ t x)) = e r (suspMk _ t (suspMap (m r) x))) :
    ∃ a : E ⟶ F, ∀ r, HEq (a.hom.level (2*r)) (m r) ∧
      HEq (a.hom.level (2*r+1)) (suspMap (m r)) := by
  have h (n : ℕ) : ∃ f : BasedMap (E.obj.stage n) (F.obj.stage n),
      (∀ r, n = 2*r → HEq f (m r)) ∧ (∀ r, n = 2*r+1 → HEq f (suspMap (m r))) := by
    obtain ⟨r,hr⟩ : ∃ r, n = 2*r ∨ n = 2*r+1 := ⟨n/2,by omega⟩
    rcases hr with rfl|rfl
    · obtain ⟨f,hf⟩ := move (f := m r) (hE r).1 (hF r).1
      exact ⟨f,fun i e => by rw [show i = r by omega]; exact hf,fun i e => by omega⟩
    · obtain ⟨f,hf⟩ := move (f := suspMap (m r)) (hE r).2.1 (hF r).2.1
      exact ⟨f,fun i e => by omega,fun i e => by rw [show i = r by omega]; exact hf⟩
  choose f hf using h
  refine ⟨⟨⟨f,?_⟩⟩,fun r => ⟨(hf _).1 r rfl,(hf _).2 r rfl⟩⟩
  intro n
  obtain ⟨r,hr⟩ : ∃ r, n = 2*r ∨ n = 2*r+1 := ⟨n/2,by omega⟩
  rcases hr with rfl|rfl
  · exact square (hE r).1 (hF r).1 (hE r).2.1 (hF r).2.1
      ((hf _).1 r rfl) ((hf _).2 r rfl) (hE r).2.2.1 (hF r).2.2.1 (fun _ _ => rfl)
  · have w : 2*r+1+1 = 2*(r+1) := by omega
    exact square (hE r).2.1 (hF r).2.1
      ((congrArg E.obj.stage w).trans (hE _).1) ((congrArg F.obj.stage w).trans (hF _).1)
      ((hf _).2 r rfl) ((hf _).1 _ w) (hE r).2.2.2 (hF r).2.2.2 (comm r)

def Acts {P Q : Base B} (u : Over P Q) (m : BasedMap (level P A r) (level Q A r)) :=
  ∀ x y h, ∃ h', m (mk P A r x y h) = mk Q A r (u.g x) y h'

theorem acts_unique {u : Over P Q} {m n : BasedMap (level P A r) (level Q A r)}
    (h : Acts u m) (k : Acts u n) : m = n := by
  apply BasedMap.ext
  intro x
  rcases levelCases x with rfl|⟨a,b,c,rfl⟩
  · exact m.point_eq.trans n.point_eq.symm
  obtain ⟨_,e⟩ := h a b c
  obtain ⟨_,f⟩ := k a b c
  exact e.trans f.symm

theorem susp_id (X : BasedSpace.{0}) : suspMap (BasedMap.id X) = BasedMap.id _ := by
  apply BasedMap.ext
  intro x
  induction x using Quot.inductionOn with
  | _ => rfl

theorem susp_comp {X Y Z : BasedSpace.{0}} (f : BasedMap X Y) (g : BasedMap Y Z) :
    suspMap (g.comp f) = (suspMap g).comp (suspMap f) := by
  apply BasedMap.ext
  intro x
  induction x using Quot.inductionOn with
  | _ => rfl

theorem heId {X Y : BasedSpace.{0}} (e : X = Y) :
    HEq (BasedMap.id X) (BasedMap.id Y) := by subst Y; rfl

theorem heComp {X Y Z X' Y' Z' : BasedSpace.{0}}
    {f : BasedMap X Y} {g : BasedMap Y Z} {f' : BasedMap X' Y'} {g' : BasedMap Y' Z'}
    (a : X = X') (b : Y = Y') (c : Z = Z') (h : HEq f f') (k : HEq g g') :
    HEq (g.comp f) (g'.comp f') := by
  subst X' Y' Z'
  cases h
  cases k
  rfl

theorem assemble (B : BU) (D : Line A) (fixLine : BottSpaceSpec.lineCompatibility)
    (interp : interpolation.{0}) : Nonempty (Realization B) := by
  choose E hE using fun P : Base B => ranks fixLine interp D P
  choose m hm using fun (P Q : Base B) (u : Over P Q) r => push u A r
  have comm (P Q : Base B) (u : Over P Q) (r : ℕ) t x :
      m P Q u (r+1) ((E P).d r (suspMk _ t x)) =
        (E Q).d r (suspMk _ t (suspMap (m P Q u r) x)) := by
    induction x using Quot.inductionOn with
    | _ p =>
      obtain ⟨v,y⟩ := p
      change m P Q u (r+1) ((E P).d r (suspMk _ t (suspMk _ v y))) =
        (E Q).d r (suspMk _ t (suspMk _ v (m P Q u r y)))
      rcases levelCases y with rfl|⟨a,b,c,rfl⟩
      · rw [(m P Q u r).point_eq,suspMk_eq_point (.inr (.inr rfl)),
          suspMk_eq_point (.inr (.inr rfl)),(E P).d r |>.point_eq,
          (m P Q u (r+1)).point_eq,suspMk_eq_point (.inr (.inr rfl)),
          suspMk_eq_point (.inr (.inr rfl)),(E Q).d r |>.point_eq]
      obtain ⟨_,e⟩ := hm P Q u r a b c
      obtain ⟨c',l⟩ := hE P r t v a b c
      rw [e,l,(hm P Q u _ _ _ c').choose_spec,(hE Q r t v _ _ _).choose_spec]
  choose f hf using fun (P Q : Base B) (u : Over P Q) =>
    mapInterleaved (E P).stages (E Q).stages (m P Q u) (comm P Q u)
  refine ⟨⟨A,E,fun {P Q} => f P Q,fun {P Q} u r =>
    ⟨m P Q u r,(hf P Q u r).1,(hf P Q u r).2,hm P Q u r⟩,?_,?_⟩⟩
  · intro P
    have hi (r) : m P P (.id P) r = BasedMap.id _ :=
      acts_unique (u := .id P) (hm _ _ _ _) (fun _ _ h => ⟨h,rfl⟩)
    apply CategoryTheory.ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n x
    obtain ⟨r,hr⟩ : ∃ r, n = 2*r ∨ n = 2*r+1 := ⟨n/2,by omega⟩
    have h := hf P P (.id P) r
    rw [hi,susp_id] at h
    rcases hr with rfl|rfl
    · exact DFunLike.congr_fun (congrArg BasedMap.hom
        (same h.1 (heId ((E P).stages r).1))) x
    · exact DFunLike.congr_fun (congrArg BasedMap.hom
        (same h.2 (heId ((E P).stages r).2.1))) x
  · intro P Q R u v
    have hc (r) : m P R (u.thenMap v) r = (m Q R v r).comp (m P Q u r) := by
      apply acts_unique (u := u.thenMap v) (hm _ _ _ _)
      intro x y h
      obtain ⟨h',a⟩ := hm P Q u r x y h
      obtain ⟨h'',b⟩ := hm Q R v r (u.g x) y h'
      exact ⟨h'',(congrArg (m Q R v r) a).trans b⟩
    apply CategoryTheory.ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n x
    obtain ⟨r,hr⟩ : ∃ r, n = 2*r ∨ n = 2*r+1 := ⟨n/2,by omega⟩
    have h := hf P R (u.thenMap v) r
    rw [hc,susp_comp] at h
    have a := hf P Q u r
    have b := hf Q R v r
    rcases hr with rfl|rfl
    · exact DFunLike.congr_fun (congrArg BasedMap.hom (same h.1 (heComp
        ((E P).stages r).1 ((E Q).stages r).1 ((E R).stages r).1 a.1 b.1))) x
    · exact DFunLike.congr_fun (congrArg BasedMap.hom (same h.2 (heComp
        ((E P).stages r).2.1 ((E Q).stages r).2.1 ((E R).stages r).2.1 a.2 b.2))) x

open P202.Topology P202Specs.Topology JointTopology.Homotopy

def sectionAt (X : Type) [TopologicalSpace X] (t : I) : C(X,I × X) :=
  ⟨fun x => (t,x),continuous_const.prodMk continuous_id⟩

theorem sectionWeak (X : Type) [TopologicalSpace X] (t : I) :
    HPi.Spec.weakEquivalence (sectionAt X t) := by
  have p : IsWeakHomotopyEquivalence (ContinuousMap.snd : C(I × X,X)) := by
    apply weakHomotopyEquivalence_of_deformation _ (sectionAt X 0) (fun _ => rfl)
    exact ⟨⟨fun z => (unitInterval.symm z.1 * z.2.1,z.2.2),by fun_prop⟩,
      fun z => by simp,fun z => by simp [sectionAt]⟩
  exact weakHomotopyEquivalence_of_comp _ _ p (homeomorph_weakHomotopyEquivalence
    (Homeomorph.refl X))

theorem transport (M : Realization B) (w : M.Invariance) : M.Transport := by
  intro P Q g hg h
  obtain ⟨H⟩ := h
  let C₀ : Base B := ⟨I × P.X,H.toContinuousMap⟩
  let P' : Base B := ⟨P.X,Q.f.comp g⟩
  let a : Over P C₀ := ⟨sectionAt _ 0,H.map_zero_left⟩
  let b : Over P' C₀ := ⟨sectionAt _ 1,H.map_one_left⟩
  let c : Over P' Q := ⟨g,fun _ => rfl⟩
  have ia : IsIso (M.arrow a) := w a (sectionWeak _ 0)
  have ib : IsIso (M.arrow b) := w b (sectionWeak _ 1)
  have ic : IsIso (M.arrow c) := w c hg
  exact ⟨asIso (M.arrow a) ≪≫ (asIso (M.arrow b)).symm ≪≫ asIso (M.arrow c)⟩

theorem compactLift (P : Base B) [CompactSpace X] (g : C(X,P.X)) :
    ∃ r, ∀ s, r ≤ s → ∃ l : C(X,Plane ℂ s ⊤),
      ∀ x, B.tower.inc s (l x) = P.f (g x) := by
  obtain ⟨r,l,hl⟩ := B.stages.2.2 X (P.f.comp g)
  refine ⟨r,?_⟩
  intro s h
  induction h with
  | refl => exact ⟨l,hl⟩
  | @step s _ ih =>
    obtain ⟨m,hm⟩ := ih
    let n := B.tower.step s ∘ m
    have eq : B.tower.inc (s+1) ∘ n = P.f.comp g :=
      funext fun x => (B.tower.compat s (m x)).trans (hm x)
    exact ⟨⟨n,(B.tower.emb _).continuous_iff.mpr (eq.symm ▸ (P.f.comp g).continuous)⟩,
      congrFun eq⟩

theorem lineExists : ∃ A : Utower, Nonempty (Line A) := by
  obtain ⟨A,d,_,_,_,_,_,_,h⟩ := complexModelTheorem
  exact ⟨A,⟨⟨d,h⟩⟩⟩

theorem rankConstructionCore : ThomFunctorSpec.rankConstruction := by
  obtain ⟨A,⟨D⟩⟩ := lineExists
  exact ⟨A,fun _ P => ⟨(ranks (@BottSpace.fixedLine) interpolationTheorem D P).choose⟩⟩

theorem realizationCore : ThomFunctorSpec.realization := by
  obtain ⟨A,⟨D⟩⟩ := lineExists
  exact fun B => assemble B D (@BottSpace.fixedLine) interpolationTheorem


open Set
def kmap (f : X → Y) : KSpace X → KSpace Y := inK ∘ f ∘ outK

theorem closedK {f : X → Y} (hf : IsClosedEmbedding f) : IsClosedEmbedding (kmap f) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (intoK (hf.continuous.comp forget)) (fun _ _ e => hf.injective e)
  intro s hs
  refine UCompactlyGeneratedSpace.isClosed fun K g => ?_
  let v := outK ∘ g
  have cv : Continuous v := forget.comp g.continuous
  let t := v ⁻¹' range f
  have ht : IsClosed t := hf.isClosed_range.preimage cv
  let : CompactSpace t := isCompact_iff_compactSpace.mp ht.isCompact
  choose a ha using fun x : t => (show v x ∈ range f from x.property)
  have ca : Continuous a := hf.isEmbedding.continuous_iff.mpr
    ((cv.comp continuous_subtype_val).congr fun x => (ha x).symm)
  have he : g ⁻¹' (kmap f '' s) = Subtype.val '' ((inK ∘ a) ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨b,hb,h⟩
      let y : t := ⟨x,⟨outK b,h⟩⟩
      refine ⟨y,?_,rfl⟩
      have e : inK (a y) = b := hf.injective ((ha y).trans (show f (outK b) = v y from h).symm)
      change inK (a y) ∈ s
      exact e.symm ▸ hb
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,hy,ha y⟩
  change IsClosed (g ⁻¹' (kmap f '' s))
  rw [he]
  have hk : Continuous (inK ∘ a) := continuous_to_kification (K := CompHaus.of t) ⟨a,ca⟩
  exact ht.isClosedEmbedding_subtypeVal.isClosedMap _
    (hs.preimage hk)

abbrev Supported (P : Base B) (A : Utower) (r : ℕ) :=
  {z : P.X × A.level r // Supports P A r z.1 z.2}

theorem supports_iff (u : Over P Q) (x : P.X) (y : A.level r) :
    Supports Q A r (u.g x) y ↔ Supports P A r x y := by
  unfold Supports
  rw [u.over]

def onSupport (u : Over P Q) (A : Utower) (r : ℕ) :
    Supported P A r → Supported Q A r :=
  fun z => ⟨(u.g z.val.1,z.val.2),(supports_iff u _ _).mpr z.property⟩

theorem closedSupport (u : Over P Q) (A : Utower) (r : ℕ) (hu : IsClosedEmbedding u.g) :
    IsClosedEmbedding (onSupport u A r) := by
  constructor
  · exact IsEmbedding.of_comp (g := Subtype.val)
      ((u.g.continuous.comp continuous_subtype_val.fst).prodMk
        continuous_subtype_val.snd |>.subtype_mk _) continuous_subtype_val
      ((hu.isEmbedding.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal)
  · have eq : range (onSupport u A r) =
        (fun z : Supported Q A r => z.val.1) ⁻¹' range u.g := by
      ext z
      constructor
      · rintro ⟨b,rfl⟩
        exact ⟨_,rfl⟩
      · rintro ⟨x,h⟩
        have k : Supports Q A r (u.g x) z.val.2 := h.symm ▸ z.property
        exact ⟨⟨(x,z.val.2),(supports_iff u _ _).mp k⟩,Subtype.ext (Prod.ext h rfl)⟩
    rw [eq]
    exact hu.isClosed_range.preimage continuous_subtype_val.fst

def rawMap (u : Over P Q) (A : Utower) (r : ℕ) : Raw P A r → Raw Q A r :=
  Sum.elim (Sum.inl ∘ onSupport u A r) Sum.inr

theorem closedRaw (u : Over P Q) (A : Utower) (r : ℕ) (hu : IsClosedEmbedding u.g) :
    IsClosedEmbedding (rawMap u A r) := by
  have h := closedSupport u A r hu
  apply (IsClosedEmbedding.inl.comp h).sumElim IsClosedEmbedding.inr
  rintro (a|a) (b|b) e
  · exact congrArg Sum.inl (h.injective (Sum.inl.inj e))
  · cases e
  · cases e
  · exact congrArg Sum.inr (Sum.inr.inj e)

theorem acts_raw {u : Over P Q} {m : BasedMap (level P A r) (level Q A r)}
    (hm : Acts u m) (z : KSpace (Raw P A r)) :
    m (q P A r z) = q Q A r (kmap (rawMap u A r) z) := by
  revert z
  change ∀ b : Raw P A r, m (q P A r b) = q Q A r (rawMap u A r b)
  rintro (⟨⟨x,y⟩,h⟩|⟨⟩)
  · exact (hm x y h).choose_spec
  · exact m.point_eq

open private eq_collapse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem closedLevel {u : Over P Q} {m : BasedMap (level P A r) (level Q A r)}
    (hu : IsClosedEmbedding u.g) (hm : Acts u m)
    (closed : IsClosedMap (q Q A r)) : IsClosedEmbedding m.hom := by
  let f := kmap (rawMap u A r)
  have hf := closedK (closedRaw u A r hu)
  have hp : IsQuotientMap (q P A r) := isQuotientMap_quot_mk
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap m.hom.continuous
  · intro x y
    obtain ⟨a,rfl⟩ := hp.surjective x
    obtain ⟨b,rfl⟩ := hp.surjective y
    rw [acts_raw hm,acts_raw hm]
    intro e
    rcases (eq_collapse (infinity Q A r) (f a) (f b)).mp e with h|⟨ha,hb⟩
    · exact congrArg (q P A r) (hf.injective h)
    have ref (z : KSpace (Raw P A r)) : infinity Q A r (f z) → infinity P A r z := by
      revert z
      change ∀ z : Raw P A r, infinity Q A r (rawMap u A r z) → infinity P A r z
      rintro (_|_) h <;> exact h
    exact (q_pt (ref a ha)).trans (q_pt (ref b hb)).symm
  · intro s hs
    have e : m.hom '' s = q Q A r '' (f '' (q P A r ⁻¹' s)) := by
      ext x
      constructor
      · rintro ⟨y,h,rfl⟩
        obtain ⟨z,rfl⟩ := hp.surjective y
        exact ⟨_,⟨z,h,rfl⟩,(acts_raw hm z).symm⟩
      · rintro ⟨_,⟨z,h,rfl⟩,rfl⟩
        exact ⟨_,h,acts_raw hm z⟩
    rw [e]
    exact closed _ (hf.isClosedMap _ (hs.preimage hp.continuous))

abbrev J := TelescopeSpec.J.{0}

theorem bounded {P : J → Base B} (j : ∀ i, Over (P i) Q)
    (inj : ∀ i, Function.Injective (j i).g)
    (mono : Monotone fun i => range (j i).g)
    (cov : ∀ x, ∃ i, x ∈ range (j i).g)
    (fin : ∀ U : Set Q.X, (∀ i, IsClosed ((j i).g ⁻¹' U)) → IsClosed U)
    (K : Set Q.X) (hc : IsCompact K) : ∃ i, K ⊆ range (j i).g := by
  classical
  by_contra! h
  choose x hx hn using fun n : ℕ => Set.not_subset.mp (h ⟨n⟩)
  have discrete (S : Set Q.X) (hs : S ⊆ range x) : IsClosed S := by
    apply fin
    intro i
    apply Set.Finite.isClosed
    apply (((finite_Iio i.down).image x).preimage (inj i).injOn).subset
    intro a ha
    obtain ⟨n,e⟩ := hs ha
    exact ⟨n,lt_of_not_ge fun l => hn n (mono (show i ≤ (⟨n⟩ : J) from l)
      ⟨a,e.symm⟩),e⟩
  have hd : IsDiscrete (range x) := isDiscrete_iff_forall_mem_exists_isClosed.mpr
    fun S hs => ⟨S,discrete S hs,inter_eq_left.mpr hs⟩
  have hfin := (hc.of_isClosed_subset (discrete _ Subset.rfl) (range_subset_iff.mpr hx)).finite hd
  obtain ⟨i,hi⟩ := (hfin.image fun z => (cov z).choose).bddAbove
  exact hn i.down (mono (hi (mem_image_of_mem _ (mem_range_self i.down))) (cov _).choose_spec)

theorem rawBound {P : J → Base B} (j : ∀ i, Over (P i) Q)
    (b : ∀ K : Set Q.X, IsCompact K → ∃ i, K ⊆ range (j i).g)
    (S : Set (Raw Q A r)) (hs : IsCompact S) :
    ∃ i, S ⊆ range (rawMap (j i) A r) := by
  let p : Supported Q A r → Q.X := fun a => a.val.1
  have hc : IsCompact (Sum.inl ⁻¹' S : Set (Supported Q A r)) :=
    IsClosedEmbedding.inl.isCompact_preimage hs
  obtain ⟨i,hi⟩ := b _ (hc.image (show Continuous p from continuous_subtype_val.fst))
  refine ⟨i,?_⟩
  rintro (z|z) hz
  · obtain ⟨x,h⟩ := hi ⟨z,hz,rfl⟩
    change (j i).g x = z.val.1 at h
    have k : Supports Q A r ((j i).g x) z.val.2 := h.symm ▸ z.property
    exact ⟨.inl ⟨(x,z.val.2),(supports_iff (j i) _ _).mp k⟩,
      congrArg Sum.inl (Subtype.ext (Prod.ext h rfl))⟩
  · exact ⟨.inr z,rfl⟩

theorem finalLevels {P : J → Base B} {j : ∀ i, Over (P i) Q}
    (b : ∀ K : Set Q.X, IsCompact K → ∃ i, K ⊆ range (j i).g)
    (hj : ∀ i, IsClosedEmbedding (j i).g)
    {m : ∀ i, BasedMap (level (P i) A r) (level Q A r)}
    (hm : ∀ i, Acts (j i) (m i)) :
    (∀ y, ∃ i, y ∈ range (m i).hom) ∧
    ∀ s : Set (level Q A r), (∀ i, IsClosed ((m i).hom ⁻¹' s)) → IsClosed s := by
  have hq : IsQuotientMap (q Q A r) := isQuotientMap_quot_mk
  constructor
  · intro y
    obtain ⟨z,rfl⟩ := hq.surjective y
    obtain ⟨i,hi⟩ := rawBound (A := A) (r := r) j b _ (isCompact_singleton (x := outK z))
    obtain ⟨w,e⟩ := hi (mem_singleton _)
    exact ⟨i,q _ _ _ w,(acts_raw (hm i) w).trans (congrArg (q Q A r) (show kmap (rawMap (j i) A r) w = z from e))⟩
  · intro s hs
    apply hq.isCoinducing.isClosed_preimage.mp
    refine UCompactlyGeneratedSpace.isClosed fun K g => ?_
    obtain ⟨i,hi⟩ := rawBound (A := A) (r := r) j b _
      (isCompact_range (forget.comp g.continuous))
    let f := kmap (rawMap (j i) A r)
    choose a ha using fun x => (show g x ∈ range f from hi (mem_range_self x))
    have ca : Continuous a := (closedK (closedRaw (j i) A r (hj i))).isEmbedding.continuous_iff.mpr
      (g.continuous.congr fun x => (ha x).symm)
    have e : q Q A r ∘ g = (m i).hom ∘ q (P i) A r ∘ a :=
      funext fun x => (congrArg (q Q A r) (ha x).symm).trans (acts_raw (hm i) _).symm
    rw [← preimage_comp,e]
    exact (hs i).preimage ((show Continuous (q (P i) A r) from continuous_quot_mk).comp ca)

def Family {X : J → BasedSpace.{0}} {Y : BasedSpace.{0}} (m : ∀ i, BasedMap (X i) Y) :=
  (∀ i, IsClosedEmbedding (m i).hom) ∧
  (∀ y, ∃ i, y ∈ range (m i).hom) ∧
  ∀ s : Set Y, (∀ i, IsClosed ((m i).hom ⁻¹' s)) → IsClosed s

theorem changeFamily {X X' : J → BasedSpace.{0}} {Y Y' : BasedSpace.{0}}
    {m : ∀ i, BasedMap (X i) Y} {m' : ∀ i, BasedMap (X' i) Y'}
    (a : ∀ i, X i = X' i) (b : Y = Y') (c : ∀ i, HEq (m i) (m' i)) (h : Family m') :
    Family m := by
  have e := funext a
  subst X' Y'
  rw [show m = m' from funext fun i => eq_of_heq (c i)]
  exact h

theorem levelHomeo {E F : ConvenientSpectrum.{0}} (e : E ≅ F) (n : ℕ) :
    ∃ a : E.obj.stage n ≃ₜ F.obj.stage n, ∀ x, a x = e.hom.hom.level n x := by
  refine ⟨⟨⟨e.hom.hom.level n,e.inv.hom.level n,?_,?_⟩,(e.hom.hom.level n).hom.continuous,
    (e.inv.hom.level n).hom.continuous⟩,fun _ => rfl⟩
  · intro x
    exact congrArg (fun f : E ⟶ E => f.hom.level n x) e.hom_inv_id
  · intro x
    exact congrArg (fun f : F ⟶ F => f.hom.level n x) e.inv_hom_id

theorem isoFamily {X X' : J → ConvenientSpectrum.{0}} {Y Y' : ConvenientSpectrum.{0}}
    {g : ∀ i, X i ⟶ Y} {g' : ∀ i, X' i ⟶ Y'}
    (e : ∀ i, X i ≅ X' i) (z : Y ≅ Y')
    (h : ∀ i, g i ≫ z.hom = (e i).hom ≫ g' i) (n : ℕ)
    (hm : Family (fun i => (g' i).hom.level n)) :
    Family (fun i => (g i).hom.level n) := by
  choose a ha using fun i => levelHomeo (e i) n
  obtain ⟨b,hb⟩ := levelHomeo z n
  have eq (i) (x) : b ((g i).hom.level n x) = (g' i).hom.level n (a i x) := by
    rw [hb,ha]
    exact congrArg (fun f : X i ⟶ Y' => f.hom.level n x) (h i)
  refine ⟨?_,?_,?_⟩
  · intro i
    apply b.isClosedEmbedding.of_comp_iff.mp
    rw [show b ∘ ((g i).hom.level n).hom = ((g' i).hom.level n).hom ∘ a i from funext (eq i)]
    exact (hm.1 i).comp (a i).isClosedEmbedding
  · intro y
    obtain ⟨i,x,hx⟩ := hm.2.1 (b y)
    obtain ⟨t,rfl⟩ := (a i).surjective x
    exact ⟨i,t,b.injective ((eq i t).trans hx)⟩
  · intro s hs
    apply b.isClosedEmbedding.isClosed_iff_image_isClosed.mpr
    apply hm.2.2
    intro i
    apply (a i).isQuotientMap.isCoinducing.isClosed_preimage.mp
    have e' : (a i) ⁻¹' (((g' i).hom.level n).hom ⁻¹' (b '' s)) =
        ((g i).hom.level n).hom ⁻¹' s := by
      ext x
      change (g' i).hom.level n (a i x) ∈ b '' s ↔ _
      rw [← eq]
      exact b.injective.mem_set_image
    rw [e']
    exact hs i

open CategoryTheory.Limits

theorem cellsOfFamily {D : J ⥤ ConvenientSpectrum.{0}} {c : Cocone D} {n : ℕ}
    (h : Family (X := fun i => (D.obj i).obj.stage n) (Y := c.pt.obj.stage n) (fun i => (c.ι.app i).hom.level n)) : Nonempty (StableConesSpec.CellUnion c n) := by
  classical
  let m i := ((c.ι.app i).hom.level n).hom
  have covers (x : c.pt.obj.stage n) : ∃ k : ℕ, x ∈ range (m ⟨k⟩) := by
    obtain ⟨⟨i⟩,hi⟩ := h.2.1 x
    exact ⟨i,hi⟩
  let degree x := Nat.find (covers x)
  refine ⟨⟨fun i => (h.1 i).isEmbedding,ℕ,degree,fun k => ⟨⟨k⟩,?_⟩,?_⟩⟩
  · intro x hx
    change degree x = k at hx
    subst k
    exact Nat.find_spec (covers x)
  · intro s hs
    apply h.2.2
    intro i
    have mem (x) : m i x ∈ degree ⁻¹' Iic i.down :=
      Nat.find_min' (covers _) (show m i x ∈ range (m ⟨i.down⟩) from mem_range_self x)
    exact (hs _ (finite_Iic i.down)).preimage ((m i).continuous.subtype_mk mem)

theorem familyUnion (M : Realization B) (tel : ∀ [Preadditive H], TelescopeSpec.unions.{0})
    (suspend : ∀ {X : J → BasedSpace.{0}} {Y : BasedSpace.{0}} {m : ∀ i, BasedMap (X i) Y},
      IsCGWH Y → Family m → Family (fun i => suspMap (m i)))
    (closed : ∀ (P : Base B) (r : ℕ), IsClosedMap (q P M.A r)) : M.Unions := by
  intro p D c P Q j s e z _ h fac emb cov fin
  have step' (i : J) : range (j i).g ⊆ range (j (TelescopeSpec.next i)).g := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,fac i a⟩
  have mono : Monotone (fun i => range (j i).g) := by
    rintro ⟨a⟩ ⟨b⟩ hab
    change a ≤ b at hab
    induction hab with
    | refl => exact Subset.rfl
    | @step n _ ih => exact Subset.trans ih (step' ⟨n⟩)
  have b := bounded j (fun i => (emb i).injective) mono cov fin
  apply tel
  intro n
  apply cellsOfFamily
  apply isoFamily (X := D.obj) (Y := c.pt) (g := c.ι.app) (g' := fun i => M.map (j i)) e z h n
  obtain ⟨r,hr⟩ : ∃ r, n = 2*r ∨ n = 2*r+1 := ⟨n/2,by omega⟩
  choose m hm using fun i => M.formula (j i) r
  have acts : ∀ i, Acts (j i) (m i) := fun i => (hm i).2.2
  have fam : Family m := ⟨fun i => closedLevel (emb i) (acts i) (closed Q r),
    finalLevels b emb acts⟩
  rcases hr with rfl|rfl
  · exact changeFamily (fun i => ((M.obj (P i)).stages r).1) ((M.obj Q).stages r).1
      (fun i => (hm i).1) fam
  · exact changeFamily (fun i => ((M.obj (P i)).stages r).2.1) ((M.obj Q).stages r).2.1
      (fun i => (hm i).2.1) (suspend (levelCG Q M.A r) fam)

open private collapseClosed from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope

theorem closedQuotient (P : Base B) (A : Utower) (r : ℕ) : IsClosedMap (q P A r) := by
  obtain ⟨p,_⟩ := Triangles.additive.{0}
  let := (A.U r).cw
  have ht : T2Space (A.level r) := inferInstanceAs (T2Space (A.U r).space)
  apply collapseClosed (A := KSpace (Raw P A r)) (infinity P A r)
  apply IsClosed.preimage (forget (X := Raw P A r)) (t := {z | infinity P A r z})
  rw [isClosed_sum_iff]
  exact ⟨isClosed_eq continuous_subtype_val.snd continuous_const,
    show IsClosed Set.univ from isClosed_univ⟩

theorem unions (M : Realization B) : M.Unions :=
  familyUnion M (fun [_] => Telescope.unions)
    (fun hy hf => Telescope.suspendFamily hy hf) (fun P r => closedQuotient P M.A r)


open JointTopology.Bundles JointTopology.Bundles.Frames
open scoped OnePoint

/-- Forget the point of the parameter space and retain the tautological vector. -/
def vector (P : Base B) (A : Utower) (r : ℕ) : BasedMap (level P A r) (A.level r) := by
  let v : Raw P A r → A.level r := Sum.elim (fun z => z.val.2) (fun _ => A.pt r)
  have cv : Continuous v := continuous_sum_dom.mpr ⟨continuous_subtype_val.snd,continuous_const⟩
  have hv (z : Raw P A r) (h : infinity P A r z) : v z = A.pt r := by
    cases z with
    | inl => exact h
    | inr => rfl
  refine ⟨⟨Quot.lift v (fun a b h => (hv a h.1).trans (hv b h.2).symm),?_⟩,rfl⟩
  have hq : IsQuotientMap (q P A r) := isQuotientMap_quot_mk
  exact hq.continuous_iff.mpr (cv.comp forget)

theorem vector_injective (P : Base B) (hf : Function.Injective P.f) (A : Utower) (r : ℕ) :
    Function.Injective (vector P A r) := by
  have zero (x : level P A r) (h : vector P A r x = A.pt r) :
      x = (level P A r).point := by
    rcases levelCases x with e|⟨a,b,c,rfl⟩
    · exact e
    exact q_pt (z := .inl ⟨(a,b),c⟩) h
  intro x y e
  by_cases hx : vector P A r x = A.pt r
  · exact (zero x hx).trans (zero y (e.symm.trans hx)).symm
  have hy := mt e.trans hx
  obtain ⟨a,b,c,rfl⟩ := (levelCases x).resolve_left (fun k => hx (k ▸ rfl))
  obtain ⟨u,v,w,rfl⟩ := (levelCases y).resolve_left (fun k => hy (k ▸ rfl))
  change b = v at e
  subst v
  obtain ⟨N,i,p,h₁,h₂⟩ := c.resolve_left hx
  obtain ⟨M,j,t,h₃,h₄⟩ := w.resolve_left hx
  have h := ThomRing.common A (h₂.symm.trans h₄)
  have h' : extendPlane le_top (spanMap i) = extendPlane le_top (spanMap j) := by
    apply (Plane.mk.injEq ..).mpr
    exact congrArg (fun z : Utotal r (N+M) => z.base.space) h
  have hu := hf (h₁.trans ((congrArg (B.tower.inc r) h').trans h₃.symm))
  subst u
  rfl

theorem evaluationOnto (r N : ℕ) : Function.Surjective (@evaluate ℂ _ r ↑N) :=
  evaluationSurj (Models.standard ℂ r N) Charts.span_surjective

theorem vector_surjective (B : BU) [T2Space B.Space] (A : Utower) (r : ℕ) :
    Function.Surjective (vector (universal B) A r) := by
  intro y
  rcases ThomRing.level_cases A evaluationOnto y with h|⟨N,a,v,rfl⟩
  · exact ⟨_,(vector _ _ _).point_eq.trans h.symm⟩
  exact ⟨mk _ _ _ (B.tower.inc r (extendPlane le_top (spanMap a))) (A.rep a v)
    (.inr ⟨N,a,v,rfl,rfl⟩),rfl⟩

theorem universalClosed (B : BU) [T2Space B.Space] (A : Utower) (r : ℕ) :
    IsClosedMap (vector (universal B) A r) := by
  let P := universal B
  let v := vector P A r
  have hv : Function.Injective v := vector_injective P (fun _ _ e => e) A r
  intro S hs
  apply ((A.U r).finalTopology _).mpr
  intro N
  let := A.haus r N
  let := A.compact r N
  let : T2Space (Utotal r N) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (Utotal r N) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let : CompactSpace (Frame ℂ r N) := frameCompact
  let : T2Space (Frame ℂ r N) := frameHausdorff
  let D := Frame ℂ r N × OnePoint (Std ℂ r)
  let f : D → OnePoint (Utotal r N) := fun z => OnePoint.map (fun x => evaluate (z.1,x)) z.2
  have cf : Continuous f := properFamily _ (properEvaluation (Models.standard ℂ r N) inferInstance)
  let g : D → B.Space := fun z => B.tower.inc r (extendPlane le_top (spanMap z.1))
  have cg : Continuous g := (B.tower.emb r).continuous.comp
    ((StableGrass.extendCont r N).comp ((show Continuous (@spanMap ℂ _ r ↑N) from continuous_coinduced_rng).comp continuous_fst))
  let t := (A.U r).inc N ∘ f
  have ct : Continuous t := ((A.U r).emb N).continuous.comp cf
  have supp (z : D) : Supports P A r (g z) (t z) := by
    obtain ⟨a,y⟩ := z
    induction y using OnePoint.rec with
    | infty => exact .inl (A.basedInc r N)
    | coe x => exact .inr ⟨N,a,x,rfl,rfl⟩
  let l : D → Raw P A r := fun z => .inl ⟨(g z,t z),supp z⟩
  have cl : Continuous l := continuous_inl.comp ((cg.prodMk ct).subtype_mk supp)
  have ck : Continuous (inK ∘ l) :=
    continuous_to_kification (K := CompHaus.of D) ⟨l,cl⟩
  let a := q P A r ∘ inK ∘ l
  have ca : Continuous a := (show Continuous (q P A r) from continuous_quot_mk).comp ck
  let W := (A.U r).inc N ⁻¹' (v '' S)
  have h : IsClosed (f '' (a ⁻¹' S)) :=
    ((hs.preimage ca).isCompact.image cf).isClosed
  have eq : W = f '' (a ⁻¹' S) ∪ (W ∩ {∞}) := by
    ext y
    constructor
    · intro hy
      induction y using OnePoint.rec with
      | infty => exact .inr ⟨hy,rfl⟩
      | coe y =>
        obtain ⟨⟨b,w⟩,rfl⟩ := evaluationOnto r N y
        obtain ⟨x,hx,e⟩ := hy
        have he : x = a (b,w) := hv e
        exact .inl ⟨(b,w),show a (b,w) ∈ S from he ▸ hx,rfl⟩
    · rintro (⟨z,hz,rfl⟩|hy)
      · exact ⟨_,hz,rfl⟩
      · exact hy.1
  change IsClosed W
  rw [eq]
  exact h.union ((finite_singleton _).subset inter_subset_right).isClosed

def universalHomeo (B : BU) [T2Space B.Space] (A : Utower) (r : ℕ) :
    level (universal B) A r ≃ₜ A.level r :=
  (Equiv.ofBijective (vector (universal B) A r)
    ⟨vector_injective _ (fun _ _ e => e) _ _,vector_surjective B A r⟩).toHomeomorphOfContinuousClosed
      (vector _ _ _).hom.continuous (universalClosed B A r)

def viaHomeo {X Y : BasedSpace.{0}} (m : BasedMap X Y) :=
  ∃ e : X ≃ₜ Y, ∀ x, e x = m x

theorem homeoCongr {U V U' V' : BasedSpace.{0}} {f : BasedMap U V} {g : BasedMap U' V'}
    (h : U = U') (k : V = V') (a : HEq f g) (b : viaHomeo g) : viaHomeo f := by
  subst U' V'
  cases a
  exact b

theorem isoOfLevels {E F : ConvenientSpectrum.{0}} (f : E ⟶ F)
    (h : ∀ n, viaHomeo (f.hom.level n)) : IsIso f := by
  choose e he using h
  have base (n) : e n (E.obj.stage n).point = (F.obj.stage n).point :=
    (he _ _).trans (f.hom.level n).point_eq
  let m (n) : BasedMap (F.obj.stage n) (E.obj.stage n) :=
    ⟨⟨(e n).symm,(e n).symm.continuous⟩,(e n).symm_apply_eq.mpr (base n).symm⟩
  have left (n x) : m n (f.hom.level n x) = x := by
    rw [← he]
    exact (e n).symm_apply_apply x
  have right (n x) : f.hom.level n (m n x) = x := by
    rw [← he]
    exact (e n).apply_symm_apply x
  have comm (n t x) : m (n+1) (F.obj.structureMap n (suspMk _ t x)) =
      E.obj.structureMap n (suspMk _ t (m n x)) := by
    apply (e _).injective
    rw [he,he,right,f.hom.commute,right]
  refine ⟨⟨⟨⟨m,comm⟩⟩,?_,?_⟩⟩
  · apply CategoryTheory.ObjectProperty.hom_ext
    apply SpectrumMap.ext
    exact left
  · apply CategoryTheory.ObjectProperty.hom_ext
    apply SpectrumMap.ext
    exact right

theorem universalSpectrum (B : BU) [T2Space B.Space] (A : Utower)
    (M : RankModel (universal B) A) :
    ∃ (D : Line A) (E : Sequential.SequentialSpectrum.{0}),
      interleaves A.level D.d E ∧ Nonempty (M.E ≅ E) ∧
      ∃ f : M.E ⟶ E, IsIso f ∧
        ∀ r, HEq (f.hom.level (2*r)) (vector (universal B) A r) := by
  let P := universal B
  let m := vector P A
  let e := universalHomeo B A
  let i (r) : BasedMap (A.level r) (level P A r) :=
    ⟨⟨(e r).symm,(e r).symm.continuous⟩,(e r).symm_apply_eq.mpr rfl⟩
  have left (r x) : i r (m r x) = x := (e r).symm_apply_apply x
  let d r := (m (r+1)).comp ((M.d r).comp (suspMap (suspMap (i r))))
  have eq (r t u x) : d r (suspMk _ t (suspMk _ u (m r x))) =
      m (r+1) (M.d r (suspMk _ t (suspMk _ u x))) := by
    change m (r+1) (M.d r (suspMk _ t (suspMk _ u (i r (m r x))))) = _
    rw [left]
  have formula : ∀ r N (a : Frame ℂ r N), ∃ b, addsLine a b ∧
      ∀ (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ v,
        d r (suspMk _ t (suspMk _ u (A.rep a v))) =
          A.rep b (Fin.cons (⟨chart t, chart u⟩ : ℂ) v) := by
    intro r N a
    obtain ⟨b,hb,k⟩ := M.line r N a
    refine ⟨b,hb,?_⟩
    intro t u ht ht' hu hu' v
    let x := B.tower.inc r (extendPlane le_top (spanMap a))
    have h : Supports P A r x (A.rep a v) := .inr ⟨_,a,v,rfl,rfl⟩
    obtain ⟨_,w⟩ := k x rfl t u ht ht' hu hu' v h
    exact (eq r t u (mk P A r x (A.rep a v) h)).trans (congrArg (m _) w)
  obtain ⟨E,hE⟩ := interpolationTheorem A.level A.cg d
  have comm (r t x) : m (r+1) (M.d r (suspMk _ t x)) = d r (suspMk _ t (suspMap (m r) x)) := by
    induction x using Quot.inductionOn with
    | _ p => exact (eq r t p.1 p.2).symm
  obtain ⟨f,hf⟩ := mapInterleaved M.stages hE m comm
  have hi : IsIso f := by
    apply isoOfLevels
    intro n
    obtain ⟨r,hr⟩ : ∃ r, n = 2*r ∨ n = 2*r+1 := ⟨n/2,by omega⟩
    rcases hr with rfl|rfl
    · exact homeoCongr (M.stages r).1 (hE r).1 (hf r).1 ⟨e r,fun _ => rfl⟩
    · exact homeoCongr (M.stages r).2.1 (hE r).2.1 (hf r).2
        ⟨suspCongr (X := level P A r) (Y := A.level r) (e r) rfl,fun _ => rfl⟩
  exact ⟨⟨d,formula⟩,E,hE,⟨asIso f⟩,f,hi,fun r => (hf r).1⟩

def AtPoint (B : BU) {r N : ℕ} (a : Frame ℂ r N) :=
  B.pt = B.tower.inc r (extendPlane le_top (spanMap a))

theorem frameZero (B : BU) : AtPoint B (ThomRing.first ℂ 0) := by
  apply congrArg (B.tower.inc 0)
  apply (Plane.mk.injEq ..).mpr
  obtain ⟨a,ha⟩ := B.zero.represented
  rw [← ha]
  change LinearMap.range a.eval = LinearMap.range (ThomRing.first ℂ 0).eval
  congr 1
  exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero,map_zero]

theorem frameAtPoint (B : BU) (r : ℕ) : ∃ a : Frame ℂ r r, AtPoint B a := by
  induction r with
  | zero => exact ⟨_,frameZero B⟩
  | succ r ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨addFrame a,Eq.trans ha (BottSpace.fixedLine B _ _ (addFrame_spec a)).symm⟩

theorem fixedFiber {N : ℕ} {a : Frame ℂ r N} (ha : AtPoint B a)
    (A : Utower) (y : A.level r) (hy : Supports (point B) A r () y) (h : y ≠ A.pt r) :
    ∃ v, y = A.rep a v := by
  obtain ⟨M,b,w,hb,rfl⟩ := hy.resolve_left h
  have e := (B.tower.emb r).injective (Eq.trans (Eq.symm ha) hb)
  have eq : LinearMap.range a.eval = LinearMap.range b.eval := congrArg Plane.space e
  obtain ⟨v,hv⟩ := (show b.eval w ∈ LinearMap.range a.eval from eq.symm ▸
    (show b.eval w ∈ LinearMap.range b.eval from ⟨w,rfl⟩))
  refine ⟨v,?_⟩
  rw [← ThomRing.extend_rep A (Nat.le_add_right M N) b w,
    ← ThomRing.extend_rep A (Nat.le_add_left N M) a v]
  exact ThomRing.equalComplex eq.symm hv.symm

theorem pointChart {N : ℕ} {a : Frame ℂ r N} (ha : AtPoint B a) (A : Utower) :
    ∃ e : OnePoint (Std ℂ r) ≃ₜ level (point B) A r,
      e ∞ = (level (point B) A r).point ∧
      ∀ v, vector (point B) A r (e (OnePoint.some v)) = A.rep a v := by
  let P := point B
  have inj := vector_injective P (fun _ _ _ => Subsingleton.elim ..) A r
  let := (A.U r).cw
  have ht : T2Space (A.level r) := inferInstanceAs (T2Space (A.U r).space)
  have : T2Space (level P A r) :=
    T2Space.of_injective_continuous inj (vector P A r).hom.continuous
  let := A.haus r N
  let : T2Space (Utotal r N) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (Utotal r N) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let : CompactSpace (Frame ℂ r N) := frameCompact
  let : T2Space (Frame ℂ r N) := frameHausdorff
  let v : OnePoint (Std ℂ r) → A.level r := fun y =>
    (A.U r).inc N (OnePoint.map (fun z => evaluate (a,z)) y)
  have cv : Continuous v := ((A.U r).emb N).continuous.comp
    ((properFamily _ (properEvaluation (Models.standard ℂ r N) inferInstance)).comp
      (continuous_const.prodMk continuous_id))
  have supp (y) : Supports P A r () (v y) := by
    induction y using OnePoint.rec with
    | infty => exact .inl (A.basedInc r N)
    | coe x => exact .inr ⟨_,a,x,ha,rfl⟩
  let l : OnePoint (Std ℂ r) → Raw P A r := fun y => .inl ⟨((),v y),supp y⟩
  have cl : Continuous l := continuous_inl.comp ((continuous_const.prodMk cv).subtype_mk supp)
  have ck : Continuous (inK ∘ l) :=
    continuous_to_kification (K := CompHaus.of (OnePoint (Std ℂ r))) ⟨l,cl⟩
  let f := q P A r ∘ inK ∘ l
  have cf : Continuous f := (show Continuous (q P A r) from continuous_quot_mk).comp ck
  have ep : f ∞ = (level P A r).point :=
    q_pt (z := l ∞) (A.basedInc r N)
  have fi : Function.Injective f := by
    intro y z e
    have h : v y = v z := congrArg (vector P A r) e
    have w := ((A.U r).emb N).injective h
    induction y using OnePoint.rec <;> induction z using OnePoint.rec
    · rfl
    · exact (OnePoint.coe_ne_infty _ w.symm).elim
    · exact (OnePoint.coe_ne_infty _ w).elim
    · exact congrArg OnePoint.some (a.inj (congrArg
        (fun t : Utotal r N => t.vector.val) (OnePoint.coe_injective w)))
  have fs : Function.Surjective f := by
    intro x
    rcases levelCases x with rfl|⟨⟨⟩,y,h,rfl⟩
    · exact ⟨_,ep⟩
    by_cases e : y = A.pt r
    · exact ⟨∞,inj ((A.basedInc r N).trans e.symm)⟩
    obtain ⟨z,ez⟩ := fixedFiber ha A y h e
    exact ⟨OnePoint.some z,inj ez.symm⟩
  exact ⟨(Equiv.ofBijective f ⟨fi,fs⟩).toHomeomorphOfContinuousClosed cf cf.isClosedMap,
    ep,fun _ => rfl⟩

theorem pointStep (B : BU) (A : Utower) (M : RankModel (point B) A) (r : ℕ) :
    viaHomeo (M.d r) := by
  let P := point B
  let X := level P A r
  let Y := level P A (r+1)
  obtain ⟨a,ha⟩ := frameAtPoint B r
  obtain ⟨b,hb,eq⟩ := M.line r r a
  have hpt : AtPoint B b := Eq.trans ha (BottSpace.fixedLine B _ _ hb).symm
  obtain ⟨e,ep,ev⟩ := pointChart ha A
  obtain ⟨f,fp,fv⟩ := pointChart hpt A
  obtain ⟨w,wp,wv⟩ := complexLineFormula (Std ℂ r)
  let g := suspCongr (X := compactify (Std ℂ r)) (Y := X) e ep
  have gp : g (suspension (compactify (Std ℂ r))).point = (suspension X).point :=
    (suspMap (⟨⟨e,e.continuous⟩,ep⟩ : BasedMap (compactify (Std ℂ r)) X)).point_eq
  let k := suspCongr (X := suspension (compactify (Std ℂ r))) (Y := suspension X) g gp
  let c := (Fin.consEquivL ℂ (fun _ : Fin (r+1) => ℂ)).toHomeomorph.onePointCongr
  refine ⟨k.symm.trans ((w.trans c).trans f),?_⟩
  intro x
  obtain ⟨z,rfl⟩ := k.surjective x
  change f (c (w (k.symm (k z)))) = M.d r (k z)
  rw [k.symm_apply_apply]
  rcases splitSusp _ z with rfl|⟨t,y,ht,ht',hy,rfl⟩
  · have kp : k (suspension (suspension (compactify (Std ℂ r)))).point =
        (suspension (suspension X)).point :=
      (suspMap (⟨⟨g,g.continuous⟩,gp⟩ :
        BasedMap (suspension (compactify (Std ℂ r))) (suspension X))).point_eq
    rw [wp,kp]
    exact fp.trans (M.d r).point_eq.symm
  rcases splitSusp _ y with h|⟨u,y,hu,hu',hz,rfl⟩
  · exact (hy h).elim
  obtain ⟨v,rfl⟩ : ∃ v : Std ℂ r, y = OnePoint.some v := by
    change OnePoint (Std ℂ r) at y
    induction y using OnePoint.rec with
    | infty => exact (hz rfl).elim
    | coe v => exact ⟨v,rfl⟩
  rw [wv _ _ ht ht' hu hu']
  have h : Supports P A r () (A.rep a v) := .inr ⟨_,a,v,ha,rfl⟩
  have inj (n) := vector_injective P (fun _ _ _ => Subsingleton.elim ..) A n
  have e' : e (OnePoint.some v) = mk P A r () (A.rep a v) h := inj r (ev v)
  obtain ⟨_,d⟩ := eq () ha t u ht ht' hu hu' v h
  change f (OnePoint.some (Fin.cons (⟨chart t,chart u⟩ : ℂ) v)) =
    M.d r (suspMk _ t (suspMk _ u (e (OnePoint.some v))))
  rw [e',d]
  exact inj _ (fv _)

open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs

theorem invertibleOfHomeo {U V : BasedSpace.{0}} {f : BasedMap U V}
    (hf : viaHomeo f) : Triangles.invertible f := by
  obtain ⟨e,h⟩ := hf
  have p := (h U.point).trans f.point_eq
  exact ⟨⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr p.symm⟩,
    fun x => (congrArg e.symm (h x).symm).trans (e.symm_apply_apply x),
    fun x => (h (e.symm x)).symm.trans (e.apply_symm_apply x)⟩

theorem pointFree (B : BU) (A : Utower) (M : RankModel (point B) A) (n : ℕ) :
    Triangles.invertible (M.E.obj.structureMap n) := by
  apply invertibleOfHomeo
  obtain ⟨r,hr⟩ : ∃ r, n = 2*r ∨ n = 2*r+1 := ⟨n/2,by omega⟩
  rcases hr with rfl|rfl
  · exact homeoCongr (congrArg suspension (M.stages r).1) (M.stages r).2.1
      (M.stages r).2.2.1 ⟨Homeomorph.refl _,fun _ => rfl⟩
  · have w : 2*r+1+1 = 2*(r+1) := by omega
    exact homeoCongr (congrArg suspension (M.stages r).2.1)
      ((congrArg M.E.obj.stage w).trans (M.stages _).1) (M.stages r).2.2.2 (pointStep B A M r)

def twoPoints : ULift.{0} Bool ≃ₜ OnePoint (Std ℂ 0) := by
  let f : ULift.{0} Bool → OnePoint (Std ℂ 0) := fun b =>
    if b.down then OnePoint.some 0 else ∞
  have h : Function.Bijective f := by
    constructor
    · rintro ⟨_|_⟩ ⟨_|_⟩ <;> simp [f]
    · intro x
      induction x using OnePoint.rec with
      | infty => exact ⟨⟨false⟩,rfl⟩
      | coe x => exact ⟨⟨true⟩,congrArg OnePoint.some (Subsingleton.elim _ _)⟩
  have c : Continuous f := continuous_of_discreteTopology
  exact (Equiv.ofBijective f h).toHomeomorphOfContinuousClosed c c.isClosedMap

theorem sphere (M : Realization B) : ∃ S : ConvenientSpectrum.{0},
    S.obj = sphereSpectrum ∧ Nonempty (M.T (point B) ≅ L.obj S) := by
  let R := M.obj (point B)
  let U := based (ULift.{0} Bool) (ULift.up false)
  have zero : ∃ a : BasedMap U (R.E.obj.stage 0), viaHomeo a := by
    rw [show R.E.obj.stage 0 = level (point B) M.A 0 from (R.stages 0).1]
    obtain ⟨e,ep,_⟩ := pointChart (frameZero B) M.A
    let z := twoPoints.trans e
    exact ⟨⟨⟨z,z.continuous⟩,ep⟩,z,fun _ => rfl⟩
  obtain ⟨a,ha⟩ := zero
  have h := Triangles.free_iso (E := R.E.obj) a (invertibleOfHomeo ha) (pointFree B M.A R)
  let e := Triangles.liftIso (A := Triangles.sphereSeq.{0}) (B := R.E)
    (suspensionSpectrumExtension a) h
  exact ⟨Triangles.sphereSeq,rfl,⟨L.mapIso e.symm⟩⟩


open private piMap_eq_of_basedHomotopy from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

theorem evenPi {E F : ConvenientSpectrum.{0}} {f g : E ⟶ F}
    (h : ∀ r, (f.hom.level (2*r)).hom.HomotopicRel (g.hom.level (2*r)).hom
      {(E.obj.stage (2*r)).point}) (j : ℤ) :
    stablePiMap f.hom j = stablePiMap g.hom j := by
  have hc (n : ℕ) (hn : Even (tailStart j + n)) :
      (stablePiNatTrans f.hom j).app n = (stablePiNatTrans g.hom j).app n := by
    obtain ⟨r,hr⟩ := hn
    have he : (f.hom.level (tailStart j + n)).hom.HomotopicRel
        (g.hom.level (tailStart j + n)).hom {(E.obj.stage (tailStart j + n)).point} := by
      rw [show tailStart j + n = 2*r by omega]
      exact h r
    change AddCommGrpCat.ofHom (piMap (f.hom.level (tailStart j + n)) (excessDegree j + n)).toAdditive =
      AddCommGrpCat.ofHom (piMap (g.hom.level (tailStart j + n)) (excessDegree j + n)).toAdditive
    rw [piMap_eq_of_basedHomotopy he.some]
  unfold stablePiMap
  apply colimit.hom_ext
  intro n
  let k := (evenIndex j).obj n
  have le : n ≤ k := by simp only [k,evenIndex]; omega
  rw [← colimit.w (stablePiDiagram E.obj j) (homOfLE le), Category.assoc,
    Category.assoc, ι_colimMap, ι_colimMap, hc k ((evenComparisonTheorem E j).1 n)]

theorem homCongr {U V U' V' : BasedSpace.{0}} {f g : BasedMap U V} {f' g' : BasedMap U' V'}
    (a : U = U') (b : V = V') (e : HEq f f') (l : HEq g g')
    (h : f'.hom.HomotopicRel g'.hom {U'.point}) :
    f.hom.HomotopicRel g.hom {U.point} := by
  subst U' V'
  cases e
  cases l
  exact h

theorem overPi (M : Realization B) {u v : Over P Q}
    (H : u.g.Homotopy v.g) (o : ∀ t x, Q.f (H (t,x)) = P.f x) (j : ℤ) :
    stablePiMap (M.map u).hom j = stablePiMap (M.map v).hom j := by
  apply evenPi
  intro r
  obtain ⟨f,hf,_,af⟩ := M.formula u r
  obtain ⟨g,hg,_,ag⟩ := M.formula v r
  apply homCongr ((M.obj P).stages r).1 ((M.obj Q).stages r).1 hf hg
  obtain ⟨m,pt,eq⟩ := liftLevel (P := P) (Q := Q) (A := M.A) (r := r) (s := r)
    H.toContinuousMap .snd (fun _ => rfl) (by
      intro t x y h
      change Supports Q M.A r (H (t,x)) y
      unfold Supports at *
      rw [o]
      exact h)
  have endpt (t : I) (w : Over P Q) (a : BasedMap (level P M.A r) (level Q M.A r))
      (ha : Acts w a) (hw : ∀ x, H (t,x) = w.g x) (z) : m (t,z) = a z := by
    rcases levelCases z with rfl|⟨x,y,h,rfl⟩
    · exact (pt t).trans a.point_eq.symm
    obtain ⟨k,e⟩ := ha x y h
    rw [eq,e]
    exact congrArg (q _ _ _) (congrArg inK (congrArg Sum.inl
      (Subtype.ext (Prod.ext (hw x) rfl))))
  refine ⟨⟨⟨m,endpt 0 u f af H.map_zero_left,endpt 1 v g ag H.map_one_left⟩,?_⟩⟩
  rintro t _ rfl
  exact (pt t).trans f.point_eq.symm

theorem overExt {u v : Over P Q} (h : ∀ x, u.g x = v.g x) : u = v := by
  cases u
  cases v
  congr
  exact ContinuousMap.ext h

theorem overHomotopy (M : Realization B) {u v : Over P Q}
    (H : u.g.Homotopy v.g) (o : ∀ t x, Q.f (H (t,x)) = P.f x) :
    M.arrow u = M.arrow v := by
  let C₀ : Base B := ⟨I × P.X,P.f.comp .snd⟩
  let s (t : I) : Over P C₀ := ⟨sectionAt _ t,fun _ => rfl⟩
  let p : Over C₀ P := ⟨.snd,fun _ => rfl⟩
  let a : Over C₀ Q := ⟨H.toContinuousMap,fun z => o z.1 z.2⟩
  have l (t) : M.map (s t) ≫ M.map p = 𝟙 _ := by
    rw [← M.compose,show (s t).thenMap p = Over.id P from overExt (fun _ => rfl), M.identity]
  have r : convenientStableEquivalence (M.map p ≫ M.map (s 0)) := by
    rw [← M.compose]
    let h : (Over.id C₀).g.Homotopy (p.thenMap (s 0)).g :=
      ⟨⟨fun z => (unitInterval.symm z.1 * z.2.1,z.2.2),(unitInterval.continuous_symm.comp continuous_fst |>.mul continuous_snd.fst).prodMk continuous_snd.snd⟩,
        fun z => by simp [Over.id],fun z => by simp [Over.thenMap,p,s,sectionAt]; rfl⟩
    intro j
    rw [← overPi M h (fun _ _ => rfl), M.identity]
    exact (stablePiFunctor j).map_isIso (𝟙 _)
  have h : IsIso (L.map (M.map p ≫ M.map (s 0))) := convenientStableEquivalence.Q_inverts _ r
  have hs : L.map (M.map (s 0)) = L.map (M.map (s 1)) := by
    apply (cancel_mono (L.map (M.map p ≫ M.map (s 0)))).mp
    rw [← L.map_comp,← L.map_comp,← Category.assoc,← Category.assoc,l,l]
  have e : (s 0).thenMap a = u := overExt H.map_zero_left
  have e' : (s 1).thenMap a = v := overExt H.map_one_left
  unfold Realization.arrow
  rw [← e,← e',M.compose,M.compose,L.map_comp,L.map_comp,hs]

theorem overEquivalence (M : Realization B) (u : Over P Q) (v : Over Q P)
    (h : (u.thenMap v).g.Homotopy (.id _)) (k : (v.thenMap u).g.Homotopy (.id _))
    (hp : ∀ t x, P.f (h (t,x)) = P.f x) (hq : ∀ t y, Q.f (k (t,y)) = Q.f y) :
    IsIso (M.arrow u) := by
  have a := overHomotopy M (u := u.thenMap v) (v := .id P) h hp
  have b := overHomotopy M (u := v.thenMap u) (v := .id Q) k hq
  unfold Realization.arrow at a b
  rw [M.compose,M.identity,L.map_comp,L.map_id] at a
  rw [M.compose,M.identity,L.map_comp,L.map_id] at b
  exact ⟨⟨M.arrow v,a,b⟩⟩


def finiteInc (A : Utower) (r N : ℕ) :
    BasedMap (compactify (Utotal r N)) (A.level r) :=
  ⟨⟨(A.U r).inc N,((A.U r).emb N).continuous⟩,A.basedInc r N⟩

theorem lineUnique {r N : ℕ} {a : Frame ℂ r N} {b c : Frame ℂ (r+1) (N+1)}
    (h : addsLine a b) (k : addsLine a c) : b = c := by
  have e : b.eval = c.eval := by
    apply LinearMap.ext
    intro v
    funext n
    cases n with
    | zero => exact (h v).1.trans (k v).1.symm
    | succ n => exact ((h v).2 n).trans ((k v).2 n).symm
  cases b
  cases c
  congr

theorem doubleExt {Z : BasedSpace.{0}} {r N : ℕ}
    {f g : BasedMap (suspension (suspension (compactify (Utotal r N)))) Z}
    (h : ∀ t u : I, t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 →
      ∀ (a : Frame ℂ r N) v,
        let x := suspMk _ t (suspMk (compactify (Utotal r N)) u (OnePoint.some (evaluate (a,v))))
        f x = g x) : f = g := by
  apply BasedMap.ext
  intro x
  rcases splitSusp _ x with rfl|⟨t,y,ht,ht',hy,rfl⟩
  · exact f.point_eq.trans g.point_eq.symm
  rcases splitSusp _ y with e|⟨u,z,hu,hu',hz,rfl⟩
  · exact (hy e).elim
  change OnePoint (Utotal r N) at z
  induction z using OnePoint.rec with
  | infty => exact (hz rfl).elim
  | coe z =>
    obtain ⟨⟨a,v⟩,rfl⟩ := evaluationOnto r N z
    exact h t u ht ht' hu hu' a v

/-- On any finite ambient stage, the two actual double-suspension arrows
are based homotopic. No choice of homotopies across stages is asserted. -/
theorem compareFinite (D : Line A) (R : ThomRingSpec.Ring A)
    (r N : ℕ) (d : BasedMap (suspension (suspension (A.level r))) (A.level (r+1)))
    (hd : ∀ t u : I, t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
      d (suspMk _ t (suspMk _ u x)) = ThomRingSpec.shift R r ⟨chart t,chart u⟩ x) :
    let j := suspMap (suspMap (finiteInc A r N))
    (d.comp j).hom.HomotopicRel ((D.d r).comp j).hom
      {(suspension (suspension (compactify (Utotal r N)))).point} := by
  intro j
  let := A.haus r N
  let : T2Space (Utotal r N) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (Utotal r N) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let X := compactify (Utotal r N)
  obtain ⟨p,hp,ep⟩ := complexLineFormula (Utotal r N)
  obtain ⟨q,hq,eq⟩ := exteriorOfHausdorff ℂ (Utotal r N)
  let l : BasedMap (suspension (suspension X)) (smash (compactify ℂ) X) :=
    ⟨⟨q.symm ∘ p,q.symm.continuous.comp p.continuous⟩,q.symm_apply_eq.mpr (hp.trans hq.symm)⟩
  have el (t u : I) (ht : t ≠ 0) (ht' : t ≠ 1) (hu : u ≠ 0) (hu' : u ≠ 1)
      (z : Utotal r N) : l (suspMk _ t (suspMk X u (OnePoint.some z))) =
      pairClass (X := compactify ℂ) (Y := X) (OnePoint.some ⟨chart t,chart u⟩) (OnePoint.some z) :=
    q.symm_apply_eq.mpr ((ep _ _ ht ht' hu hu' z).trans (eq _ _).symm)
  obtain ⟨f,g,h,w⟩ := ThomRing.compareShift R (uBlocks A)
    (properEvaluation (Models.standard ℂ 1 1) (A.haus 1 1)) r N
  have e : d.comp j = f.comp l := by
    apply doubleExt
    intro t u ht ht' hu hu' a v x
    change d (suspMk _ t (suspMk _ u (A.rep a v))) =
      f (l (suspMk _ t (suspMk X u (OnePoint.some (evaluate (a,v))))))
    rw [hd _ _ ht ht' hu hu',el _ _ ht ht' hu hu']
    exact ((w a).choose_spec.2 v _).1.symm
  have e' : (D.d r).comp j = g.comp l := by
    apply doubleExt
    intro t u ht ht' hu hu' a v x
    change D.d r (suspMk _ t (suspMk _ u (A.rep a v))) =
      g (l (suspMk _ t (suspMk X u (OnePoint.some (evaluate (a,v))))))
    obtain ⟨b,hb,k⟩ := D.formula r N a
    obtain ⟨c,hc,k'⟩ := w a
    rw [lineUnique hb hc] at k
    rw [k _ _ ht ht' hu hu',el _ _ ht ht' hu hu']
    exact (k' v _).2.symm
  rw [e,e']
  exact ThomRing.pre (f := f) (g := g) h l

end IndexGeometry.TOP05.ThomFunctor
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointTopology.Bundles JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open Topology TopologicalSpace Set
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.ThomFunctor.Ambient
open ThomLevels
variable {A : Utower} {r N M T : ℕ}

/-- Zero extension along an ambient coordinate embedding. -/
structure Moves (i : ℕ ↪ ℕ) (x y : ℕ → ℂ) : Prop where
  atIndex : ∀ n, y (i n) = x n
  supported : ∀ n, y n ≠ 0 → ∃ k, i k = n

variable {i j : ℕ ↪ ℕ} {x y z : ℕ → ℂ}

theorem Moves.unique (h : Moves i x y) (k : Moves i x z) : y = z := by
  funext n
  by_cases e : ∃ a, i a = n
  · obtain ⟨a,rfl⟩ := e
    exact (h.atIndex a).trans (k.atIndex a).symm
  · exact (not_ne_iff.mp (mt (h.supported n) e)).trans
      (not_ne_iff.mp (mt (k.supported n) e)).symm

theorem Moves.compose (h : Moves i x y) (k : Moves j y z) : Moves (i.trans j) x z := by
  refine ⟨fun n => (k.atIndex _).trans (h.atIndex n),?_⟩
  intro n hn
  obtain ⟨b,rfl⟩ := k.supported n hn
  obtain ⟨a,rfl⟩ := h.supported b ((k.atIndex _).symm ▸ hn)
  exact ⟨a,rfl⟩

theorem Moves.change (h : Moves i x y) (e : ∀ n, x n ≠ 0 → i n = j n) : Moves j x y := by
  have read (n) (hn : y n ≠ 0) : ∃ k, j k = n ∧ x k = y n := by
    obtain ⟨k,rfl⟩ := h.supported n hn
    have hk : x k ≠ 0 := by rwa [← h.atIndex]
    exact ⟨k,(e k hk).symm,(h.atIndex _).symm⟩
  refine ⟨?_,fun n hn => (read n hn).imp fun _ hk => hk.1⟩
  intro n
  by_cases hn : x n = 0
  · by_cases hy : y (j n) = 0
    · exact hy.trans hn.symm
    obtain ⟨k,hk,hx⟩ := read _ hy
    exact hx.symm.trans (congrArg x (j.injective hk))
  · rw [← e _ hn,h.atIndex]

theorem movesFinite (i : ℕ ↪ ℕ) (u : Fin N ↪ Fin M)
    (hu : ∀ k, i k.val = (u k).val)
    (hx : ∀ n, N ≤ n → x n = 0) (hy : ∀ n, M ≤ n → y n = 0)
    (h : ∀ k : Fin M, y k.val = Function.extend u (fun t => x t.val) 0 k) :
    Moves i x y := by
  have supp (n : ℕ) (hn : y n ≠ 0) : ∃ k : Fin N, i k.val = n := by
    have lt : n < M := lt_of_not_ge fun e => hn (hy _ e)
    by_cases e : ∃ k, u k = ⟨n,lt⟩
    · obtain ⟨k,hk⟩ := e
      exact ⟨k,(hu _).trans (congrArg Fin.val hk)⟩
    · exact (hn ((h ⟨n,lt⟩).trans (Function.extend_apply' _ _ _ e))).elim
  refine ⟨?_,fun n hn => (supp n hn).elim fun k hk => ⟨_,hk⟩⟩
  intro n
  by_cases hn : n < N
  · let k : Fin N := ⟨n,hn⟩
    exact (congrArg y (hu k)).trans ((h _).trans (u.injective.extend_apply _ _ _))
  rw [hx n (not_lt.mp hn)]
  by_contra bad
  obtain ⟨k,hk⟩ := supp _ bad
  exact hn (i.injective hk ▸ k.isLt)

theorem extendIndices (u : Fin N ↪ Fin M) :
    ∃ i : ℕ ↪ ℕ, ∀ k, i k.val = (u k).val := by
  let f (n : ℕ) := if h : n < N then (u ⟨n,h⟩).val else M+n
  have hf : Function.Injective f := by
    intro n m e
    unfold f at e
    split at e <;> split at e
    · exact congrArg Fin.val (u.injective (Fin.ext e))
    all_goals omega
  exact ⟨⟨f,hf⟩,fun k => dite_eq_left k.isLt⟩

theorem restrictIndices (i : ℕ ↪ ℕ) (N : ℕ) :
    ∃ (M : ℕ) (u : Fin N ↪ Fin M), ∀ k, i k.val = (u k).val := by
  obtain ⟨b,hb⟩ := (finite_range (fun k : Fin N => i k.val)).bddAbove
  exact ⟨b+1,⟨fun k => ⟨i k.val,Nat.lt_succ_of_le (hb (mem_range_self k))⟩,
    fun a b h => Fin.ext (i.injective (congrArg Fin.val h))⟩,fun _ => rfl⟩

def Carries (i : ℕ ↪ ℕ) (a : Frame ℂ r N) (b : Frame ℂ r M) :=
  ∀ v, Moves i (a.eval v) (b.eval v)

theorem carries_eq {a : Frame ℂ r N} {b : Frame ℂ r M} {c : Frame ℂ r T}
    (h : Carries i a b) (k : Carries i a c) (A : Utower) (v) :
    A.rep b v = A.rep c v :=
  ThomRing.same_rep A (fun w => congrFun ((h w).unique (k w))) v

theorem carries_respects {a : Frame ℂ r N} {b : Frame ℂ r M} {c : Frame ℂ r T}
    {L : ℕ} {d : Frame ℂ r L} (h : Carries i a b) (k : Carries i c d)
    {v w} (e : A.rep a v = A.rep c w) : A.rep b v = A.rep d w := by
  have he := ThomRing.common A e
  have eq : LinearMap.range a.eval = LinearMap.range c.eval :=
    congrArg (fun t => t.base.space) he
  have hv : a.eval v = c.eval w := congrArg (fun t => t.vector.val) he
  have hd : LinearMap.range b.eval = LinearMap.range d.eval := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨q,hq⟩ := (show a.eval p ∈ LinearMap.range c.eval from eq ▸
        (show a.eval p ∈ LinearMap.range a.eval from ⟨p,rfl⟩))
      exact ⟨q,(k q).unique (hq.symm ▸ h p)⟩
    · rintro ⟨p,rfl⟩
      obtain ⟨q,hq⟩ := (show c.eval p ∈ LinearMap.range a.eval from eq.symm ▸
        (show c.eval p ∈ LinearMap.range c.eval from ⟨p,rfl⟩))
      exact ⟨q,(h q).unique (hq.symm ▸ k p)⟩
  rw [← ThomRing.extend_rep A (Nat.le_add_right M L) b v,
      ← ThomRing.extend_rep A (Nat.le_add_left L M) d w]
  exact ThomRing.equalComplex hd ((h v).unique (hv.symm ▸ k w))

theorem appendEmpty (v : Std ℂ r) :
    Fin.append v (0 : Std ℂ 0) = v := by
  funext j
  exact Fin.append_left v (0 : Std ℂ 0) j

theorem carryEmpty {a : Frame ℂ r N} {b : Frame ℂ r M} {u : Fin (N+0) ↪ Fin M}
    (hu : ∀ k, i k.val = (u k).val) (h : joined u a (ThomRing.first ℂ 0) b) :
    Carries i a b := by
  intro v
  apply movesFinite i u hu (fun _ => ThomRing.outside a v) (fun _ => ThomRing.outside b v)
  intro k
  have e := h v 0 k
  have w : (fun j : Fin 0 => (ThomRing.first ℂ 0).eval 0 j.val) = (0 : Std ℂ 0) :=
    Subsingleton.elim ..
  rw [appendEmpty,w,appendEmpty] at e
  exact e

open private continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

def insertRight (X Y : BasedSpace.{0}) [CompactSpace X] [T2Space X] (y : Y) :
    BasedMap X (smash X Y) := by
  have h : Continuous (Y := Spaces.product X Y) (fun x : X => (x,y)) :=
    continuous_to_kification (K := CompHaus.of X) ⟨_,continuous_id.prodMk continuous_const⟩
  let k : Spaces.product X Y → smash X Y := fun z => pairClass (X := X) (Y := Y) z.1 z.2
  have hk : Continuous k := @continuous_quot_mk (X × Y) (compactlyGenerated.{0} _) _
  exact ⟨⟨_,hk.comp h⟩,Quot.sound ⟨Or.inl rfl,Or.inl rfl⟩⟩

theorem finiteMove (A : Utower) (i : ℕ ↪ ℕ) (r N : ℕ) :
    ∃ f : BasedMap (compactify (Utotal r N)) (A.level r),
      f.hom.HomotopicRel (finiteInc A r N).hom {∞} ∧
      ∀ a : Frame ℂ r N, ∃ (M : ℕ) (b : Frame ℂ r M), Carries i a b ∧
        ∀ v, f (OnePoint.some (evaluate (a,v))) = A.rep b v := by
  let := A.compact r N
  let := A.haus r N
  let X := compactify (Utotal r N)
  let Y := compactify (Utotal 0 0)
  let a₀ := ThomRing.first ℂ 0
  let : CompactSpace X := A.compact r N
  let : T2Space X := A.haus r N
  let t : BasedMap X (smash X Y) := insertRight X Y
    (OnePoint.some (evaluate (a₀,0)))
  obtain ⟨p,hp,h⟩ := uBlocks A r 0 N 0
  obtain ⟨M,u,hu⟩ := restrictIndices i N
  let e := Function.Embedding.refl (Fin N)
  have id : (p N e).comp t = finiteInc A r N := by
    apply BasedMap.ext
    intro z
    change OnePoint (Utotal r N) at z
    induction z using OnePoint.rec with
    | infty => exact ((p N e).comp t).point_eq.trans (finiteInc A r N).point_eq.symm
    | coe z =>
      obtain ⟨⟨a,v⟩,rfl⟩ := evaluationOnto r N z
      obtain ⟨b,hb,eq⟩ := hp N e a a₀
      have c := carryEmpty (i := Function.Embedding.refl ℕ) (fun _ => rfl) hb
      have k : Carries (Function.Embedding.refl ℕ) a a :=
        fun _ => ⟨fun _ => rfl, fun n _ => ⟨n,rfl⟩⟩
      have w := eq v 0
      rw [appendEmpty] at w
      exact w.trans (carries_eq c k A v)
  refine ⟨(p M u).comp t,?_,?_⟩
  · rw [← id]
    exact ThomRing.pre (f := p M u) (g := p N e) (h M N u e) t
  · intro a
    obtain ⟨b,hb,eq⟩ := hp M u a a₀
    refine ⟨M,b,carryEmpty hu hb,fun v => ?_⟩
    have w := eq v 0
    rw [appendEmpty] at w
    exact w

structure Relabel (A : Utower) (r : ℕ) (i : ℕ ↪ ℕ) where
  f : BasedMap (A.level r) (A.level r)
  rep : ∀ {N M} {a : Frame ℂ r N} {b : Frame ℂ r M}, Carries i a b →
    ∀ v, f (A.rep a v) = A.rep b v
  compact : ∀ N, (f.comp (finiteInc A r N)).hom.HomotopicRel (finiteInc A r N).hom {∞}

theorem relabel (A : Utower) (r : ℕ) (i : ℕ ↪ ℕ) : Nonempty (Relabel A r i) := by
  choose F hom rep using finiteMove A i r
  have ex (x : A.level r) : ∃ y : A.level r, (x = A.pt r → y = A.pt r) ∧
      ∀ (N M : ℕ) (a : Frame ℂ r N) (b : Frame ℂ r M), Carries i a b →
        ∀ v, x = A.rep a v → y = A.rep b v := by
    rcases ThomRing.level_cases A evaluationOnto x with hx|⟨N,a,v,rfl⟩
    · exact ⟨_,fun _ => rfl,fun _ _ a _ _ v h =>
        (ThomRing.rep_ne A a v (h.symm.trans hx)).elim⟩
    obtain ⟨M,b,hb,_⟩ := rep N a
    exact ⟨A.rep b v,fun h => (ThomRing.rep_ne A a v h).elim,
      fun _ _ _ _ hc _ h => carries_respects hb hc h⟩
  choose f pt hf using ex
  have eq (N) : f ∘ (A.U r).inc N = (F N).hom := by
    funext z
    induction z using OnePoint.rec with
    | infty => exact (pt _ (A.basedInc r N)).trans (F N).point_eq.symm
    | coe z =>
      obtain ⟨⟨a,v⟩,rfl⟩ := evaluationOnto r N z
      obtain ⟨M,b,hb,e⟩ := rep N a
      exact (hf _ N M a b hb v rfl).trans (e v).symm
  have cf : Continuous f := by
    apply continuous_iff_isClosed.mpr
    intro S hS
    apply ((A.U r).finalTopology _).mpr
    intro N
    change IsClosed ((f ∘ (A.U r).inc N) ⁻¹' S)
    rw [eq]
    exact hS.preimage (F N).hom.continuous
  let m : BasedMap (A.level r) (A.level r) := ⟨⟨f,cf⟩,pt _ rfl⟩
  refine ⟨⟨m,fun {_ _ _ _} h v => hf _ _ _ _ _ h v rfl,fun N => ?_⟩⟩
  rw [show m.comp (finiteInc A r N) = F N from BasedMap.ext (congrFun (eq N))]
  exact hom N

theorem carryShift {a : Frame ℂ r N} {b : Frame ℂ 1 1} {c : Frame ℂ (1+r) M}
    {d : Frame ℂ (r+1) M} {u : Fin (1+N) ↪ Fin M}
    (hu : ∀ k, i k.val = (u k).val) (h : joined u b a c)
    (hb : ∀ v (j : Fin 1), b.eval v j.val = v j)
    (hd : ∀ w, d.eval w = c.eval (w ∘ finCongr (Nat.add_comm 1 r))) :
    Carries i (addFrame a) d := by
  intro v
  apply movesFinite i u hu (fun n e => ThomRing.outside (addFrame a) v (by omega))
    (fun _ => ThomRing.outside d v)
  let z := fun _ : Fin 1 => v 0
  let w := fun k : Fin r => v k.succ
  have e : v ∘ finCongr (Nat.add_comm 1 r) = Fin.append z w := by
    funext k
    cases k using Fin.addCases with
    | left l =>
      rw [Fin.append_left]
      fin_cases l
      rfl
    | right l =>
      rw [Fin.append_right,Function.comp_apply]
      exact congrArg v (Fin.ext (by simp))
  have e' : (fun k : Fin (1+N) => (addFrame a).eval v k.val) =
      Fin.append (fun j : Fin 1 => b.eval z j.val) (fun j : Fin N => a.eval w j.val) := by
    funext k
    cases k using Fin.addCases with
    | left l =>
      rw [Fin.append_left,hb]
      fin_cases l
      rfl
    | right l =>
      rw [Fin.append_right,Fin.val_natAdd,Nat.add_comm 1 l.val]
      rfl
  intro k
  rw [hd,e,e']
  exact h z w k

def Fits (R : ThomRingSpec.Ring A) (r N : ℕ) (i : ℕ ↪ ℕ) :=
  ∀ a : Frame ℂ r N, ∃ (M : ℕ) (b : Frame ℂ (r+1) M), Carries i (addFrame a) b ∧
    ∀ z v, ThomRingSpec.shift R r z (A.rep a v) = A.rep b (Fin.cons z v)

theorem fits (R : ThomRingSpec.Ring A) (r N : ℕ) : ∃ i, Fits R r N i := by
  obtain ⟨M,u,hu⟩ := R.product 1 r 1 N
  obtain ⟨i,hi⟩ := extendIndices u
  obtain ⟨e,he,hη⟩ := R.standard 1
  refine ⟨i,fun a => ?_⟩
  obtain ⟨c,hc,ec⟩ := hu e a
  obtain ⟨b,hb,eb⟩ := ThomRing.act_frame R (Nat.add_comm 1 r) c
  refine ⟨M,b,carryShift hi hc he hb,fun z v => ?_⟩
  rw [ThomRingSpec.shift,hη,ec,eb,ThomRing.cons_append]

theorem fitsUp {R : ThomRingSpec.Ring A} (h : Fits R r M i) (le : N ≤ M) :
    Fits R r N i := by
  intro a
  obtain ⟨L,b,hb,e⟩ := h (extend (WithTop.coe_le_coe.mpr le) a)
  refine ⟨L,b,hb,fun z v => ?_⟩
  rw [← ThomRing.extend_rep A le a v]
  exact e _ _

theorem probe (r n : ℕ) :
    ∃ (N : ℕ) (a : Frame ℂ (r+1) N) (v : Std ℂ (r+1)),
      a.eval v n = 1 ∧ ∀ k, a.eval v k ≠ 0 → k = n := by
  let N := n+(r+1)
  let u : Fin (r+1) ↪ Fin N := ⟨fun k => Fin.natAdd n k,fun k l h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let a : Frame ℂ (r+1) N := coordinateFrame u
  let v : Std ℂ (r+1) := Pi.single (0 : Fin (r+1)) (1 : ℂ)
  have read (k : Fin N) : a.eval v k.val = Function.extend u v 0 k :=
    Models.zeroPad_fin (place u v) k
  have atU (k) : a.eval v (u k).val = v k :=
    (read _).trans (u.injective.extend_apply _ _ _)
  refine ⟨N,a,v,?_,?_⟩
  · exact (atU 0).trans (Pi.single_eq_same _ _)
  intro l hl
  have lt : l < N := lt_of_not_ge fun e => hl (ThomRing.outside a v e)
  by_cases e : ∃ k, u k = ⟨l,lt⟩
  · obtain ⟨k,hk⟩ := e
    have p : v k ≠ 0 := by rw [← atU,hk]; exact hl
    have hk0 : k = 0 := by
      by_contra hh
      exact p (Pi.single_eq_of_ne hh _)
    subst k
    exact (congrArg Fin.val hk).symm
  · exact (hl ((read ⟨l,lt⟩).trans (Function.extend_apply' _ _ _ e))).elim

theorem probeLine (r n : ℕ) :
    ∃ (N : ℕ) (a : Frame ℂ (r+1) N) (z : ℂ) (v : Std ℂ (r+1)),
      (addFrame a).eval (Fin.cons z v) n = 1 ∧
      ∀ k, (addFrame a).eval (Fin.cons z v) k ≠ 0 → k = n := by
  cases n with
  | zero =>
    refine ⟨_,ThomRing.first ℂ (r+1),1,0,?_,?_⟩
    · simp [(addFrame_spec _ _).1]
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      rw [(addFrame_spec _ _).2] at hk
      apply False.elim
      apply hk
      have e : (fun j : Fin (r+1) => (Fin.cons (1 : ℂ) (0 : Std ℂ (r+1)) : Std ℂ (r+1+1)) j.succ) = 0 := by
        ext; simp
      rw [e,map_zero]; rfl
  | succ n =>
    obtain ⟨N,a,v,hv,h⟩ := probe r n
    refine ⟨N,a,0,v,?_,?_⟩
    · simpa only [(addFrame_spec _ _).2,Fin.cons_succ] using hv
    intro k hk
    cases k with
    | zero => simp [(addFrame_spec _ _).1] at hk
    | succ k =>
      rw [(addFrame_spec _ _).2] at hk
      exact congrArg Nat.succ (h _ (by simpa only [Fin.cons_succ] using hk))

open Filter

theorem eventualPosition (R : ThomRingSpec.Ring A) (r n : ℕ)
    (u : ℕ → ℕ ↪ ℕ) (hu : ∀ N, Fits R (r+1) N (u N)) :
    ∃ b, ∀ᶠ N in atTop, u N n = b := by
  obtain ⟨N,a,z,v,hz,h⟩ := probeLine r n
  obtain ⟨M,b,hb,eb⟩ := hu N a
  refine ⟨u N n,?_⟩
  filter_upwards [eventually_ge_atTop N] with T hT
  obtain ⟨L,c,hc,ec⟩ := fitsUp (hu T) hT a
  have e : b.eval (Fin.cons z v) = c.eval (Fin.cons z v) :=
    congrArg (fun t => t.vector.val) (ThomRing.common A ((eb z v).symm.trans (ec z v)))
  have he := (hc (Fin.cons z v)).atIndex n
  rw [← e,hz] at he
  obtain ⟨k,hk⟩ := (hb (Fin.cons z v)).supported _ (he ▸ one_ne_zero)
  have hen : (addFrame a).eval (Fin.cons z v) k = 1 :=
    ((hb _).atIndex k).symm.trans ((congrArg _ hk).trans he)
  rw [h k (by rw [hen]; exact one_ne_zero)] at hk
  exact hk.symm

/-- All finite product placements stabilize coordinatewise. The rank zero
case sees no tail coordinates, so a single placement suffices. -/
theorem globalShift (R : ThomRingSpec.Ring A) (r : ℕ) : ∃ i, ∀ N, Fits R r N i := by
  cases r with
  | zero =>
    obtain ⟨i,hi⟩ := fits R 0 0
    let a := ThomRing.first ℂ 0
    obtain ⟨T,b,hb,eb⟩ := hi a
    refine ⟨i,fun N c => ?_⟩
    have h (v) : c.eval v = a.eval v := by rw [Subsingleton.elim v 0,map_zero,map_zero]
    refine ⟨T,b,?_,fun z v => ?_⟩
    · intro v
      have e : (addFrame c).eval v = (addFrame a).eval v := by
        funext k
        cases k with
        | zero => rfl
        | succ k => exact congrFun (h _) k
      rw [e]
      exact hb v
    · rw [ThomRing.same_rep A (a := c) (b := a) (fun v => congrFun (h v)) v]
      exact eb z v
  | succ r =>
    choose u hu using fits R (r+1)
    choose f hf using fun n => eventualPosition R r n u hu
    have inj : Function.Injective f := by
      intro n m e
      obtain ⟨N,a,b⟩ := ((hf n).and (hf m)).exists
      exact (u N).injective (a.trans (e.trans b.symm))
    refine ⟨⟨f,inj⟩,fun N a => ?_⟩
    have ev : ∀ᶠ T in atTop, ∀ k : Fin (N+1), u T k.val = f k.val :=
      eventually_all.mpr fun k => hf k.val
    obtain ⟨T,hT,eq⟩ := ((eventually_ge_atTop N).and ev).exists
    obtain ⟨M,b,hb,e⟩ := fitsUp (hu T) hT a
    refine ⟨M,b,fun v => (hb v).change ?_,e⟩
    intro n hn
    exact eq ⟨n,lt_of_not_ge fun h => hn (ThomRing.outside _ _ h)⟩

def keepFirst (i : ℕ ↪ ℕ) : ℕ ↪ ℕ where
  toFun
    | 0 => 0
    | n+1 => i n + 1
  inj' := by
    rintro (_|n) (_|m) h <;> simp [i.injective.eq_iff] at *
    assumption

theorem carryLine {a : Frame ℂ r N} {b : Frame ℂ r M} (h : Carries i a b) :
    Carries (keepFirst i) (addFrame a) (addFrame b) := by
  intro v
  let w := fun j : Fin r => v j.succ
  constructor
  · rintro (_|k)
    · rfl
    · exact (h w).atIndex k
  · rintro (_|k) hk
    · exact ⟨0,rfl⟩
    obtain ⟨n,rfl⟩ := (h w).supported k hk
    exact ⟨n+1,rfl⟩

theorem movesPi (m : Relabel A r i) (n : ℕ) :
    Function.Bijective (piMap m.f n) := by
  have e : ⇑(piMap m.f n) = id := by
    funext x
    refine Quotient.inductionOn x fun p => ?_
    obtain ⟨N,g,hg⟩ := A.reduction r _ p.val
    obtain ⟨H⟩ := m.compact N
    have eg (t) : finiteInc A r N (g t) = p t := hg t
    apply Quotient.sound
    refine ⟨{ toFun := fun t => H (t.1,g t.2)
              continuous_toFun := H.continuous.comp
                (continuous_fst.prodMk (g.continuous.comp continuous_snd))
              map_zero_left := fun t => (H.apply_zero _).trans (congrArg m.f (eg t))
              map_one_left := fun t => (H.apply_one _).trans (eg t)
              prop' := ?_ }⟩
    intro t v hv
    have h : g v = ∞ := ((A.U r).emb N).injective
      ((eg v).trans ((p.property v hv).trans (A.basedInc r N).symm))
    exact (H.eq_fst t (mem_singleton_iff.mpr h)).trans (congrArg m.f (eg v))
  rw [e]
  exact Function.bijective_id

theorem isoComponent {U V W : BasedSpace.{0}} {f : BasedMap U V} {g : BasedMap W W}
    (a : U = W) (b : V = W) (h : HEq f g) (n : ℕ) (hg : Function.Bijective (piMap g n)) :
    Function.Bijective (piMap f n) := by
  subst U V
  cases h
  exact hg

theorem evenStable {E F : ConvenientSpectrum.{0}} (f : E ⟶ F)
    (h : ∀ r n, Function.Bijective (piMap (f.hom.level (2*r)) n)) :
    convenientStableEquivalence f := by
  intro j
  let u := evenIndex j
  let a := stablePiDiagram E.obj j
  let b := stablePiDiagram F.obj j
  let η := stablePiNatTrans f.hom j
  let τ := CategoryTheory.Functor.whiskerLeft u η
  have hi (n) : IsIso (τ.app n) := by
    have he : Even (tailStart j + u.obj n) := (evenComparisonTheorem E j).1 n
    obtain ⟨r,hr⟩ := he
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have k : Function.Bijective
        (piMap (f.hom.level (tailStart j + u.obj n)) (excessDegree j + u.obj n)) := by
      rw [show tailStart j + u.obj n = 2*r by omega]
      exact h _ _
    exact k
  have hi' := NatIso.isIso_of_isIso_app τ
  have h₁ : IsIso (colimit.pre a u) := (evenComparisonTheorem E j).2
  have h₂ : IsIso (colimit.pre b u) := (evenComparisonTheorem F j).2
  have e : colimit.pre a u ≫ colimMap η = colimMap τ ≫ colimit.pre b u := by
    apply colimit.hom_ext
    intro n
    rw [colimit.ι_pre_assoc,ι_colimMap,ι_colimMap_assoc,colimit.ι_pre]
    rfl
  change IsIso (colimMap η)
  have eq : colimMap η = inv (colimit.pre a u) ≫ colimMap τ ≫ colimit.pre b u := by
    rw [← e,IsIso.inv_hom_id_assoc]
  rw [eq]
  infer_instance

open BottSpaceSpec ThomFunctorSpec

def positions (u : ℕ → ℕ ↪ ℕ) : ℕ → ℕ ↪ ℕ
  | 0 => Function.Embedding.refl ℕ
  | r+1 => (keepFirst (positions u r)).trans (u r)

theorem strictComparison (D : Line A) (R : ThomRingSpec.Ring A)
    {d : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1))}
    (hd : ∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
      d r (suspMk _ t (suspMk _ u x)) = ThomRingSpec.shift R r ⟨chart t, chart u⟩ x)
    {E F : ConvenientSpectrum.{0}} (hE : interleaves A.level D.d E)
    (hF : interleaves A.level d F) : ∃ f : E ⟶ F, convenientStableEquivalence f := by
  choose u hu using globalShift R
  let m (r : ℕ) := (relabel A r (positions u r)).some
  have comm (r : ℕ) : (m (r+1)).f.comp (D.d r) =
      (d r).comp (suspMap (suspMap (m r).f)) := by
    apply BasedMap.ext
    intro x
    rcases splitSusp _ x with rfl|⟨t,y,ht,ht',hy,rfl⟩
    · exact ((m (r+1)).f.comp (D.d r)).point_eq.trans
        ((d r).comp (suspMap (suspMap (m r).f))).point_eq.symm
    rcases splitSusp _ y with h|⟨s,z,hs,hs',hz,rfl⟩
    · exact (hy h).elim
    obtain ⟨N,a,v,rfl⟩ := (ThomRing.level_cases A evaluationOnto z).resolve_left hz
    change (m (r+1)).f (D.d r (suspMk _ t (suspMk _ s (A.rep a v)))) =
      d r (suspMk _ t (suspMk _ s ((m r).f (A.rep a v))))
    obtain ⟨b,hb,k⟩ := D.formula r N a
    rw [lineUnique hb (addFrame_spec a)] at k
    obtain ⟨_,_,w⟩ := finiteMove A (positions u r) r N
    obtain ⟨_,c,hc,_⟩ := w a
    obtain ⟨_,p,hp,e⟩ := hu r _ c
    have h : Carries (positions u (r+1)) (addFrame a) p :=
      fun w => (carryLine hc w).compose (hp w)
    rw [k _ _ ht ht' hs hs', (m (r+1)).rep h, (m r).rep hc, hd r t s ht ht' hs hs', e]
  obtain ⟨f,hf⟩ := mapInterleaved hE hF (fun r => (m r).f)
    (fun r t x => DFunLike.congr_fun (congrArg BasedMap.hom (comm r)) (suspMk _ t x))
  exact ⟨f,evenStable f (fun r n => isoComponent (hE r).1 (hF r).1 (hf r).1 n
    (movesPi (m r) n))⟩

theorem universalMU {B : BU} (M : Realization B) [T2Space B.Space] : M.MU := by
  obtain ⟨D,E,hE,⟨e⟩,_⟩ := universalSpectrum B M.A (M.obj (universal B))
  obtain ⟨R⟩ := ThomRing.build M.A evaluationOnto
    (fun r n => properEvaluation (Models.standard ℂ r n) (M.A.haus r n))
    (ThomRing.standardRespects ℂ) (uBlocks M.A)
  choose d hd using ThomRing.complexStructure R
  obtain ⟨F,hF⟩ := interpolationTheorem M.A.level M.A.cg d
  obtain ⟨f,w⟩ := strictComparison D R hd hE hF
  have hi : IsIso (L.map f) := convenientStableEquivalence.Q_inverts _ w
  exact ⟨R,d,F,M.A.reduction,uBlocks M.A,ThomRing.compareShift R (uBlocks M.A)
    (properEvaluation (Models.standard ℂ 1 1) (M.A.haus 1 1)),ThomRing.swapProof R,
    hF,hd,⟨L.mapIso e ≪≫ asIso (L.map f)⟩⟩

end IndexGeometry.TOP05.ThomFunctor.Ambient

namespace IndexGeometry.TOP05.ThomFunctor
open BottSpaceSpec ThomFunctorSpec ThomTowerSpec MonoidalCategory

variable {B : BU} {P Q R S : Base B} (M : Realization B) (F : BottSystem B)

theorem arrowThen (a : Over P Q) (b : Over Q R) :
    M.arrow (a.thenMap b) = M.arrow a ≫ M.arrow b := by
  unfold Realization.arrow
  rw [M.compose,L.map_comp]
  rfl

theorem arrowSquare (a : Over P Q) (b : Over Q S) (c : Over P R) (d : Over R S)
    (h : ∀ x, b.g (a.g x) = d.g (c.g x)) :
    M.arrow a ≫ M.arrow b = M.arrow c ≫ M.arrow d := by
  rw [← arrowThen,← arrowThen,
    show a.thenMap b = c.thenMap d from overExt h]

theorem padProduct (k : ℕ) (u : Over (loops F k) (loops F (k+1)))
    (h : ∀ a, Pad (k := k) a (u.g a)) (a b : Loops k) :
    u.g (F.mul k (a,b)) = F.mul (k+1) (u.g a,u.g b) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  rw [F.pointwise _ _ _ t]
  apply Subtype.ext
  rw [h _ t,F.pointwise _ _ _ t]
  change _ = (u.g a t).val.val * (u.g b t).val.val
  rw [h a t,h b t,ClassicalGroups.block_mul,one_mul]

theorem padOrigin (k : ℕ) (u : Over (loops F k) (loops F (k+1)))
    (h : ∀ a, Pad (k := k) a (u.g a)) :
    M.arrow (origin F k) ≫ M.arrow u = M.arrow (origin F (k+1)) := by
  rw [← arrowThen]
  apply congrArg M.arrow
  apply overExt
  intro x
  change u.g (Path.refl (base k)) = Path.refl (base (k+1))
  apply Path.ext
  funext t
  apply Subtype.ext
  apply Subtype.ext
  exact (h (Path.refl (base k)) t).trans ((h (Path.refl (base k)) 0).symm.trans
    (congrArg (fun z : G (k+1) => z.val.val) (u.g (Path.refl (base k))).source))

theorem finishIso (w : M.Invariance) (k : ℕ) : IsIso (M.arrow (finish F k)) :=
  w _ (sectionWeak (Loops k × Loops k) 1)

def loopProduct (k : ℕ) [IsIso (M.arrow (finish F k))] :=
  M.arrow (start F k) ≫ inv (M.arrow (finish F k)) ≫ M.arrow (multiply F k)

theorem loopProductStable (k : ℕ) (u : Over (loops F k) (loops F (k+1)))
    (h : ∀ a, Pad (k := k) a (u.g a))
    [IsIso (M.arrow (finish F k))] [IsIso (M.arrow (finish F (k+1)))] :
    loopProduct M F k ≫ M.arrow u = M.arrow (boxMap F u u) ≫ loopProduct M F (k+1) := by
  let c : Over (cyl F k) (cyl F (k+1)) :=
    ⟨⟨fun p => (p.1,u.g p.2.1,u.g p.2.2),continuous_fst.prodMk
      ((u.g.continuous.comp continuous_snd.fst).prodMk
        (u.g.continuous.comp continuous_snd.snd))⟩,
      fun p => F.coherent k _ _ _ _ (h _) (h _) p.1⟩
  let v : Over (⟨Loops k × Loops k,(F.map k).comp (F.mul k)⟩ : Base B)
      (⟨Loops (k+1) × Loops (k+1),(F.map (k+1)).comp (F.mul (k+1))⟩ : Base B) :=
    ⟨⟨fun p => (u.g p.1,u.g p.2),
      (u.g.continuous.comp continuous_fst).prodMk (u.g.continuous.comp continuous_snd)⟩,
      fun p => (congrArg (F.map (k+1)) (padProduct F k u h p.1 p.2).symm).trans (u.over _)⟩
  have a := arrowSquare M (start F k) c (boxMap F u u) (start F (k+1)) (fun _ => rfl)
  have b := arrowSquare M (finish F k) c v (finish F (k+1)) (fun _ => rfl)
  have d := arrowSquare M (multiply F k) u v (multiply F (k+1))
    (fun p => padProduct F k u h p.1 p.2)
  have e : inv (M.arrow (finish F k)) ≫ M.arrow v =
      M.arrow c ≫ inv (M.arrow (finish F (k+1))) := by
    rw [IsIso.inv_comp_eq,← Category.assoc,b,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  unfold loopProduct
  rw [Category.assoc,Category.assoc,d,← Category.assoc (inv _),e,
    Category.assoc (M.arrow c),
    ← Category.assoc,a,Category.assoc]

/-- Compatibility of the transported exterior product with the structure maps
of the loop tower. Only naturality is needed from the exterior isomorphism. -/
theorem productStable (e : H ≌ SH) [MonoidalCategory SH]
    (unit : 𝟙_ SH ≅ e.functor.obj (M.T (point B)))
    (external : ∀ P Q, e.functor.obj (M.T P) ⊗ e.functor.obj (M.T Q) ≅
      e.functor.obj (M.T (box F P Q)))
    (natural : ∀ {P Q R S} (u : Over P Q) (v : Over R S),
      (e.functor.map (M.arrow u) ⊗ₘ e.functor.map (M.arrow v)) ≫ (external Q S).hom =
      (external P R).hom ≫ e.functor.map (M.arrow (boxMap F u v)))
    (k : ℕ) (u : Over (loops F k) (loops F (k+1)))
    (h : ∀ a, Pad (k := k) a (u.g a))
    [IsIso (M.arrow (finish F k))] [IsIso (M.arrow (finish F (k+1)))] :
    let t := e.functor.map (M.arrow u)
    ((external _ _).hom ≫ e.functor.map (loopProduct M F k)) ≫ t =
      (t ⊗ₘ t) ≫ (external _ _).hom ≫ e.functor.map (loopProduct M F (k+1)) ∧
    unit.hom ≫ e.functor.map (M.arrow (origin F k)) ≫ t =
      unit.hom ≫ e.functor.map (M.arrow (origin F (k+1))) := by
  dsimp only
  constructor
  · rw [Category.assoc,← e.functor.map_comp,loopProductStable M F k u h,
      e.functor.map_comp,← Category.assoc,← natural,Category.assoc]
  · rw [← e.functor.map_comp,padOrigin M F k u h]

theorem assembleModel (w : M.Invariance) (x : M.Excision) (d : M.DiskFormula)
    (p : Multiplicative F M) : Nonempty (ThomFunctorSpec.ThomModel F) :=
  ⟨⟨M,w,transport M w,unions M,x,d,sphere M,fun [_] => Ambient.universalMU M,p⟩⟩

end IndexGeometry.TOP05.ThomFunctor

namespace IndexGeometry.TOP05.ThomFunctor
open BottSpaceSpec ThomFunctorSpec ThomTowerSpec
open JointTopology.Homotopy
open JointGeometry.StableModels.SuspensionGeometry.Specs
variable {B : BU} {P Q R S : Base B} (M : Realization B)

theorem stableOfIso {E F : ConvenientSpectrum.{0}} (a : E ⟶ F) (ha : IsIso (L.map a)) :
    convenientStableEquivalence a := by
  intro j
  let e := Triangles.πfac.{0} j
  have h : IsIso ((Triangles.P j).map (L.map a)) := by infer_instance
  have eq : (stableGroupFunctor j).map a =
      e.inv.app E ≫ (Triangles.P j).map (L.map a) ≫ e.hom.app F := by
    rw [← Functor.comp_map,e.hom.naturality,Iso.inv_hom_id_app_assoc]
  change IsIso ((stableGroupFunctor j).map a)
  rw [eq]
  infer_instance

theorem relativeSquare (w : M.Invariance) (u : Over P Q) (v : Over R S)
    (a : Over P R) (b : Over Q S) (ha : HPi.Spec.weakEquivalence a.g)
    (hb : HPi.Spec.weakEquivalence b.g) (h : ∀ x, b.g (u.g x) = v.g (a.g x)) :
    Nonempty (M.relative u ≅ M.relative v) := by
  have sq : M.map u ≫ M.map b = M.map a ≫ M.map v := by
    rw [← M.compose,← M.compose,show u.thenMap b = a.thenMap v from overExt h]
  obtain ⟨p,_⟩ := Triangles.additive.{0}
  let := p
  obtain ⟨c,hc,_⟩ := Triangles.coneMapExists (M.map a) (M.map b) sq
  have i : IsIso (L.map c) := convenientStableEquivalence.Q_inverts _ (hc
    (stableOfIso _ (w a ha)) (stableOfIso _ (w b hb)))
  exact ⟨@asIso _ _ _ _ (L.map c) i⟩

theorem relativeHomotopy (w : M.Invariance)
    {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (i : C(X,Y)) (f g : C(Y,B.Space)) (h : f.Homotopic g) :
    let j (l : C(Y,B.Space)) : Over (⟨X,l.comp i⟩ : Base B) (⟨Y,l⟩ : Base B) :=
      ⟨i,fun _ => rfl⟩
    Nonempty (M.relative (j f) ≅ M.relative (j g)) := by
  intro j
  obtain ⟨K⟩ := h
  let m : C(I × X,I × Y) := ⟨fun z => (z.1,i z.2),
    continuous_fst.prodMk (i.continuous.comp continuous_snd)⟩
  let v : Over (⟨I × X,K.toContinuousMap.comp m⟩ : Base B)
      (⟨I × Y,K.toContinuousMap⟩ : Base B) := ⟨m,fun _ => rfl⟩
  have step (l : C(Y,B.Space)) (t : I) (e : ∀ y, K (t,y) = l y) :
      Nonempty (M.relative (j l) ≅ M.relative v) :=
    relativeSquare M w (j l) v ⟨sectionAt X t,fun x => e (i x)⟩
      ⟨sectionAt Y t,e⟩ (sectionWeak X t) (sectionWeak Y t) (fun _ => rfl)
  exact ⟨(step f 0 K.map_zero_left).some ≪≫ (step g 1 K.map_one_left).some.symm⟩

theorem diskOfProjection (w : M.Invariance)
    (dsk : ∀ d (Q : Base B), Nonempty (M.relative (edge d Q (Q.f.comp .snd)) ≅
      L.obj (suspensionFunctor.obj^[d] (M.obj Q).E))) : M.DiskFormula := by
  intro d Q f h
  let i : C({z : Disk d × Q.X // rim z.1},Disk d × Q.X) := ⟨Subtype.val,continuous_subtype_val⟩
  exact ⟨(relativeHomotopy M w i f _ h).some ≪≫ (dsk d Q).some⟩

end IndexGeometry.TOP05.ThomFunctor

namespace IndexGeometry.TOP05.ThomFunctor
open BottSpaceSpec ThomFunctorSpec ThomTowerSpec
variable {B : BU} {P Q : Base B} (M : Realization B)

theorem trivialConePi {X Y : BasedSpace.{0}} (f : BasedMap X Y)
    (h : ∀ x : X, x = X.point) (n : ℕ) :
    Function.Bijective (piMap (coneInclusion f) n) := by
  let g : BasedMap (mappingCone f) Y :=
    ⟨⟨Quot.lift (Sum.elim id (fun _ => Y.point)) (by
        intro a b e
        cases e with
        | bottom x => exact ((congrArg f (h x)).trans f.point_eq).symm
        | top | base => rfl),
        continuous_quot_lift _ (continuous_sum_dom.mpr ⟨continuous_id,continuous_const⟩)⟩,rfl⟩
  have e : (coneInclusion f).comp g = BasedMap.id _ := by
    apply BasedMap.ext
    intro x
    refine Quot.inductionOn x ?_
    rintro (y | ⟨t,x⟩)
    · rfl
    rw [h x]
    exact (coneCylinder_point f t).symm
  have l : Function.LeftInverse (piMap g n) (piMap (coneInclusion f) n) :=
    fun x => Quotient.inductionOn x (fun _ => rfl)
  have r : Function.RightInverse (piMap g n) (piMap (coneInclusion f) n) := by
    intro x
    refine Quotient.inductionOn x fun p => ?_
    exact DFunLike.congr_fun (congrArg (fun m => piMap m n) e) (Quotient.mk' p)
  exact ⟨l.injective,r.surjective⟩

theorem relativeEmpty (u : Over P Q) (h : IsEmpty P.X) :
    Nonempty (M.relative u ≅ M.T Q) := by
  let f := M.map u
  have stable : convenientStableEquivalence (Triangles.inc f) := by
    apply Ambient.evenStable
    intro r n
    apply trivialConePi (f.hom.level (2*r))
    rw [((M.obj P).stages r).1]
    intro x
    rcases levelCases x with e|⟨z,_⟩
    · exact e
    exact (h.false z).elim
  have hi : IsIso (L.map (Triangles.inc f)) := convenientStableEquivalence.Q_inverts _ stable
  exact ⟨(L.mapIso (Triangles.reflCone f)).symm ≪≫
    (@asIso _ _ _ _ (L.map (Triangles.inc f)) hi).symm⟩

theorem zeroDisk (Q : Base B) :
    Nonempty (M.relative (edge 0 Q (Q.f.comp .snd)) ≅ M.T Q) := by
  let D := diskBase 0 Q (Q.f.comp .snd)
  let u : Over D Q := ⟨.snd,fun _ => rfl⟩
  let v : Over Q D := ⟨⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩,fun _ => rfl⟩
  have e : u.thenMap v = Over.id D :=
    overExt (fun _ => Prod.ext (Subsingleton.elim (α := Disk 0) _ _) rfl)
  have k : v.thenMap u = Over.id Q := overExt (fun _ => rfl)
  have i : IsIso (M.arrow u) := by
    refine ⟨⟨M.arrow v,?_,?_⟩⟩
    · rw [← arrowThen,e]
      exact (congrArg L.map (M.identity D)).trans (L.map_id _)
    · rw [← arrowThen,k]
      exact (congrArg L.map (M.identity Q)).trans (L.map_id _)
  have empty : IsEmpty (boundary 0 Q (Q.f.comp .snd)).X :=
    ⟨fun z => Fin.elim0 z.property.choose⟩
  exact ⟨(relativeEmpty M _ empty).some ≪≫ asIso (M.arrow u)⟩

end IndexGeometry.TOP05.ThomFunctor

namespace IndexGeometry.TOP05.ThomFunctor
open BottSpaceSpec ThomFunctorSpec ThomLevels
open private eq_collapse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
variable {B : BU} (P : Base B) (A : Utower) (r : ℕ)
variable (Z : Type) [TopologicalSpace Z] [T2Space Z]

abbrev parameter : Base B := ⟨Z × P.X,P.f.comp .snd⟩

def slice (z : Z) : Over P (parameter P Z) :=
  ⟨⟨fun x => (z,x),continuous_const.prodMk continuous_id⟩,fun _ => rfl⟩

/-- Adjoining a nonempty compact parameter to the base amounts to taking
the level product and collapsing the entire section at infinity. -/
theorem parameterQuotient [CompactSpace Z] (z₀ : Z) :
    ∃ m : C(Z × level P A r,level (parameter P Z) A r),
      IsQuotientMap m ∧ (∀ z, m (z,(level P A r).point) = (level (parameter P Z) A r).point) ∧
      (∀ z x y h, m (z,mk P A r x y h) = mk (parameter P Z) A r (z,x) y h) ∧
      ∀ z w x y, m (z,x) = m (w,y) ↔
        (z = w ∧ x = y) ∨ (x = (level P A r).point ∧ y = (level P A r).point) := by
  let D := parameter P Z
  obtain ⟨m,pt,eq⟩ := liftLevel (Z := Z) (P := P) (Q := D) (A := A) (r := r)
    (s := r) (.id _) .snd (fun _ => rfl) (fun _ _ _ h => h)
  refine ⟨m,?_,pt,eq,?_⟩
  · let t : Raw D A r → Z := Sum.elim (fun p => p.val.1.1) (fun _ => z₀)
    let v : Raw D A r → Raw P A r := Sum.elim
      (fun p => .inl ⟨(p.val.1.2,p.val.2),p.property⟩) Sum.inr
    have ht : Continuous t := continuous_sum_dom.mpr
      ⟨continuous_subtype_val.fst.fst,continuous_const⟩
    have hv : Continuous v := continuous_sum_dom.mpr
      ⟨continuous_inl.comp ((continuous_subtype_val.fst.snd.prodMk
        continuous_subtype_val.snd).subtype_mk _),continuous_inr⟩
    let a : KSpace (Raw D A r) → Z × level P A r :=
      fun b => (t (outK b),q P A r (inK (v (outK b))))
    have ha : Continuous a := (ht.comp forget).prodMk
      ((show Continuous (q P A r) from continuous_quot_mk).comp (intoK (hv.comp forget)))
    apply IsQuotientMap.of_comp ha m.continuous
    have e : m ∘ a = q D A r := by
      funext b
      change Raw D A r at b
      rcases b with ⟨⟨⟨z,x⟩,y⟩,h⟩|⟨⟩
      · exact eq z x y h
      · exact pt z₀
    rw [e]
    exact isQuotientMap_quot_mk
  intro z w x y
  constructor
  · rcases levelCases x with rfl|⟨a,b,h,rfl⟩ <;>
      rcases levelCases y with rfl|⟨c,d,k,rfl⟩
    · exact fun _ => .inr ⟨rfl,rfl⟩
    · rw [pt,eq]
      intro e
      rcases (eq_collapse (infinity D A r) (.inr ()) (.inl ⟨((w,c),d),k⟩)).mp e with l|l
      · cases l
      exact .inr ⟨rfl,q_pt (z := .inl ⟨(c,d),k⟩) l.2⟩
    · rw [eq,pt]
      intro e
      rcases (eq_collapse (infinity D A r) (.inl ⟨((z,a),b),h⟩) (.inr ())).mp e with l|l
      · cases l
      exact .inr ⟨q_pt (z := .inl ⟨(a,b),h⟩) l.1,rfl⟩
    · rw [eq,eq]
      intro e
      rcases (eq_collapse (infinity D A r) (.inl ⟨((z,a),b),h⟩)
        (.inl ⟨((w,c),d),k⟩)).mp e with l|l
      · have p := congrArg Subtype.val (Sum.inl.inj l)
        change ((z,a),b) = ((w,c),d) at p
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := Prod.mk.inj p |>.imp_left Prod.mk.inj
        exact .inl ⟨rfl,rfl⟩
      exact .inr ⟨q_pt (z := .inl ⟨(a,b),h⟩) l.1,q_pt (z := .inl ⟨(c,d),k⟩) l.2⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  · rw [pt,pt]

end IndexGeometry.TOP05.ThomFunctor

namespace IndexGeometry.TOP05.ThomFunctor
open BottSpaceSpec ThomFunctorSpec ThomTowerSpec
variable {B : BU} {P R : Base B} (M : Realization B)

theorem isoOfHomeo (u : Over P R) (h : IsQuotientMap u.g) (k : Function.Injective u.g) :
    IsIso (M.arrow u) := by
  let e := (Equiv.ofBijective u.g ⟨k,h.surjective⟩).toHomeomorph
    (fun _ => h.isOpen_preimage)
  let v : Over R P := ⟨⟨e.symm,e.symm.continuous⟩,fun y =>
    (u.over (e.symm y)).symm.trans (congrArg R.f (e.apply_symm_apply y))⟩
  have a : u.thenMap v = Over.id P := overExt e.symm_apply_apply
  have b : v.thenMap u = Over.id R := overExt e.apply_symm_apply
  refine ⟨⟨M.arrow v,?_,?_⟩⟩
  · rw [← arrowThen,a]
    exact (congrArg L.map (M.identity P)).trans (L.map_id _)
  · rw [← arrowThen,b]
    exact (congrArg L.map (M.identity R)).trans (L.map_id _)

theorem excisionZero (u : Over P R) (Q : Base B) (a : C(Disk 0 × Q.X,R.X))
    (ha : IsQuotientMap a) (hb : ∀ z, a z ∈ Set.range u.g ↔ rim z.1)
    (hi : ∀ z w, ¬rim z.1 → a z = a w → z = w) :
    Nonempty (M.relative u ≅ M.relative (edge 0 Q (R.f.comp a))) := by
  have empty : IsEmpty P.X := by
    constructor
    intro x
    obtain ⟨z,h⟩ := ha.surjective (u.g x)
    exact Fin.elim0 ((hb z).mp ⟨x,h.symm⟩).choose
  have bd : IsEmpty (boundary 0 Q (R.f.comp a)).X := ⟨fun z => Fin.elim0 z.property.choose⟩
  let v : Over (diskBase 0 Q (R.f.comp a)) R := ⟨a,fun _ => rfl⟩
  have iv := isoOfHomeo M v ha (fun z w => hi z w (fun h => Fin.elim0 h.choose))
  exact ⟨(relativeEmpty M u empty).some ≪≫ (asIso (M.arrow v)).symm ≪≫
    (relativeEmpty M (edge 0 Q (R.f.comp a)) bd).some.symm⟩

open JointGeometry.StableModels.SuspensionGeometry.Specs

theorem diskOfSuccessor (w : M.Invariance)
    (succ : ∀ d (Q : Base B), Nonempty (M.relative (edge (d+1) Q (Q.f.comp .snd)) ≅
      L.obj (suspensionFunctor.obj^[d+1] (M.obj Q).E))) : M.DiskFormula := by
  apply diskOfProjection M w
  rintro (_|d) Q
  · exact zeroDisk M Q
  · exact succ d Q

theorem excisionOfSuccessor (succ : ∀ {P R : Base B} (u : Over P R), IsClosedEmbedding u.g →
    ∀ (d : ℕ) (Q : Base B) (a : C(Disk (d+1) × Q.X,R.X)),
    IsQuotientMap a → (∀ z, a z ∈ Set.range u.g ↔ rim z.1) →
    (∀ z w, ¬rim z.1 → a z = a w → z = w) →
    Nonempty (M.relative u ≅ M.relative (edge (d+1) Q (R.f.comp a)))) : M.Excision := by
  rintro P R u hu (_|d) Q a
  · exact excisionZero M u Q a
  · exact succ u hu d Q a

end IndexGeometry.TOP05.ThomFunctor

namespace IndexGeometry.TOP05.ThomFunctor
open BottSpaceSpec ThomFunctorSpec ThomLevels
open private eq_collapse from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
variable {B : BU} {P : Base B} {A : Utower} {r : ℕ}
variable {X : Type} [TopologicalSpace X]

/-- The parameter projection is continuous off the collapsed section. -/
theorem recoverParameter (g : C(X,level P A r)) (h : ∀ x, g x ≠ (level P A r).point) :
    ∃ f : C(X,P.X), ∀ x, ∃ y k, g x = mk P A r (f x) y k := by
  choose f y k e using fun x => (levelCases (g x)).resolve_left (h x)
  refine ⟨⟨f,?_⟩,fun x => ⟨y x,k x,e x⟩⟩
  apply continuous_iff_isClosed.mpr
  intro s hs
  let t : Set (Raw P A r) := Sum.elim (fun p => p.val.1 ∈ s) (fun _ => False)
  have ht : IsClosed t := isClosed_sum_iff.mpr
    ⟨hs.preimage continuous_subtype_val.fst,show IsClosed (∅ : Set Unit) from isClosed_empty⟩
  let v := outK (X := Raw P A r) ⁻¹' t
  have eq : f ⁻¹' s = g ⁻¹' (q P A r '' v) := by
    ext x
    change f x ∈ s ↔ ∃ z ∈ v, q P A r z = g x
    rw [e x]
    constructor
    · exact fun hx => ⟨.inl ⟨(f x,y x),k x⟩,hx,rfl⟩
    rintro ⟨z,hz,he⟩
    rcases (eq_collapse (infinity P A r) z (.inl ⟨(f x,y x),k x⟩)).mp he with l|l
    · subst z
      exact hz
    exact (h x ((e x).trans (q_pt (z := .inl ⟨(f x,y x),k x⟩) l.2))).elim
  rw [eq]
  exact (closedQuotient P A r v (ht.preimage forget)).preimage g.continuous

/-- A compact probe admits bounded parameters on every closed part cut out
by a closed vector condition disjoint from infinity. -/
theorem compactParameters [CompactSpace X] (g : C(X,level P A r))
    (s : Set (A.level r)) (hs : IsClosed s) (ho : A.pt r ∉ s) :
    ∃ K : Set P.X, IsCompact K ∧
      (∀ x a y h, g x = mk P A r a y h → y ∈ s → a ∈ K) ∧
      ∃ n, ∀ m, n ≤ m → ∃ l : C(K,Plane ℂ m ⊤), ∀ x, B.tower.inc m (l x) = P.f x.val := by
  let v := (vector P A r).hom.comp g
  let T := v ⁻¹' s
  have ht : IsClosed T := hs.preimage v.continuous
  let := isCompact_iff_compactSpace.mp ht.isCompact
  let g' : C(T,level P A r) := g.comp ⟨Subtype.val,continuous_subtype_val⟩
  have h (x : T) : g' x ≠ (level P A r).point := by
    intro e
    have hx : vector P A r (g' x) ∈ s := x.property
    rw [e,(vector P A r).point_eq] at hx
    exact ho hx
  obtain ⟨f,hf⟩ := recoverParameter g' h
  have hc := isCompact_range f.continuous
  let := isCompact_iff_compactSpace.mp hc
  refine ⟨_,hc,?_,compactLift P ⟨Subtype.val,continuous_subtype_val⟩⟩
  intro x a y k e hy
  have hx : x ∈ T := by
    change vector P A r (g x) ∈ s
    rw [e]
    exact hy
  let z : T := ⟨x,hx⟩
  obtain ⟨b,l,w⟩ := hf z
  have eq : mk P A r (f z) b l = mk P A r a y k := w.symm.trans e
  rcases (eq_collapse (infinity P A r) (.inl ⟨(f z,b),l⟩) (.inl ⟨(a,y),k⟩)).mp eq with p|p
  · exact ⟨z,congrArg (fun q => q.val.1) (Sum.inl.inj p)⟩
  exact (h z (w.trans (q_pt (z := .inl ⟨(f z,b),l⟩) p.1))).elim

end IndexGeometry.TOP05.ThomFunctor
