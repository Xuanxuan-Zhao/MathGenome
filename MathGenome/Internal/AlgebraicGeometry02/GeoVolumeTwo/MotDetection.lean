import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotGerms
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Final
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotKan
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Dimension
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDetection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDensity
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRefine

/-!
# Nisnevich detection

We run the density induction of paper.tex 7324–7407 on finite extension
problems D ⊆ M. This is a relative version of the Brown–Gersten argument
(Voevodsky, arXiv:0805.4578, Theorem 3.2 and Lemma 3.5).
Given two fillers, the obstruction to gluing is the extension problem on
(D × Δ[1]) ∪ (M × ∂Δ[1]) inside M × Δ[1]. Its ambient simplicial set is
again finite. The empty boundary in degree zero handles existence in the
same induction. Relative paths between representatives then give the
pointed conclusion in every degree, including zero.

The last part works with the path model of the homotopy fiber over a
section on a slice. Only the extension consequence of square excision is
used for this model. The two path parameters in a square of fibers are
interchanged in fiberTrack.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotDetection
open MotSite MotGerms MotDensity
open Mot hiding arrow IsLimit IsColimit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {X U V : SchemeOverRing k}

/-- A smaller square, with the induced arrow between the overlaps. -/
structure Cut (j : U ⟶ X) (p : V ⟶ X) where
  base : SchemeOverRing k
  left : SchemeOverRing k
  right : SchemeOverRing k
  hb : smProperty k base
  hl : smProperty k left
  hr : smProperty k right
  i : base ⟶ X
  l : left ⟶ U
  r : right ⟶ V
  a : left ⟶ base
  b : right ⟶ base
  el : Elementary a.left b.left
  wl : l ≫ j = a ≫ i
  wr : r ≫ p = b ≫ i

def Cut.onOverlap {j : U ⟶ X} {p : V ⟶ X} (c : Cut j p) :
    pullback c.a.left c.b.left ⟶ pullback j.left p.left :=
  pullback.lift (pullback.fst _ _ ≫ c.l.left) (pullback.snd _ _ ≫ c.r.left) (by
    rw [Category.assoc, Category.assoc, ← Over.comp_left, ← Over.comp_left,
      c.wl, c.wr, Over.comp_left, Over.comp_left, ← Category.assoc,
      pullback.condition, Category.assoc])

lemma cutExists (j : U ⟶ X) (p : V ⟶ X) (hx : smProperty k X) (hu : smProperty k U)
    (hv : smProperty k V) (h : Elementary j.left p.left)
    (n : ℕ) (L : U.left.Opens) (R : V.left.Opens) (W : (pullback j.left p.left).Opens)
    (dl : D _ (n+1) L) (dr : D _ (n+1) R) (dw : D _ n W) :
    ∃ (c : Cut j p) (_ : IsOpenImmersion c.i.left), D _ (n+1) c.i.left.opensRange ∧
      Set.range c.l.left ⊆ L ∧ Set.range c.r.left ⊆ R ∧ Set.range c.onOverlap ⊆ W := by
  obtain ⟨B,A,dB,hB,hA,el,hl,hr,hw⟩ :=
    MotDensity.refinement j p hx hu hv h n L R W dl dr dw
  let i : part X B ⟶ X := Over.homMk B.ι rfl
  let m : part V A ⟶ V := Over.homMk A.ι rfl
  let q := m ≫ p
  let l : change j i ⟶ U := Over.homMk (pullback.fst j.left B.ι) (by
    change _ = pullback.snd j.left B.ι ≫ B.ι ≫ X.hom
    rw [← Category.assoc, ← pullback.condition, Category.assoc, Over.w])
  let r : change q i ⟶ part V A := Over.homMk (pullback.fst q.left B.ι) (by
    change _ = pullback.snd q.left B.ι ≫ B.ι ≫ X.hom
    rw [← Category.assoc, ← pullback.condition, Category.assoc, Over.w])
  have hj := h.1
  have hp := h.2.1
  have hq : Etale q.left := by change Etale (A.ι ≫ p.left); infer_instance
  let c : Cut j p := ⟨_,_,_,hB,stable j i hx hu hB inferInstance,stable q i hx hA hB hq,
    i,l,r ≫ m,changedMap j i,changedMap q i,el,
    Over.OverMorphism.ext pullback.condition,
    by rw [Category.assoc]; exact Over.OverMorphism.ext pullback.condition⟩
  have hi : IsOpenImmersion c.i.left := inferInstanceAs (IsOpenImmersion B.ι)
  refine ⟨c,hi,?_,?_,?_,?_⟩
  · change D _ _ B.ι.opensRange
    simpa using dB
  · rintro _ ⟨z,rfl⟩
    apply hl
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, c.wl, Over.comp_left, Scheme.Hom.comp_apply]
    exact (c.a.left z).property
  · rintro _ ⟨z,rfl⟩
    apply hr
    · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, c.wr, Over.comp_left, Scheme.Hom.comp_apply]
      exact (c.b.left z).property
    · exact (r.left z).property
  · rintro _ ⟨z,rfl⟩
    apply hw
    · rw [← Scheme.Hom.comp_apply c.onOverlap, Cut.onOverlap, pullback.lift_snd,
        ← Scheme.Hom.comp_apply, Category.assoc, ← Over.comp_left, c.wr,
        Over.comp_left, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact (c.b.left (pullback.snd c.a.left c.b.left z)).property
    · rw [← Scheme.Hom.comp_apply, Cut.onOverlap, pullback.lift_snd, Scheme.Hom.comp_apply]
      exact (r.left (pullback.snd c.a.left c.b.left z)).property

def Dense {T : Scheme.{u}} (S : Sieve T) (n : ℕ) : Prop :=
  ∃ (Y : Scheme.{u}) (i : Y ⟶ T) (_ : IsOpenImmersion i), D T n i.opensRange ∧ S i

lemma denseId {T : Scheme.{u}} {S : Sieve T} (n : ℕ) (h : S (𝟙 T)) : Dense S n :=
  ⟨_,𝟙 T,inferInstance,fun x hx => (hx ⟨x,rfl⟩).elim,h⟩

lemma restrictOpen {T Y Z : Scheme.{u}} {S : Sieve T} {i : Y ⟶ T} [IsOpenImmersion i]
    (hi : S i) (f : Z ⟶ T) (hf : Set.range f ⊆ Set.range i) : S f := by
  have h := S.downward_closed hi (IsOpenImmersion.lift i f hf)
  rwa [IsOpenImmersion.lift_fac] at h

/-- A family of local extension problems. The obstruction on the overlap is
another problem in the same family. Only naturality of its vanishing is needed. -/
structure Problems (k : Type u) [Field k] where
  test : (T : SchemeOverRing k) → Sieve T.left → Prop
  res : ∀ {T Y : SchemeOverRing k} {S : Sieve T.left}, smProperty k T →
    test T S → (f : Y ⟶ T) → smProperty k Y → test Y (S.pullback f.left)
  empty : ∀ {T : SchemeOverRing k} {S : Sieve T.left}, smProperty k T →
    test T S → IsEmpty T.left → S (𝟙 _)
  cover : ∀ {T : SchemeOverRing k} {S : Sieve T.left}, smProperty k T →
    test T S → ∃ (ι : Type u) (Y : ι → SchemeOverRing k) (p : ∀ i, Y i ⟶ T),
      (∀ i, smProperty k (Y i)) ∧ Cover (fun i => (p i).left) ∧ ∀ i, S (p i).left
  obstruction : ∀ {T L R : SchemeOverRing k} {S : Sieve T.left},
    smProperty k T → smProperty k L → smProperty k R → test T S →
    (j : L ⟶ T) → (p : R ⟶ T) → Elementary j.left p.left → S j.left → S p.left →
    ∃ H : Sieve (pullback j.left p.left), test (change j p) H ∧
      ∀ c : Cut j p, H c.onOverlap → S c.i.left

namespace Problems
variable (P : Problems k)
def Bound (n : ℕ) := ∀ {T : SchemeOverRing k} {S : Sieve T.left},
  smProperty k T → P.test T S → Dense S n

lemma glue {n : ℕ} (ih : P.Bound n) {S : Sieve X.left} (hx : smProperty k X)
    (hu : smProperty k U) (hv : smProperty k V) (hs : P.test X S)
    (j : U ⟶ X) (p : V ⟶ X) (e : Elementary j.left p.left)
    (hj : S j.left) (hp : S p.left) : Dense S (n+1) := by
  obtain ⟨H,hH,gl⟩ := P.obstruction hx hu hv hs j p e hj hp
  obtain ⟨Y,i,hi,di,si⟩ := ih (squares j p (𝟙 X) hx hu hv hx e).1 hH
  obtain ⟨c,hc,dc,_,_,hw⟩ := cutExists j p hx hu hv e n ⊤ ⊤ i.opensRange
    (fun _ h => (h trivial).elim) (fun _ h => (h trivial).elim) di
  exact ⟨_,_,hc,dc,gl c (restrictOpen si _ hw)⟩

lemma step {n : ℕ} (ih : P.Bound n) {S : Sieve X.left} (hx : smProperty k X)
    (hu : smProperty k U) (hv : smProperty k V) (hs : P.test X S)
    (j : U ⟶ X) (p : V ⟶ X) (e : Elementary j.left p.left)
    (hj : Dense (S.pullback j.left) (n+1)) (hp : Dense (S.pullback p.left) (n+1)) :
    Dense S (n+1) := by
  obtain ⟨L,l,hl,dl,sl⟩ := hj
  obtain ⟨R,r,hr,dr,sr⟩ := hp
  obtain ⟨c,hc,dc,cl,cr,_⟩ := cutExists j p hx hu hv e n l.opensRange r.opensRange ⊤
    dl dr (fun _ h => (h trivial).elim)
  have a : (S.pullback c.i.left) c.a.left := by
    change S (c.a.left ≫ c.i.left)
    rw [← Over.comp_left, ← c.wl]
    exact restrictOpen sl c.l.left cl
  have b : (S.pullback c.i.left) c.b.left := by
    change S (c.b.left ≫ c.i.left)
    rw [← Over.comp_left, ← c.wr]
    exact restrictOpen sr c.r.left cr
  obtain ⟨Y,i,hi,di,si⟩ := P.glue ih c.hb c.hl c.hr (P.res hx hs c.i c.hb)
    c.a c.b c.el a b
  exact ⟨_,i ≫ c.i.left,inferInstance,composition _ _ _ dc di,si⟩

lemma tree {n : ℕ} (ih : P.Bound n) {S : Sieve X.left} (hx : smProperty k X)
    (hs : P.test X S) {ι : Type u} {Y : ι → SchemeOverRing k} (p : ∀ i, Y i ⟶ X)
    (hp : ∀ i, S (p i).left) {T : Scheme.{u}} {t : T ⟶ X.left}
    (ht : MotRefine.Refines p t) (good : smProperty k (Over.mk (t ≫ X.hom))) :
    Dense (S.pullback t) (n+1) := by
  induction ht with
  | empty t h =>
    exact denseId _ (P.empty good (P.res hx hs (Over.homMk t rfl : Over.mk (t ≫ X.hom) ⟶ X) good) h)
  | leaf t i a fac =>
    apply denseId
    change S (𝟙 _ ≫ t)
    rw [Category.id_comp, ← fac]
    exact S.downward_closed (hp i) a
  | square t j q elem hu hv _ _ il ir =>
    let u : Over.mk ((j ≫ t) ≫ X.hom) ⟶ Over.mk (t ≫ X.hom) :=
      Over.homMk j (Category.assoc _ _ _).symm
    let v : Over.mk ((q ≫ t) ≫ X.hom) ⟶ Over.mk (t ≫ X.hom) :=
      Over.homMk q (Category.assoc _ _ _).symm
    apply P.step ih good hu hv (P.res hx hs (Over.homMk t rfl) good) u v elem
    · rw [← Sieve.pullback_comp]; exact il hu
    · rw [← Sieve.pullback_comp]; exact ir hv

theorem bound (n : ℕ) : P.Bound n := by
  induction n with
  | zero =>
    intro T S hT hS
    let B : T.left.Opens := ⊥
    have h := partSm hT B
    have e : IsEmpty (part T B).left := ⟨fun x => x.property⟩
    have z := P.empty h (P.res hT hS (Over.homMk B.ι rfl) h) e
    change S (𝟙 _ ≫ B.ι) at z
    rw [Category.id_comp] at z
    exact ⟨_,B.ι,inferInstance,fun _ _ => trivial,z⟩
  | succ n ih =>
    intro T S hT hS
    obtain ⟨ι,Y,p,hy,hc,hp⟩ := P.cover hT hS
    have h := P.tree ih hT hS p hp (MotRefine.refinement p hT hy hc).1
      (by rw [Category.id_comp]; exact hT)
    rwa [Sieve.pullback_id] at h

theorem solve {S : Sieve X.left} (hx : smProperty k X) (hs : P.test X S) :
    S (𝟙 _) := by
  cases isEmpty_or_nonempty X.left with
  | inl h => exact P.empty hx hs h
  | inr h =>
    have := hx.2.1
    have := hx.2.2.1
    obtain ⟨C,hC,_⟩ := Dimension.dimensionMaxComponent X.hom h
    let I := Specs.SchemeComponentDimensions.componentIdeal X.left C
    have := (Dimension.componentStructure X.left C).1
    have := Dimension.componentIntegral X.left C
    obtain ⟨n,hn,_⟩ := Dimension.integralDimension k I.subscheme (I.subschemeι ≫ X.hom)
    obtain ⟨Y,i,hi,di,si⟩ := P.bound (n+1) hx hs
    have hd : topologicalKrullDim X.left < ((n+1 : ℕ) : WithBot ℕ∞) := by
      rw [hC, hn]
      exact_mod_cast Nat.lt_succ_self n
    have e := triviality _ _ _ hd di
    apply restrictOpen si
    change Set.range _ ⊆ (i.opensRange : Set X.left)
    rw [e]
    exact Set.subset_univ _
end Problems

open HomotopicalAlgebra
open Mot.Kan

lemma contractibleLifts {E : SSet.{u}} (h : Contractible E) :
    Trivial (terminal.from E) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b _
  obtain ⟨d,e⟩ := h n a
  exact ⟨⟨d,e,by subsingleton⟩⟩

lemma classes {E : SSet.{u}} (h : Contractible E) (x : Vertex E) (n : ℕ) :
    Subsingleton (homotopyGroup n x) := by
  constructor
  intro a b
  induction a using Quot.inductionOn with
  | _ a =>
    induction b using Quot.inductionOn with
    | _ b =>
      let t := SSet.Subcomplex.unionProd.pushoutObjObj (SSet.boundary n) (SSet.boundary 1)
      have : HasLiftingProperty t.ι (terminal.from E) :=
        contractibleLifts h _ (show Mono (SSet.Subcomplex.ι
          ((SSet.boundary n).unionProd (SSet.boundary 1))) by infer_instance)
      obtain ⟨K,h₀,h₁,hk,_⟩ := MotKan.relativePath _ (terminal.from E) t a.val b.val
        (SSet.const x) (terminal.from _) a.property b.property
        (by subsingleton) (by subsingleton) (by subsingleton)
      apply Quot.sound
      exact ⟨K,h₀,h₁,by rw [hk,SSet.comp_const]⟩

lemma vanishesOfContractible {C : Type (u+1)} [Category.{u} C] (F : C ⥤ Site k)
    (P : Cᵒᵖ ⥤ SSet.{u}) (h : ∀ Y, Contractible (P.obj Y)) : Vanishes F P := by
  intro Y s q r a b
  have hi : IsOpenImmersion (arrow (F.map (𝟙 Y))) := by
    rw [F.map_id]
    exact inferInstanceAs (IsOpenImmersion (𝟙 (obj (F.obj Y)).left))
  refine ⟨Y,𝟙 Y,hi,?_,(classes (h _) _ _).elim _ _⟩
  intro x hx
  apply False.elim
  apply hx
  refine ⟨x,?_⟩
  rw [F.map_id]
  rfl

section
open Mot.MappingCore MonoidalClosed
variable {A B C T L M : SSet.{u}}

lemma extensionReflect [A.KanComplex] [B.KanComplex] (f : A ⟶ B)
    (hf : Mot.WeakEquivalence f) (i : L ⟶ M) [Mono i] (a : L ⟶ A) (b : M ⟶ B)
    (h : a ≫ f = i ≫ b) : ∃ d : M ⟶ A, i ≫ d = a := by
  let : MorphismProperty.HasFunctorialFactorization SSet.anodyneExtensions
      (fibrations SSet.{u}) := MotKan.factorization
  let F := MorphismProperty.functorialFactorizationData SSet.anodyneExtensions (fibrations SSet.{u})
  let q := F.factorizationData f
  have : Fibration q.p := (HomotopicalAlgebra.fibration_iff _).mpr q.hp
  have : q.Z.KanComplex := isFibrant_of_fibration q.p
  have w := (MotKan.weakIso f).mp hf
  have ht := MotKan.liftComposite q.i q.p q.hi (by rw [q.fac]; exact w)
  obtain ⟨r,_,hr,_⟩ := MotKan.deform q.i q.hi
  have : HasLiftingProperty i q.p := ht i (show Mono i by infer_instance)
  have sq : CommSq (a ≫ q.i) i q.p b := ⟨by rw [Category.assoc,q.fac,h]⟩
  exact ⟨sq.lift ≫ r,by rw [← Category.assoc,sq.fac_left,Category.assoc,hr,Category.comp_id]⟩

lemma squareExtension [T.KanComplex] [A.KanComplex] [B.KanComplex] [C.KanComplex]
    {j : T ⟶ A} {p : T ⟶ B} {a : A ⟶ C} {b : B ⟶ C} (h : Cartesian j p a b)
    (i : L ⟶ M) [Mono i] (z : L ⟶ T) (u : M ⟶ A) (v : M ⟶ B)
    (hu : i ≫ u = z ≫ j) (hv : i ≫ v = z ≫ p)
    (H : M ⊗ Δ[1] ⟶ C) (h₀ : SSet.ι₀ ≫ H = u ≫ a) (h₁ : SSet.ι₁ ≫ H = v ≫ b)
    (he : (i ▷ Δ[1]) ≫ H = fst _ _ ≫ z ≫ j ≫ a) :
    ∃ d : M ⟶ T, i ≫ d = z := by
  obtain ⟨c,cj,cp,ch,w⟩ := h
  obtain ⟨hk,e,ee⟩ := MotMappingCore.pullbacks a b
  let s : SpanData M a b := ⟨(u,v,(β_ _ _).hom ≫ H),h₀,h₁⟩
  let d := (e M).symm s
  have de := (ee M d).symm.trans (congrArg Subtype.val ((e M).apply_symm_apply s))
  have du : d ≫ first _ _ ≫ fst _ _ = u := congrArg Prod.fst de
  have dv : d ≫ first _ _ ≫ snd _ _ = v := congrArg (fun t => t.2.1) de
  have dh : uncurry (d ≫ second _ _) = (β_ _ _).hom ≫ H := congrArg (fun t => t.2.2) de
  apply extensionReflect c w i z d
  apply (e L).injective
  apply Subtype.ext
  rw [ee,ee,Category.assoc,Category.assoc,Category.assoc,Category.assoc,Category.assoc,
    Category.assoc,cj,cp,du,dv,hu,hv,uncurry_natural_left,ch,uncurry_natural_left,dh]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact congrArg ((β_ _ _).hom ≫ ·) he.symm
end

section
variable {M C E : SSet.{u}} (D : M.Subcomplex)

/-- Boundary of a homotopy between two proposed fillers, fixed on D. -/
def rim {u v : M ⟶ C} {z : (D : SSet) ⟶ C} (hu : D.ι ≫ u = z) (hv : D.ι ≫ v = z) :
    (D.unionProd (SSet.boundary 1) : SSet) ⟶ C :=
  (SSet.Subcomplex.unionProd.pushoutObjObj D (SSet.boundary 1)).isPushout.desc
    (MotKan.both u v) (fst _ _ ≫ z) (by
      apply MotKan.both_ext
      · exact hu
      · exact hv)

lemma rimLift {u v : M ⟶ C} {z : (D : SSet) ⟶ C} (hu : D.ι ≫ u = z) (hv : D.ι ≫ v = z)
    (f : C ⟶ E) (H : M ⊗ Δ[1] ⟶ E)
    (e : (D.unionProd (SSet.boundary 1)).ι ≫ H = rim D hu hv ≫ f) :
    SSet.ι₀ ≫ H = u ≫ f ∧ SSet.ι₁ ≫ H = v ≫ f ∧
      (D.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ z ≫ f := by
  let t := SSet.Subcomplex.unionProd.pushoutObjObj D (SSet.boundary 1)
  change t.ι ≫ H = _ at e
  have a : M ◁ ∂Δ[1].ι ≫ H = MotKan.both u v ≫ f := by
    change (curriedTensor SSet |>.obj M).map _ ≫ _ = _
    rw [← t.inl_ι, Category.assoc, e, ← Category.assoc]
    unfold rim t
    rw [IsPushout.inl_desc]
  refine ⟨congrArg (MotKan.ins M 0 ≫ ·) a,congrArg (MotKan.ins M 1 ≫ ·) a,?_⟩
  change ((curriedTensor SSet).map D.ι).app _ ≫ H = _
  rw [← t.inr_ι, Category.assoc, e, ← Category.assoc]
  unfold rim t
  rw [IsPushout.inr_desc, Category.assoc]
end

section
variable {M : SSet.{u}} [M.Finite]

omit [M.Finite] in
lemma extendContractible {E : SSet.{u}} (h : Contractible E)
    (D : M.Subcomplex) (z : (D : SSet) ⟶ E) : ∃ d : M ⟶ E, D.ι ≫ d = z := by
  have : HasLiftingProperty D.ι (terminal.from E) :=
    contractibleLifts h _ (show Mono D.ι by infer_instance)
  have s : CommSq z D.ι (terminal.from E) (terminal.from M) := ⟨by subsingleton⟩
  exact ⟨s.lift,s.fac_left⟩

lemma localExtension {J : Type (u+1)} [Category.{u} J] [EssentiallySmall.{u} J]
    [IsFiltered J] {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (h : Contractible c.pt) (D : M.Subcomplex) {j : J} (z : (D : SSet) ⟶ F.obj j) :
    ∃ (l : J) (r : j ⟶ l) (d : M ⟶ F.obj l), D.ι ≫ d = z ≫ F.map r := by
  have := (isCardinalFiltered_aleph0_iff.{u} J).mpr inferInstance
  have := Cardinal.fact_isRegular_aleph0.{u}
  obtain ⟨d,e⟩ := extendContractible h D (z ≫ c.ι.app j)
  obtain ⟨i,b,hb⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{u} hc d
  obtain ⟨l,u,v,w⟩ := IsCardinalPresentable.exists_eq_of_isColimit Cardinal.aleph0.{u} hc
    (D.ι ≫ b) z (by rw [Category.assoc,hb,e])
  exact ⟨l,v,b ≫ F.map u,by rw [← Category.assoc,w]⟩

lemma onNeighborhood {Y : Site k} (x : (obj Y).left)
    [EssentiallySmall.{u} (Neighborhood x)] [IsCofiltered (Neighborhood x)]
    {C : Type (u+1)} [Category.{u} C] (G : Neighborhood x ⥤ C)
    (P : Cᵒᵖ ⥤ SSet.{u})
    (h : Contractible (colimit ((equivSmallModel (Neighborhood x)).inverse.op ⋙ G.op ⋙ P)))
    (D : M.Subcomplex) (A : Neighborhood x)
    (z : (D : SSet) ⟶ P.obj (op (G.obj A))) :
    ∃ (B : Neighborhood x) (r : B ⟶ A) (d : M ⟶ P.obj (op (G.obj B))),
      D.ι ≫ d = z ≫ P.map (G.map r).op := by
  let I := (equivSmallModel (Neighborhood x)).inverse.op
  let F := G.op ⋙ P
  have hc := (Functor.Final.isColimitExtendCoconeEquiv I (G := F) _).symm
    (colimit.isColimit (I ⋙ F))
  obtain ⟨l,r,d,w⟩ := localExtension hc h D (j := op A) z
  exact ⟨l.unop,r.unop,d,w⟩
end

/- Work on the full smooth slice, so a scheme-theoretic cut can be used
without making a new choice of skeleton representatives at each step. -/
namespace FullSlice
variable {T : Sm k}
abbrev base (Y : Over T) : SchemeOverRing k := Y.left.obj
abbrev mor {Y Z : Over T} (f : Y ⟶ Z) : base Y ⟶ base Z := f.left.hom
variable {Y Z W : Over T}

lemma ext {f g : Y ⟶ Z} (h : mor f = mor g) : f = g :=
  Over.OverMorphism.ext (ObjectProperty.hom_ext _ h)

def liftObj (Y : Over T) {L : SchemeOverRing k} (l : L ⟶ base Y) (hl : smProperty k L) :
    Over T :=
  Over.mk (show (⟨L,hl⟩ : Sm k) ⟶ T from ObjectProperty.homMk (l ≫ Y.hom.hom))

def liftMap (Y : Over T) {L : SchemeOverRing k} (l : L ⟶ base Y) (hl : smProperty k L) :
    liftObj Y l hl ⟶ Y :=
  Over.homMk (ObjectProperty.homMk l) rfl

def triangle (f : Y ⟶ W) (g : Z ⟶ W) (l : base Y ⟶ base Z)
    (h : l ≫ mor g = mor f) : Y ⟶ Z :=
  Over.homMk (ObjectProperty.homMk l) (by
    rw [← Over.w g, ← Category.assoc, ← Over.w f]
    have e : (ObjectProperty.homMk l : Y.left ⟶ Z.left) ≫ g.left = f.left :=
      ObjectProperty.hom_ext _ h
    rw [e])

variable (P : (Over T)ᵒᵖ ⥤ SSet.{u}) {M : SSet.{u}} (D : M.Subcomplex)

def Solved (z : (D : SSet) ⟶ P.obj (op Y)) (f : Z ⟶ Y) : Prop :=
  ∃ d : M ⟶ P.obj (op Z), D.ι ≫ d = z ≫ P.map f.op

def solutions (z : (D : SSet) ⟶ P.obj (op Y)) : Sieve (base Y).left where
  arrows B t := ∃ (A : Over T) (f : A ⟶ Y) (g : B ⟶ (base A).left),
    g ≫ (mor f).left = t ∧ Solved P D z f
  downward_closed := by
    rintro A B t ⟨L,f,g,rfl,h⟩ q
    exact ⟨L,f,q ≫ g,Category.assoc _ _ _,h⟩

lemma solutions_iff (z : (D : SSet) ⟶ P.obj (op Y)) (f : Z ⟶ Y) :
    solutions P D z (mor f).left ↔ Solved P D z f := by
  constructor
  · rintro ⟨A,g,l,e,d,hd⟩
    let m : base Z ⟶ base A := Over.homMk l (by
      rw [← Over.w (mor g),← Category.assoc,e,Over.w])
    let r := triangle f g m (Over.OverMorphism.ext e)
    have w : r ≫ g = f := ext (Over.OverMorphism.ext e)
    refine ⟨d ≫ P.map r.op,?_⟩
    rw [← Category.assoc,hd,Category.assoc,← P.map_comp,← op_comp,w]
  · exact fun h => ⟨Z,f,𝟙 _,Category.id_comp _,h⟩

def Test (L : SchemeOverRing k) (S : Sieve L.left) : Prop :=
  ∃ (Y : Over T) (e : base Y = L) (M : SSet.{u}) (_ : M.Finite)
    (D : M.Subcomplex) (z : (D : SSet) ⟶ P.obj (op Y)),
    ∀ (Z : Over T) (f : Z ⟶ Y),
      S ((mor f ≫ eqToHom e).left) ↔ Solved P D z f

lemma testRes {S : Sieve X.left} (hs : Test P X S) (f : U ⟶ X) (hu : smProperty k U) :
    Test P U (S.pullback f.left) := by
  obtain ⟨Y,rfl,N,hn,B,z,h⟩ := hs
  let g := liftMap Y f hu
  refine ⟨_,rfl,N,hn,B,z ≫ P.map g.op,?_⟩
  intro Z a
  have w := h Z (a ≫ g)
  simp only [eqToHom_refl, Category.comp_id, Solved, op_comp, P.map_comp, Category.assoc] at w ⊢
  exact w

def squareLeft (j : U ⟶ X) (p : V ⟶ X) : change j p ⟶ U :=
  Over.homMk (pullback.fst j.left p.left) (by
    change _ = pullback.snd j.left p.left ≫ V.hom
    rw [← Over.w j,← Category.assoc,pullback.condition,Category.assoc,Over.w])

structure Square {L R : Over T} (j : L ⟶ Y) (p : R ⟶ Y) where
  O : Over T
  a : O ⟶ L
  b : O ⟶ R
  w : a ≫ j = b ≫ p
  pb : IsPullback (mor a).left (mor b).left (mor j).left (mor p).left

def mkSquare {L R : Over T} (j : L ⟶ Y) (p : R ⟶ Y)
    (e : Elementary (mor j).left (mor p).left) : Square j p :=
  let h := (squares (mor j) (mor p) (𝟙 _) Y.left.property L.left.property R.left.property
    Y.left.property e).1
  let b := liftMap R (changedMap (mor j) (mor p)) h
  let a := triangle (b ≫ p) j (squareLeft (mor j) (mor p))
    (Over.OverMorphism.ext pullback.condition)
  ⟨_,a,b,ext (Over.OverMorphism.ext pullback.condition),IsPullback.of_hasPullback _ _⟩

/-- The relative extension property used in the density induction. -/
def Fills {T A B C : SSet.{u}} (j : T ⟶ A) (p : T ⟶ B) (a : A ⟶ C) (b : B ⟶ C) :=
  ∀ {M : SSet.{u}} (D : M.Subcomplex) (z : (D : SSet) ⟶ T) (u : M ⟶ A) (v : M ⟶ B),
    D.ι ≫ u = z ≫ j → D.ι ≫ v = z ≫ p → ∀ H : M ⊗ Δ[1] ⟶ C,
    SSet.ι₀ ≫ H = u ≫ a → SSet.ι₁ ≫ H = v ≫ b →
    (D.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ z ≫ j ≫ a → ∃ d : M ⟶ T, D.ι ≫ d = z

structure Descent : Prop where
  kan : ∀ A, (P.obj A).KanComplex
  empty : ∀ Y : Over T, IsEmpty (base Y).left → Contractible (P.obj (op Y))
  cart : ∀ {Y L R : Over T} (j : L ⟶ Y) (p : R ⟶ Y),
    Elementary (mor j).left (mor p).left → ∀ s : Square j p,
      Fills (P.map j.op) (P.map p.op) (P.map s.a.op) (P.map s.b.op)
  covers : ∀ (Y : Over T) (M : SSet.{u}) [M.Finite] (D : M.Subcomplex)
    (z : (D : SSet) ⟶ P.obj (op Y)), ∃ (ι : Type u) (L : ι → Over T) (p : ∀ i, L i ⟶ Y),
      Cover (fun i => (mor (p i)).left) ∧ ∀ i, Solved P D z (p i)

lemma solvedComp {L : Over T} {z : (D : SSet) ⟶ P.obj (op Y)}
    {f : L ⟶ Y} {u : M ⟶ P.obj (op L)} (h : D.ι ≫ u = z ≫ P.map f.op)
    (r : Z ⟶ L) : D.ι ≫ u ≫ P.map r.op = z ≫ P.map (r ≫ f).op := by
  rw [← Category.assoc,h,op_comp,P.map_comp,Category.assoc]

lemma testSolutions [M.Finite] (z : (D : SSet) ⟶ P.obj (op Y)) :
    Test P (base Y) (solutions P D z) := by
  refine ⟨Y,rfl,M,inferInstance,D,z,fun Z f => ?_⟩
  rw [eqToHom_refl,Category.comp_id]
  exact solutions_iff P D z f

lemma obstruction [M.Finite] (h : Descent P) (z : (D : SSet) ⟶ P.obj (op Y))
    {L R : Over T} (j : L ⟶ Y) (p : R ⟶ Y) (e : Elementary (mor j).left (mor p).left)
    (hj : Solved P D z j) (hp : Solved P D z p) :
    ∃ H : Sieve (change (mor j) (mor p)).left, Test P (change (mor j) (mor p)) H ∧
      ∀ c : Cut (mor j) (mor p), H c.onOverlap → Solved P D z (liftMap Y c.i c.hb) := by
  obtain ⟨u,hu⟩ := hj
  obtain ⟨v,hv⟩ := hp
  let s := mkSquare j p e
  have ha := solvedComp P D hu s.a
  have hb := solvedComp P D hv s.b
  rw [← s.w] at hb
  let d := rim D ha hb
  refine ⟨solutions P _ d,testSolutions P _ d,?_⟩
  intro c hc
  let i := liftMap Y c.i c.hb
  let a := liftMap (liftObj Y c.i c.hb) c.a c.hl
  let b := liftMap (liftObj Y c.i c.hb) c.b c.hr
  let t := mkSquare a b c.el
  let l := triangle (a ≫ i) j c.l c.wl
  let r := triangle (b ≫ i) p c.r c.wr
  have wl : l ≫ j = a ≫ i := ext c.wl
  have wr : r ≫ p = b ≫ i := ext c.wr
  let m : base t.O ⟶ base s.O := Over.homMk c.onOverlap (by
    change c.onOverlap ≫ pullback.snd (mor j).left (mor p).left ≫ (base R).hom =
      pullback.snd c.a.left c.b.left ≫ c.right.hom
    rw [← Category.assoc,Cut.onOverlap,pullback.lift_snd,Category.assoc,Over.w])
  let g := triangle (t.b ≫ r) s.b m (Over.OverMorphism.ext (pullback.lift_snd ..))
  have ga : g ≫ s.a = t.a ≫ l := ext (Over.OverMorphism.ext (pullback.lift_fst ..))
  have gb : g ≫ s.b = t.b ≫ r := ext (Over.OverMorphism.ext (pullback.lift_snd ..))
  obtain ⟨H,hH⟩ := (solutions_iff P _ d g).mp hc
  obtain ⟨h₀,h₁,he⟩ := rimLift D ha hb (P.map g.op) H hH
  apply h.cart a b c.el t D _ (u ≫ P.map l.op) (v ≫ P.map r.op)
    _ _ H
  · rw [Category.assoc,← P.map_comp,← op_comp,ga,op_comp,P.map_comp] at h₀
    simpa only [Category.assoc] using h₀
  · rw [Category.assoc,← P.map_comp,← op_comp,gb,op_comp,P.map_comp] at h₁
    simpa only [Category.assoc] using h₁
  · simp only [Category.assoc,← P.map_comp,← op_comp,← Category.assoc g,ga,wl] at he ⊢
    exact he
  · rw [solvedComp P D hu l,wl,op_comp,P.map_comp,Category.assoc]
  · rw [solvedComp P D hv r,wr,op_comp,P.map_comp,Category.assoc]

def family (h : Descent P) : Problems k where
  test := Test P
  res := fun _ hs f hu => testRes P hs f hu
  empty := by
    rintro X S _ ⟨Y,rfl,N,hn,B,z,hs⟩ he
    have a := hs Y (𝟙 _)
    rw [eqToHom_refl,Category.comp_id] at a
    exact a.mpr (extendContractible (h.empty _ he) B _)
  cover := by
    rintro X S _ ⟨Y,rfl,N,hn,B,z,hs⟩
    obtain ⟨ι,L,p,hc,hp⟩ := h.covers Y N B z
    refine ⟨ι,fun i => base (L i),fun i => mor (p i),fun i => (L i).left.property,hc,?_⟩
    intro i
    simpa only [eqToHom_refl,Category.comp_id] using (hs _ _).mpr (hp i)
  obstruction := by
    rintro X U V S _ hu hv ⟨Y,rfl,N,hn,B,z,hs⟩ j p e sj sp
    simp only [eqToHom_refl,Category.comp_id] at hs
    obtain ⟨H,hH,gl⟩ := obstruction P B h z (liftMap Y j hu) (liftMap Y p hv) e
      ((hs _ _).mp sj) ((hs _ _).mp sp)
    exact ⟨H,hH,fun c hc => (hs _ (liftMap Y c.i c.hb)).mpr (gl c hc)⟩

theorem contractible (h : Descent P) (Y : Over T) : Contractible (P.obj (op Y)) := by
  intro n z
  have e := (family P h).solve Y.left.property (testSolutions P (SSet.boundary n) z)
  have w := (solutions_iff P (SSet.boundary n) z (𝟙 Y)).mp e
  simpa only [Solved,op_id,P.map_id,Category.comp_id] using w

end FullSlice

section
variable {A B C A' B' C' : Scheme.{u}}

lemma elementaryIso {j : A ⟶ C} {p : B ⟶ C} {l : A' ⟶ C'} {r : B' ⟶ C'}
    (h : Elementary j p) (a : A' ≅ A) (b : B' ≅ B) (c : C' ≅ C)
    (e : a.hom ≫ j = l ≫ c.hom) (f : b.hom ≫ p = r ≫ c.hom) : Elementary l r := by
  have hj := h.1
  have hp := h.2.1
  refine ⟨by rw [show l = (a.hom ≫ j) ≫ c.inv by rw [e,Category.assoc,Iso.hom_inv_id,Category.comp_id]]; infer_instance,
    by rw [show r = (b.hom ≫ p) ≫ c.inv by rw [f,Category.assoc,Iso.hom_inv_id,Category.comp_id]]; infer_instance,?_⟩
  intro T _ t ht
  have hi := h.2.2 T (t ≫ c.hom) (by
    rintro x ⟨y,hy⟩
    apply ht x
    refine ⟨a.inv y, c.hom.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,← e,← Scheme.Hom.comp_apply,Iso.inv_hom_id_assoc]
    exact hy)
  let i := pullback.fst p (t ≫ c.hom) ≫ b.inv
  have pb : IsPullback i (pullback.snd p (t ≫ c.hom)) r t :=
    (IsPullback.of_hasPullback _ _).of_iso' (Iso.refl _) b (Iso.refl _) c
      (by simp [i]) (by simp) f (by simp)
  rw [← pb.isoPullback_inv_snd]
  infer_instance
end

namespace FullSlice
variable {T : Site k}

abbrev eqv (T : Site k) := Over.postEquiv (X := T) (skeletonEquivalence (Sm k))
abbrev G (T : Site k) := (eqv T).inverse
abbrev rep (Y : Over ((fromSkeleton _).obj T)) :
    (obj ((G T).obj Y).left).left ≅ (base Y).left :=
  ((smProperty k).ι ⋙ Over.forget _).mapIso (fromSkeletonToSkeletonIso Y.left)

lemma rep_nat {Y Z : Over ((fromSkeleton _).obj T)} (f : Y ⟶ Z) :
    (rep Y).hom ≫ (mor f).left = arrow ((G T).map f).left ≫ (rep Z).hom := by
  let F := (smProperty k).ι ⋙ Over.forget _
  exact congrArg F.map ((skeletonEquivalence (Sm k)).counitIso.hom.naturality f.left).symm |>.trans
    (F.map_comp _ _)

open private liftField from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSite
variable (P : (Over T)ᵒᵖ ⥤ SSet.{u})

def Local : Prop :=
  ∀ (Y : Over T) (M : SSet.{u}) [M.Finite] (D : M.Subcomplex)
    (z : (D : SSet) ⟶ P.obj (op Y)) (x : (obj Y.left).left),
    ∃ (L : Over T) (p : L ⟶ Y), Etale (arrow p.left) ∧
      (∃ a, a ≫ arrow p.left = (obj Y.left).left.fromSpecResidueField x) ∧
      ∃ d : M ⟶ P.obj (op L), D.ι ≫ d = z ≫ P.map p.op

lemma localRep (h : Local P) (Y : Over ((fromSkeleton _).obj T))
    (M : SSet.{u}) [M.Finite] (D : M.Subcomplex)
    (z : (D : SSet) ⟶ P.obj (op ((G T).obj Y))) (x : (base Y).left) :
    ∃ (L : Over ((fromSkeleton _).obj T)) (p : L ⟶ Y), Etale (mor p).left ∧
      (∃ a, a ≫ (mor p).left = (base Y).left.fromSpecResidueField x) ∧
      Solved ((G T).op ⋙ P) D z p := by
  obtain ⟨y,b,hb⟩ := liftField ((base Y).left.fromSpecResidueField x ≫ (rep Y).inv)
  obtain ⟨A,f,hf,⟨a,ha⟩,d,hd⟩ := h _ _ D z y
  let L := (eqv T).functor.obj A
  let e : (G T).obj L ≅ A := ((eqv T).unitIso.app A).symm
  let p := (G T).preimage (e.hom ≫ f)
  have hp : (G T).map p = e.hom ≫ f := (G T).map_preimage _
  let i := (Over.forget T ⋙ forgetSite k ⋙ Over.forget _).mapIso e
  have w : (rep L).hom ≫ (mor p).left = i.hom ≫ arrow f.left ≫ (rep Y).hom := by
    rw [rep_nat,hp,Over.comp_left,compArrow,Category.assoc]
    rfl
  refine ⟨L,p,?_,⟨b ≫ a ≫ i.inv ≫ (rep L).hom,?_⟩,d ≫ P.map e.hom.op,?_⟩
  · rw [← Iso.inv_hom_id_assoc (rep L) (mor p).left,w]
    infer_instance
  · rw [Category.assoc,Category.assoc,Category.assoc,w,Iso.inv_hom_id_assoc,
      ← Category.assoc a,ha,← Category.assoc b,hb,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  · change _ = z ≫ P.map ((G T).map p).op
    rw [hp,op_comp,P.map_comp,← Category.assoc,hd,Category.assoc]

structure FillExcisive : Prop where
  kan : ∀ A, (P.obj A).KanComplex
  empty : ∀ Y : Over T, IsEmpty (obj Y.left).left → Contractible (P.obj (op Y))
  cart : ∀ {Y L R O : Over T} (j : L ⟶ Y) (p : R ⟶ Y) (a : O ⟶ L) (b : O ⟶ R),
    Elementary (arrow j.left) (arrow p.left) →
    IsPullback (arrow a.left) (arrow b.left) (arrow j.left) (arrow p.left) →
    Fills (P.map j.op) (P.map p.op) (P.map a.op) (P.map b.op)

lemma fillExcisive (h : Excisive (Over.forget T) P) : FillExcisive P where
  kan := h.1
  empty := h.2.1
  cart := by
    intro Y L R O j p a b e pb M D
    have := h.1
    exact squareExtension (h.2.2 j p a b e pb) D.ι

lemma descent (h : FillExcisive P) (hl : Local P) :
    Descent ((G T).op ⋙ P) where
  kan _ := h.kan _
  empty Y he := h.empty _ ⟨fun x => he.false ((rep Y).hom x)⟩
  cart j p e s := h.cart ((G T).map j) ((G T).map p) ((G T).map s.a) ((G T).map s.b)
    (elementaryIso e (rep _) (rep _) (rep _) (rep_nat j) (rep_nat p))
    (s.pb.of_iso' (rep _) (rep _) (rep _) (rep _) (rep_nat _) (rep_nat _) (rep_nat _) (rep_nat _))
  covers := by
    intro Y M _ D z
    choose L p et mark sol using localRep P hl Y M D z
    exact ⟨_,L,p,⟨et,fun x => ⟨x,mark x⟩⟩,sol⟩

lemma siteContractible (h : FillExcisive P) (hl : Local P) (Y : Over T) :
    Contractible (P.obj (op Y)) := by
  let e := P.mapIso ((eqv T).unitIso.app Y).op
  intro n z
  obtain ⟨d,hd⟩ := contractible _ (descent P h hl) ((eqv T).functor.obj Y) n (z ≫ e.inv)
  exact ⟨d ≫ e.hom,by rw [← Category.assoc,hd,Category.assoc,Iso.inv_hom_id,Category.comp_id]⟩
end FullSlice

theorem slice : Expected.slice.{u} := by
  intro k _ _ T P h hg
  suffices hc : ∀ Y, Contractible (P.obj Y) from
    ⟨vanishesOfContractible _ _ hc,hc⟩
  intro Y
  apply FullSlice.siteContractible P (FullSlice.fillExcisive P h) _ Y.unop
  intro Z M _ D z x
  have := (filtered x).2
  let A := center x
  let a : (marked Z x).obj A ⟶ Z := Over.homMk A.p rfl
  obtain ⟨B,r,d,e⟩ := onNeighborhood x (marked Z x) P (hg Z x) D A (z ≫ P.map a.op)
  let p := (marked Z x).map r ≫ a
  have w : p.left = B.p := r.over
  exact ⟨_,p,by rw [w]; exact B.et,⟨B.mark,by rw [w]; exact B.fac⟩,d,
    by rw [e,Category.assoc,← P.map_comp,← op_comp]⟩

theorem global : Expected.global.{u} := by
  intro k _ _ P h hg
  suffices hc : ∀ Y, Contractible (P.obj Y) from
    ⟨vanishesOfContractible _ _ hc,hc⟩
  intro Y
  let T := Y.unop
  let Q := (Over.forget T).op ⋙ P
  have hq : Excisive (Over.forget T) Q :=
    ⟨fun _ => h.1 _,fun _ => h.2.1 _,fun j p a b => h.2.2 j.left p.left a.left b.left⟩
  apply FullSlice.siteContractible Q (FullSlice.fillExcisive Q hq) _ (Over.mk (𝟙 T))
  intro Z M _ D z x
  have := (filtered x).2
  obtain ⟨B,r,d,e⟩ := onNeighborhood x (forgetN x) P (hg Z.left x) D (center x) z
  let p : Over.mk (B.p ≫ Z.hom) ⟶ Z := Over.homMk B.p rfl
  refine ⟨_,p,B.et,⟨B.mark,B.fac⟩,d,?_⟩
  have w : r.hom = B.p := by
    simpa only [center,Category.comp_id] using r.over
  change D.ι ≫ d = z ≫ P.map r.hom.op at e
  rw [w] at e
  exact e

open MonoidalClosed Mot.MappingCore MotMappingCore
section
variable {A B E M : SSet.{u}}
lemma extendRelative [A.KanComplex] [B.KanComplex] (f : A ⟶ B)
    (hf : Mot.WeakEquivalence f) (D : M.Subcomplex)
    (a : (D : SSet) ⟶ A) (b : M ⟶ B) (e : a ≫ f = D.ι ≫ b) :
    ∃ (d : M ⟶ A) (K : M ⊗ Δ[1] ⟶ B), D.ι ≫ d = a ∧
      SSet.ι₀ ≫ K = b ∧ SSet.ι₁ ≫ K = d ≫ f ∧
      (D.ι ▷ Δ[1]) ≫ K = fst _ _ ≫ a ≫ f := by
  let : MorphismProperty.HasFunctorialFactorization SSet.anodyneExtensions
      (fibrations SSet.{u}) := MotKan.factorization
  let F := MorphismProperty.functorialFactorizationData SSet.anodyneExtensions (fibrations SSet.{u})
  let q := F.factorizationData f
  have : Fibration q.p := (HomotopicalAlgebra.fibration_iff _).mpr q.hp
  have : q.Z.KanComplex := isFibrant_of_fibration q.p
  have ht := MotKan.liftComposite q.i q.p q.hi (by rw [q.fac]; exact (MotKan.weakIso f).mp hf)
  obtain ⟨r,H,hr,h₀,h₁,hH⟩ := MotKan.deform q.i q.hi
  have : HasLiftingProperty D.ι q.p := ht _ (show Mono D.ι by infer_instance)
  have sq : CommSq (a ≫ q.i) D.ι q.p b := ⟨by rw [Category.assoc,q.fac,e]⟩
  refine ⟨sq.lift ≫ r,(sq.lift ▷ Δ[1]) ≫ H ≫ q.p,?_,?_,?_,?_⟩
  · rw [← Category.assoc,sq.fac_left,Category.assoc,hr,Category.comp_id]
  · rw [SSet.ι₀_comp_assoc,← Category.assoc SSet.ι₀,h₀,Category.id_comp,sq.fac_right]
  · rw [SSet.ι₁_comp_assoc,← Category.assoc SSet.ι₁,h₁,Category.assoc,Category.assoc,q.fac]
  · rw [← Category.assoc,← comp_whiskerRight,sq.fac_left,comp_whiskerRight,Category.assoc,
      ← Category.assoc (q.i ▷ _) H,hH,Category.assoc,q.fac]
    rfl

def traceOf {A B : SSet.{u}} {f g : A ⟶ B} (z : M ⟶ paths f g) : M ⊗ Δ[1] ⟶ B :=
  (β_ _ _).hom ≫ uncurry (z ≫ second _ _)

lemma trPre {N : SSet.{u}} {f g : A ⟶ B} (z : M ⟶ paths f g) (i : N ⟶ M) :
    traceOf (i ≫ z) = (i ▷ Δ[1]) ≫ traceOf z := by
  unfold traceOf
  rw [Category.assoc,uncurry_natural_left]
  rfl

lemma trEnds {f g : A ⟶ B} (z : M ⟶ paths f g) :
    SSet.ι₀ ≫ traceOf z = z ≫ first _ _ ≫ f ∧ SSet.ι₁ ≫ traceOf z = z ≫ first _ _ ≫ g :=
  condition z

lemma trExt {f g : A ⟶ B} {z w : M ⟶ paths f g}
    (a : z ≫ first _ _ = w ≫ first _ _) (h : traceOf z = traceOf w) : z = w :=
  over_ext a (uncurry_injective ((cancel_epi (β_ _ _).hom).mp h))

def pathOf {f g : A ⟶ B} (a : M ⟶ A) (H : M ⊗ Δ[1] ⟶ B)
    (h : SSet.ι₀ ≫ H = a ≫ f) (k : SSet.ι₁ ≫ H = a ≫ g) : M ⟶ paths f g :=
  makePath a ((β_ _ _).hom ≫ H) ⟨h,k⟩

lemma trPath {f g : A ⟶ B} (a : M ⟶ A) (H : M ⊗ Δ[1] ⟶ B) (h k) :
    traceOf (pathOf (f := f) (g := g) a H h k) = H := by
  change (β_ _ _).hom ≫ uncurry (curry ((β_ _ _).hom ≫ H)) = _
  rw [uncurry_curry]
  rfl
end

section
variable {A B C E M : SSet.{u}}
abbrev HF (f : A ⟶ B) (y : Vertex B) := paths f (SSet.const y)
abbrev proj (f : A ⟶ B) (y : Vertex B) : HF f y ⟶ A := first _ _

lemma trEnd {f : A ⟶ B} {y : Vertex B} (z : M ⟶ HF f y) :
    SSet.ι₁ ≫ traceOf z = SSet.const y := by
  rw [(trEnds z).2,SSet.comp_const,SSet.comp_const]

lemma reflectPath [B.KanComplex] [C.KanComplex] (n : B ⟶ C) (hn : Mot.WeakEquivalence n)
    (D : M.Subcomplex) (a b : M ⟶ B) (K : (D : SSet) ⊗ Δ[1] ⟶ B)
    (h : SSet.ι₀ ≫ K = D.ι ≫ a) (k : SSet.ι₁ ≫ K = D.ι ≫ b)
    (H : M ⊗ Δ[1] ⟶ C) (ha : SSet.ι₀ ≫ H = a ≫ n) (hb : SSet.ι₁ ≫ H = b ≫ n)
    (he : (D.ι ▷ Δ[1]) ≫ H = K ≫ n) :
    ∃ L : M ⊗ Δ[1] ⟶ B, SSet.ι₀ ≫ L = a ∧ SSet.ι₁ ≫ L = b ∧ (D.ι ▷ Δ[1]) ≫ L = K := by
  let t := SSet.Subcomplex.unionProd.pushoutObjObj D (SSet.boundary 1)
  have w : (D.ι ▷ (∂Δ[1] : SSet)) ≫ MotKan.both a b = (D : SSet) ◁ ∂Δ[1].ι ≫ K := by
    apply MotKan.both_ext
    · exact h.symm
    · exact k.symm
  let u := t.isPushout.desc _ _ w
  have wu : u ≫ n = t.ι ≫ H := by
    apply t.isPushout.hom_ext
    · unfold u
      rw [← Category.assoc,IsPushout.inl_desc,← Category.assoc,t.inl_ι]
      apply MotKan.both_ext
      · exact ha.symm
      · exact hb.symm
    · unfold u
      rw [← Category.assoc,IsPushout.inr_desc,← Category.assoc,t.inr_ι]
      exact he.symm
  have : Mono t.ι := inferInstanceAs (Mono (D.unionProd (SSet.boundary 1)).ι)
  obtain ⟨L,hL⟩ := extensionReflect n hn t.ι u H wu
  have a' : M ◁ ∂Δ[1].ι ≫ L = MotKan.both a b := by
    change (curriedTensor SSet |>.obj M).map _ ≫ _ = _
    rw [← t.inl_ι,Category.assoc,hL]
    exact t.isPushout.inl_desc _ _ w
  refine ⟨L,congrArg (MotKan.ins _ 0 ≫ ·) a',congrArg (MotKan.ins _ 1 ≫ ·) a',?_⟩
  change ((curriedTensor SSet).map D.ι).app _ ≫ L = _
  rw [← t.inr_ι,Category.assoc,hL]
  exact t.isPushout.inr_desc _ _ w

lemma extendFiber [A.KanComplex] [B.KanComplex] [E.KanComplex] [C.KanComplex]
    {f : A ⟶ B} {y : Vertex B} (m : A ⟶ E) (n : B ⟶ C)
    (hm : Mot.WeakEquivalence m) (hn : Mot.WeakEquivalence n)
    (g : E ⟶ C) (w : m ≫ g = f ≫ n)
    (D : M.Subcomplex) (z : (D : SSet) ⟶ HF f y)
    (b : M ⟶ E) (H : M ⊗ Δ[1] ⟶ C)
    (hb : D.ι ≫ b = z ≫ proj f y ≫ m)
    (h₀ : SSet.ι₀ ≫ H = b ≫ g) (h₁ : SSet.ι₁ ≫ H = SSet.const y ≫ n)
    (he : (D.ι ▷ Δ[1]) ≫ H = traceOf z ≫ n) :
    ∃ d : M ⟶ HF f y, D.ι ≫ d = z := by
  obtain ⟨a,K,ha,k₀,k₁,ke⟩ := extendRelative m hm D (z ≫ proj f y) b
    (by rw [hb,Category.assoc])
  obtain ⟨R,r₀,r₁,re⟩ := MotKan.moveStart D H (K ≫ g)
    (by rw [← Category.assoc,k₀,h₀]) (by
      rw [← Category.assoc,ke,h₀,← Category.assoc D.ι,hb]; simp only [Category.assoc])
  obtain ⟨L,l₀,l₁,le⟩ := reflectPath n hn D (a ≫ f) (SSet.const y) (traceOf z)
    (by rw [← Category.assoc,ha]; exact (trEnds z).1)
    (by rw [trEnd,SSet.comp_const]) R
    (by rw [r₀,← Category.assoc,k₁,Category.assoc,w,Category.assoc])
    (r₁.trans h₁) (re.trans he)
  have l : SSet.ι₁ ≫ L = a ≫ SSet.const y := by rw [l₁,SSet.comp_const]
  refine ⟨pathOf a L l₀ l,trExt ?_ ?_⟩
  · exact ha
  · rw [trPre,trPath,le]
end

section
variable {A B C E F M : SSet.{u}}

def hfMap {f : A ⟶ B} {g : C ⟶ E} {x : Vertex B} {y : Vertex E}
    (a : A ⟶ C) (b : B ⟶ E) (h : f ≫ b = a ≫ g) (k : b.app _ x = y) :
    HF f x ⟶ HF g y :=
  pathOf (proj f x ≫ a) (traceOf (𝟙 (HF f x)) ≫ b)
    (by rw [← Category.assoc,(trEnds _).1,Category.id_comp,Category.assoc,h,Category.assoc])
    (by rw [← Category.assoc,trEnd,SSet.const_comp,k,SSet.comp_const])

lemma hfProj {f : A ⟶ B} {g : C ⟶ E} {x : Vertex B} {y : Vertex E}
    (a : A ⟶ C) (b : B ⟶ E) (h : f ≫ b = a ≫ g) (k : b.app _ x = y)
    (d : M ⟶ HF f x) : (d ≫ hfMap a b h k) ≫ proj g y = (d ≫ proj f x) ≫ a := rfl

lemma hfTrace {f : A ⟶ B} {g : C ⟶ E} {x : Vertex B} {y : Vertex E}
    (a : A ⟶ C) (b : B ⟶ E) (h : f ≫ b = a ≫ g) (k : b.app _ x = y)
    (d : M ⟶ HF f x) : traceOf (d ≫ hfMap a b h k) = traceOf d ≫ b := by
  rw [trPre,hfMap,trPath,← Category.assoc,← trPre,Category.comp_id]

abbrev left (a : A ⟶ C) (b : B ⟶ C) : pathPullback a b ⟶ A := first _ _ ≫ fst _ _
abbrev right (a : A ⟶ C) (b : B ⟶ C) : pathPullback a b ⟶ B := first _ _ ≫ snd _ _
abbrev track {a : A ⟶ C} {b : B ⟶ C} (d : M ⟶ pathPullback a b) :=
  traceOf (f := fst A B ≫ a) (g := snd A B ≫ b) d

lemma trackPre {a : A ⟶ C} {b : B ⟶ C} (d : M ⟶ pathPullback a b) (i : E ⟶ M) :
    track (i ≫ d) = (i ▷ Δ[1]) ≫ track d := trPre _ _

lemma spanExt {a : A ⟶ C} {b : B ⟶ C} {d e : M ⟶ pathPullback a b}
    (l : d ≫ left a b = e ≫ left a b) (r : d ≫ right a b = e ≫ right a b)
    (h : track d = track e) : d = e :=
  trExt (CartesianMonoidalCategory.hom_ext _ _ l r) h

def spanOf {a : A ⟶ C} {b : B ⟶ C} (l : M ⟶ A) (r : M ⟶ B) (H : M ⊗ Δ[1] ⟶ C)
    (h : SSet.ι₀ ≫ H = l ≫ a) (k : SSet.ι₁ ≫ H = r ≫ b) : M ⟶ pathPullback a b :=
  pathOf (CartesianMonoidalCategory.lift l r) H h k

lemma spanTrack {a : A ⟶ C} {b : B ⟶ C} (l : M ⟶ A) (r : M ⟶ B) (H : M ⊗ Δ[1] ⟶ C)
    (h : SSet.ι₀ ≫ H = l ≫ a) (k : SSet.ι₁ ≫ H = r ≫ b) :
    track (spanOf l r H h k) = H := trPath _ _ _ _

structure Comparison (j : M ⟶ A) (p : M ⟶ B) (a : A ⟶ C) (b : B ⟶ C) where
  m : M ⟶ pathPullback a b
  l : m ≫ left a b = j
  r : m ≫ right a b = p
  t : track m = fst _ _ ≫ j ≫ a
  w : Mot.WeakEquivalence m

lemma comparison {j : M ⟶ A} {p : M ⟶ B} {a : A ⟶ C} {b : B ⟶ C}
    (h : Cartesian j p a b) : Nonempty (Comparison j p a b) := by
  obtain ⟨m,l,r,t,w⟩ := h
  refine ⟨m,l,r,?_,w⟩
  unfold track traceOf
  rw [t]
  rfl
end

section
variable {A B C A' B' C' T T' M : SSet.{u}}
  {j : T ⟶ A} {p : T ⟶ B} {a : A ⟶ C} {b : B ⟶ C}
  {j' : T' ⟶ A'} {p' : T' ⟶ B'} {a' : A' ⟶ C'} {b' : B' ⟶ C'}
  {f : T ⟶ T'} {l : A ⟶ A'} {r : B ⟶ B'} {s : C ⟶ C'}
  (hj : f ≫ j' = j ≫ l) (hp : f ≫ p' = p ≫ r)
  (ha : l ≫ a' = a ≫ s) (hb : r ≫ b' = b ≫ s)

def pushSpan (l : A ⟶ A') (r : B ⟶ B') (s : C ⟶ C')
    (ha : l ≫ a' = a ≫ s) (hb : r ≫ b' = b ≫ s) :
    pathPullback a b ⟶ pathPullback a' b' :=
  spanOf (left a b ≫ l) (right a b ≫ r) (track (𝟙 (pathPullback a b)) ≫ s)
    (by rw [← Category.assoc,Category.assoc (left _ _),ha]
        exact congrArg (· ≫ s) (trEnds (f := fst A B ≫ a) (g := snd A B ≫ b)
          (𝟙 (pathPullback a b))).1)
    (by rw [← Category.assoc,Category.assoc (right _ _),hb]
        exact congrArg (· ≫ s) (trEnds (f := fst A B ≫ a) (g := snd A B ≫ b)
          (𝟙 (pathPullback a b))).2)

lemma pushTrack (d : M ⟶ pathPullback a b) (ha : l ≫ a' = a ≫ s) (hb : r ≫ b' = b ≫ s) :
    track (d ≫ pushSpan l r s ha hb) = track d ≫ s := by
  rw [trackPre,pushSpan,spanTrack,← Category.assoc,← trackPre,Category.comp_id]

include hj hp ha hb in
lemma pushComm (m : Comparison j p a b) (n : Comparison j' p' a' b') :
    m.m ≫ pushSpan l r s ha hb = f ≫ n.m := by
  apply spanExt
  · change (m.m ≫ left _ _) ≫ l = _
    rw [m.l,Category.assoc,n.l,hj]
  · change (m.m ≫ right _ _) ≫ r = _
    rw [m.r,Category.assoc,n.r,hp]
  · rw [pushTrack,m.t,trackPre,n.t]
    change _ = fst _ _ ≫ (f ≫ j') ≫ a'
    rw [hj,Category.assoc,Category.assoc,Category.assoc,ha]

def exchange (M : SSet.{u}) : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ (M ⊗ Δ[1]) ⊗ Δ[1] where
  app _ := ↾fun z => ((z.1.1,z.2),z.1.2)
  naturality := by intros; rfl

variable {x : Vertex T'} {u : Vertex A'} {v : Vertex B'} {w : Vertex C'}
  (ej : j'.app _ x = u) (ep : p'.app _ x = v)
  (ea : a'.app _ u = w) (eb : b'.app _ v = w)

include ha hb ea eb in
def fiberTrack (U : M ⟶ HF l u) (V : M ⟶ HF r v)
    (H : M ⊗ Δ[1] ⟶ HF s w)
    (h₀ : SSet.ι₀ ≫ H = U ≫ hfMap a a' ha ea)
    (h₁ : SSet.ι₁ ≫ H = V ≫ hfMap b b' hb eb) : M ⊗ Δ[1] ⟶ pathPullback a' b' :=
  spanOf (traceOf U) (traceOf V) (exchange M ≫ traceOf H)
    (by change (SSet.ι₀ ▷ Δ[1]) ≫ traceOf H = _
        rw [← trPre,h₀,hfTrace])
    (by change (SSet.ι₁ ▷ Δ[1]) ≫ traceOf H = _
        rw [← trPre,h₁,hfTrace])

include hj hp ha hb ej ep ea eb in
lemma fiberSquare [T.KanComplex] [T'.KanComplex] [A.KanComplex] [B.KanComplex] [C.KanComplex]
    [A'.KanComplex] [B'.KanComplex] [C'.KanComplex]
    (h : Cartesian j p a b) (h' : Cartesian j' p' a' b') :
    FullSlice.Fills (hfMap j j' hj ej) (hfMap p p' hp ep) (hfMap a a' ha ea) (hfMap b b' hb eb) := by
  intro M D z U V hu hv H h₀ h₁ he
  obtain ⟨m⟩ := comparison h
  obtain ⟨n⟩ := comparison h'
  have := (MotMappingCore.pullbacks a b).1
  have := (MotMappingCore.pullbacks a' b').1
  have e₀ : SSet.ι₀ ≫ H ≫ proj s w = (U ≫ proj l u) ≫ a := by
    rw [← Category.assoc,h₀,hfProj]
  have e₁ : SSet.ι₁ ≫ H ≫ proj s w = (V ≫ proj r v) ≫ b := by
    rw [← Category.assoc,h₁,hfProj]
  let d := spanOf _ _ _ e₀ e₁
  let K := fiberTrack ha hb ea eb U V H h₀ h₁
  have tk : track K = exchange M ≫ traceOf H := spanTrack _ _ _ _ _
  have td : track d = H ≫ proj s w := spanTrack _ _ _ _ _
  apply extendFiber m.m n.m m.w n.w _ (pushComm hj hp ha hb m n) D z d K
  · apply spanExt
    · change D.ι ≫ U ≫ proj l u = _
      rw [← Category.assoc,hu,hfProj,Category.assoc,Category.assoc,Category.assoc,m.l]
    · change D.ι ≫ V ≫ proj r v = _
      rw [← Category.assoc,hv,hfProj,Category.assoc,Category.assoc,Category.assoc,m.r]
    · rw [trackPre,td,← Category.assoc,he,trackPre,trackPre,m.t]
      rfl
  · apply spanExt
    · change SSet.ι₀ ≫ traceOf U = (U ≫ proj l u) ≫ l
      exact (trEnds U).1
    · change SSet.ι₀ ≫ traceOf V = (V ≫ proj r v) ≫ r
      exact (trEnds V).1
    · rw [trackPre,tk,pushTrack,td]
      exact (trEnds H).1
  · apply spanExt
    · change SSet.ι₁ ≫ traceOf U = _
      rw [trEnd,Category.assoc,n.l,SSet.const_comp,ej]
    · change SSet.ι₁ ≫ traceOf V = _
      rw [trEnd,Category.assoc,n.r,SSet.const_comp,ep]
    · rw [trackPre,tk,trackPre,n.t]
      change SSet.ι₁ ≫ traceOf H = fst _ _ ≫ SSet.const x ≫ j' ≫ a'
      rw [trEnd,← Category.assoc (SSet.const x),SSet.const_comp,ej,SSet.const_comp,ea,SSet.comp_const]
  · apply spanExt
    · change (D.ι ▷ Δ[1]) ≫ traceOf U = _
      rw [← trPre,hu,hfTrace,Category.assoc,n.l]
    · change (D.ι ▷ Δ[1]) ≫ traceOf V = _
      rw [← trPre,hv,hfTrace,Category.assoc,n.r]
    · rw [trackPre,tk,trackPre,n.t]
      change exchange (D : SSet) ≫ ((D.ι ▷ Δ[1]) ▷ Δ[1]) ≫ traceOf H = _
      rw [← trPre,he,← Category.assoc z,← Category.assoc (fst _ _),hfTrace,← Category.assoc (fst _ _),hfTrace,trPre]
      rfl
end

section
variable {A B M : SSet.{u}} [A.KanComplex] [B.KanComplex] (f : A ⟶ B)

omit [A.KanComplex] [B.KanComplex] in
lemma spanEnds (z : M ⟶ pathPullback f (𝟙 B)) :
    SSet.ι₀ ≫ track z = z ≫ left f (𝟙 B) ≫ f ∧ SSet.ι₁ ≫ track z = z ≫ right f (𝟙 B) :=
  trEnds (f := fst _ _ ≫ f) (g := snd _ _ ≫ 𝟙 B) z

lemma pathProjection : Fibration (right f (𝟙 B)) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro L N i hi
  simp only [SSet.modelCategoryQuillen.J,MorphismProperty.iSup_iff] at hi
  obtain ⟨n,⟨i⟩⟩ := hi
  constructor
  intro z b sq
  have e := SSet.anodyneExtensions.horn_ι.{u} i
  obtain ⟨a,ha⟩ := extendKan _ e (z ≫ left _ _)
  obtain ⟨q,hq,q₀,q₁⟩ := pathExtension _ e (a ≫ f) b (z ≫ second _ _)
    (by rw [← Category.assoc,ha]; exact (spanEnds f z).1)
    (by exact (spanEnds f z).2.trans sq.w)
  let d := spanOf (a := f) (b := 𝟙 B) a b ((β_ _ _).hom ≫ uncurry q) q₀ q₁
  refine ⟨⟨d,spanExt ha sq.w.symm ?_,rfl⟩⟩
  rw [trackPre]
  unfold d
  rw [spanTrack]
  unfold track traceOf
  rw [← hq,uncurry_natural_left]
  rfl

omit [A.KanComplex] in
lemma pathRetraction : Kan.Trivial (left f (𝟙 B)) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro z a sq
  obtain ⟨H,h₀,he,_⟩ := MotKan.prism (SSet.boundary n) (terminal.from B) 0
    (a ≫ f) (track z) (terminal.from _) (by subsingleton) (by subsingleton)
    (by rw [← Category.assoc,← sq.w]; exact (spanEnds f z).1)
  let d := spanOf (a := f) (b := 𝟙 B) a (SSet.ι₁ ≫ H) H h₀ rfl
  refine ⟨⟨d,spanExt sq.w.symm ?_ ?_,rfl⟩⟩
  · change ∂Δ[n].ι ≫ SSet.ι₁ ≫ H = _
    rw [← SSet.ι₁_comp_assoc,he,(spanEnds f z).2]
  · rw [trackPre]
    unfold d
    rw [spanTrack,he]

lemma detectByHF (h : ∀ y : Vertex B, Contractible (HF f y)) : Mot.WeakEquivalence f := by
  have := pathProjection f
  have ht : Kan.Trivial (right f (𝟙 B)) := by
    apply (MotKan.boundary _).mp
    apply (MotKan.fibers _).2.mpr
    apply (MotKan.fiberTest _).mpr
    intro y n z e
    let a : (∂Δ[n] : SSet) ⟶ HF f y :=
      pathOf (z ≫ left _ _) (track z) (spanEnds f z).1
        (by rw [(spanEnds f z).2,e,SSet.comp_const])
    obtain ⟨d,hd⟩ := h y n a
    let b := spanOf (a := f) (b := 𝟙 B) (d ≫ proj f y) (SSet.const y) (traceOf d)
      (trEnds d).1 (trEnd d)
    refine ⟨b,spanExt ?_ ?_ ?_,rfl⟩
    · change ∂Δ[n].ι ≫ d ≫ proj f y = _
      rw [← Category.assoc,hd]; rfl
    · change ∂Δ[n].ι ≫ SSet.const y = _
      rw [SSet.comp_const,e]
    · rw [trackPre]
      unfold b
      rw [spanTrack,← trPre,hd]
      exact trPath _ _ _ _
  let i := spanOf (a := f) (b := 𝟙 B) (𝟙 A) f (fst _ _ ≫ f) rfl rfl
  exact (MotKan.weakIso f).mpr ((MotKan.sectionIso _ (pathRetraction f) i rfl).comp
    (MotKan.trivialIso _ ht))

lemma hfContractible (h : Mot.WeakEquivalence f) (y : Vertex B) : Contractible (HF f y) := by
  intro n z
  obtain ⟨d,K,hd,k₀,k₁,ke⟩ := (MotKan.homotopyTest f).mpr h n (z ≫ proj f y)
    (SSet.const y) (traceOf z) (trEnds z).1 (by rw [trEnd,SSet.comp_const])
  refine ⟨pathOf d K k₀ (by rw [k₁,SSet.comp_const]),trExt hd ?_⟩
  rw [trPre,trPath,ke]
end

section
open MotSite MotGerms
variable {k : Type u} [Field k] {X : Site k} {x : (obj X).left}
  [EssentiallySmall.{u} (Neighborhood x)] {P Q : Pre k} {M : SSet.{u}}

lemma finiteHom (M : SSet.{u}) [M.Finite] : Finitary (coyoneda.obj (op M)) := by
  intro I _ _ D c hc
  have := (isCardinalFiltered_aleph0_iff.{u} I).mpr inferInstance
  have := Cardinal.fact_isRegular_aleph0.{u}
  have := preservesColimitsOfShape_of_isCardinalPresentable_of_essentiallySmall
    M Cardinal.aleph0.{u} I
  exact ⟨isColimitOfPreserves _ hc⟩

omit [EssentiallySmall.{u} (Neighborhood x)] in
def agree (P : Pre k) (A : Neighborhood x) (a b : M ⟶ P.obj (op A.base)) : Sieve A where
  arrows _ r := a ≫ P.map r.hom.op = b ≫ P.map r.hom.op
  downward_closed := by
    intro Y Z r h s
    change a ≫ P.map (s.hom ≫ r.hom).op = b ≫ P.map (s.hom ≫ r.hom).op
    rw [op_comp,P.map_comp,← Category.assoc,← Category.assoc,h]

omit [EssentiallySmall.{u} (Neighborhood x)] in
def Later {A : Neighborhood x} (S : Sieve A) := ∃ (B : Neighborhood x) (r : B ⟶ A), S r

omit [EssentiallySmall.{u} (Neighborhood x)] in
lemma Later.both {A : Neighborhood x} {S R : Sieve A} (h : Later S) (e : Later R) :
    Later (S ⊓ R) := by
  have := (filtered x).2
  obtain ⟨B,r,hr⟩ := h
  obtain ⟨C,s,hs⟩ := e
  obtain ⟨D,u,v,w⟩ := IsCofiltered.cospan r s
  exact ⟨D,u ≫ r,S.downward_closed hr u,by rw [w]; exact R.downward_closed hs v⟩

lemma later [M.Finite] (P : Pre k) (A : Neighborhood x) (a b : M ⟶ P.obj (op A.base))
    (e : a ≫ leg P A = b ≫ leg P A) : Later (agree P A a b) :=
  equalLater (F := coyoneda.obj (op M)) (P := P) (finiteHom M) A (a := a) (b := b) e

/-- Descend the simplex and path together. The two endpoint equations and the
two prescribed restrictions hold after one common refinement. -/
lemma localHF [M.Finite] (f : P ⟶ Q) (hp : ∀ A, (P.obj A).KanComplex)
    (hq : ∀ A, (Q.obj A).KanComplex)
    (he : Mot.WeakEquivalence ((germ x SSet).map f))
    (y : Vertex (Q.obj (op X))) (D : M.Subcomplex)
    (z : (D : SSet) ⟶ HF (f.app (op X)) y) :
    ∃ (B : Neighborhood x)
      (d : M ⟶ HF (f.app (op B.base)) ((Q.map B.p.op).app _ y)),
      D.ι ≫ d = z ≫ hfMap _ _ (f.naturality B.p.op).symm rfl := by
  have := germKan x P hp
  have := germKan x Q hq
  let c := center x
  let t := (leg Q c).app _ y
  let g := (germ x SSet).map f
  let m : HF (f.app (op X)) y ⟶ HF g t :=
    hfMap (leg P c) (leg Q c) (leg_map f c).symm rfl
  obtain ⟨d,hd⟩ := extendContractible (hfContractible g he t) D (z ≫ m)
  obtain ⟨A,a,K,ea,ek⟩ := pairRep (P := P) (Q := Q) (x := x)
    (finiteHom M) (finiteHom (M ⊗ Δ[1])) (d ≫ proj g t) (traceOf d)
  change M ⟶ P.obj (op A.base) at a
  change M ⊗ Δ[1] ⟶ Q.obj (op A.base) at K
  change a ≫ leg P A = d ≫ proj g t at ea
  change K ≫ leg Q A = traceOf d at ek
  have h₀ := later Q A (SSet.ι₀ ≫ K) (a ≫ f.app (op A.base)) (by
    rw [Category.assoc,ek,(trEnds d).1,Category.assoc,← leg_map,← Category.assoc a,ea]; rfl)
  have h₁ := later Q A (SSet.ι₁ ≫ K) (SSet.const y ≫ Q.map A.p.op) (by
    rw [Category.assoc,ek,trEnd,Category.assoc,show Q.map A.p.op ≫ leg Q A = leg Q c from
      restrictLeg Q (toCenter A),SSet.const_comp]; rfl)
  have h₂ := later P A (D.ι ≫ a) (z ≫ proj _ _ ≫ P.map A.p.op) (by
    rw [Category.assoc,ea,← Category.assoc,hd,Category.assoc,Category.assoc,Category.assoc,
      show P.map A.p.op ≫ leg P A = leg P c from restrictLeg P (toCenter A)]; rfl)
  have h₃ := later Q A ((D.ι ▷ Δ[1]) ≫ K) (traceOf z ≫ Q.map A.p.op) (by
    rw [Category.assoc,ek,← trPre,hd,Category.assoc,
      show Q.map A.p.op ≫ leg Q A = leg Q c from restrictLeg Q (toCenter A)]
    exact hfTrace _ _ _ _ _)
  obtain ⟨B,r,e₀,e₁,e₂,e₃⟩ := h₀.both (h₁.both (h₂.both h₃))
  simp only [agree] at e₀ e₁ e₂ e₃
  have h : SSet.ι₀ ≫ K ≫ Q.map r.hom.op = (a ≫ P.map r.hom.op) ≫ f.app (op B.base) := by
    rw [← Category.assoc,e₀,Category.assoc,Category.assoc,f.naturality]
  have l : SSet.ι₁ ≫ K ≫ Q.map r.hom.op =
      (a ≫ P.map r.hom.op) ≫ SSet.const ((Q.map B.p.op).app _ y) := by
    rw [← Category.assoc,e₁,Category.assoc,← Q.map_comp,← op_comp,r.over,SSet.const_comp,
      SSet.comp_const]
  refine ⟨B,pathOf _ _ h l,trExt ?_ ?_⟩
  · change D.ι ≫ a ≫ P.map r.hom.op = z ≫ proj _ _ ≫ P.map B.p.op
    rw [← Category.assoc,e₂,Category.assoc,Category.assoc,← P.map_comp,← op_comp,r.over]
  · rw [trPre,trPath,hfTrace,← Category.assoc,e₃,Category.assoc,← Q.map_comp,← op_comp,r.over]
end

lemma weakBetweenContractible {A B : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (f : A ⟶ B) (ha : Contractible A) (hb : Contractible B) : Mot.WeakEquivalence f := by
  apply (MotKan.weakIso f).mpr
  constructor
  · have a := (MotKan.trivialIso _ (contractibleLifts ha)).1
    have b := (MotKan.trivialIso _ (contractibleLifts hb)).1
    rw [show terminal.from A = f ≫ terminal.from B from terminal.hom_ext _ _,MotKan.compZero] at a
    exact (Function.Bijective.of_comp_iff' b _).mp a
  · intro n x
    exact ⟨fun _ _ _ => (classes ha _ _).elim _ _,fun y =>
      ⟨Quot.mk _ (MotKan.nullSphere _ _),(classes hb _ _).elim _ _⟩⟩

section
open MotSite MotGerms
variable {k : Type u} [Field k] {P Q : Pre k} {T : Site k}
    (f : P ⟶ Q) (y : Vertex (Q.obj (op T)))

abbrev sectionAt (Z : Over T) := (Q.map Z.hom.op).app _ y

lemma sectionNat {Z W : Over T} (r : Z ⟶ W) :
    (Q.map r.left.op).app _ (sectionAt y W) = sectionAt y Z := by
  change (Q.map W.hom.op ≫ Q.map r.left.op).app _ y = _
  rw [← Q.map_comp,← op_comp,Over.w]

def fiberPre : (Over T)ᵒᵖ ⥤ SSet.{u} where
  obj Z := HF (f.app (op Z.unop.left)) (sectionAt y Z.unop)
  map r := hfMap _ _ (f.naturality r.unop.left.op).symm (sectionNat y r.unop)
  map_id Z := by
    apply trExt
    · change proj _ _ ≫ P.map (𝟙 Z.unop.left).op = _
      rw [op_id,P.map_id,Category.comp_id]; rfl
    · rw [hfMap,trPath]
      change _ ≫ Q.map (𝟙 Z.unop.left).op = _
      rw [op_id,Q.map_id,Category.comp_id]
  map_comp {Z W L} a b := by
    apply trExt
    · change proj _ _ ≫ P.map (b.unop.left ≫ a.unop.left).op =
        (proj _ _ ≫ P.map a.unop.left.op) ≫ P.map b.unop.left.op
      rw [op_comp,P.map_comp,Category.assoc]
    · rw [hfTrace,hfMap,trPath,hfMap,trPath]
      change _ ≫ Q.map (b.unop.left ≫ a.unop.left).op = _
      rw [op_comp,Q.map_comp,Category.assoc]

lemma fiberExcisive (hp : Excisive (𝟭 _) P) (hq : Excisive (𝟭 _) Q) :
    FullSlice.FillExcisive (fiberPre f y) where
  kan := by
    intro Z
    have := hp.1
    have := hq.1
    exact pathsKan _ _
  empty := by
    intro Y e
    have := hp.1
    have := hq.1
    exact hfContractible (f.app (op Y.left))
      (weakBetweenContractible _ (hp.2.1 _ e) (hq.2.1 _ e)) _
  cart := by
    intro Y L R O j p a b e pb M D
    have := hp.1
    have := hq.1
    exact fiberSquare (f.naturality j.left.op).symm (f.naturality p.left.op).symm
      (f.naturality a.left.op).symm (f.naturality b.left.op).symm
      (sectionNat y j) (sectionNat y p) (sectionNat y a) (sectionNat y b)
      (hp.2.2 j.left p.left a.left b.left e pb) (hq.2.2 j.left p.left a.left b.left e pb) D

lemma fiberLocal [∀ (X : Site k) (x : (obj X).left), EssentiallySmall.{u} (Neighborhood x)]
    (hp : Excisive (𝟭 _) P) (hq : Excisive (𝟭 _) Q)
    (he : ∀ (X : Site k) (x : (obj X).left), Mot.WeakEquivalence ((germ x SSet).map f)) :
    FullSlice.Local (fiberPre f y) := by
  intro Y M _ D z x
  obtain ⟨B,d,e⟩ := localHF f hp.1 hq.1 (he Y.left x) (sectionAt y Y) D z
  let r : Over.mk (B.p ≫ Y.hom) ⟶ Y := Over.homMk B.p rfl
  have w := sectionNat y r
  change (Q.map B.p.op).app _ (sectionAt y Y) = sectionAt y (Over.mk (B.p ≫ Y.hom)) at w
  refine ⟨_,r,B.et,⟨B.mark,B.fac⟩,?_⟩
  have aux (s : Vertex (Q.obj (op B.base))) (hs : (Q.map B.p.op).app _ (sectionAt y Y) = s) :
      ∃ d : M ⟶ HF (f.app (op B.base)) s,
        D.ι ≫ d = z ≫ hfMap _ _ (f.naturality B.p.op).symm hs := by
    subst s
    exact ⟨d,e⟩
  exact aux _ w
end

theorem detection : Expected.detection.{u} := by
  intro k _ _ P Q f hp hq he X
  have := hp.1
  have := hq.1
  apply detectByHF
  intro y
  have h := FullSlice.siteContractible (fiberPre f (T := X.unop) y)
    (fiberExcisive f y hp hq) (fiberLocal f y hp hq he) (Over.mk (𝟙 X.unop))
  change Contractible (HF (f.app X) ((Q.map (𝟙 X.unop).op).app _ y)) at h
  rw [op_id,Q.map_id] at h
  exact h
end GeoVolumeTwo.MotDetection
