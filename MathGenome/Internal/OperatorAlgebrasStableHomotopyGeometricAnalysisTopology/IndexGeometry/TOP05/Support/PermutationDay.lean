import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationDay
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRealizePrism

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs Convexity Topology
namespace IndexGeometry.TOP05.PermutationDay
open PermutationSpec ConvolutionSpec OrthogonalSpec
universe u

open private continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

private theorem simplexPair {A B : BasedSpace.{u}} {q : Deg} (x : C(D q,A)) (y : C(D q,B)) :
    Continuous (Y := Spaces.product A B) (fun t => (x t,y t)) := by
  let : T2Space (D q) := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let K := CompHaus.of (ULift.{u} (D q))
  let e : K ≃ₜ D q := Homeomorph.ulift
  have h : Continuous (X := K) (Y := Spaces.product A B) (fun s => (x (e s), y (e s))) :=
    @continuous_to_kification.{u} (A × B) _ K
      ⟨_, (x.continuous.prodMk y.continuous).comp e.continuous⟩
  exact h.comp e.symm.continuous

private theorem extSing {A : BasedSpace.{u}} {q : Deg} {x y : (sing A).obj q}
    (h : ∀ t, ev (A := A) x t = ev (A := A) y t) : x = y :=
  (TopCat.toSSetObjEquiv (TopCat.of A) q).injective (ContinuousMap.ext h)

def restrictPair {A B C : Sp.{u}} (r : Pairing A B C) :
    ProductMap (singular A) (singular B) (singular C) where
  pair q a b x y := pack (A := C.val.level (a+b))
    ⟨_,(r.cont a b).comp (simplexPair (ev (A := A.val.level a) x)
      (ev (A := B.val.level b) y))⟩
  simpNat _ _ _ _ _ := rfl
  left := by
    intro q a b y
    apply extSing (A := C.val.level (a+b))
    intro t
    exact r.left a b _
  right := by
    intro q a b x
    apply extSing (A := C.val.level (a+b))
    intro t
    exact r.right a b _
  nat := by
    intro q a b c d i j k h x y
    apply extSing (A := C.val.level (c+d))
    intro t
    exact (r.nat (i.val t) (j.val t) (ev (A := A.val.level a) x t)
      (ev (A := B.val.level b) y t)).trans
      (congrArg (fun z => C.val.act z (r.pair a b (ev (A := A.val.level a) x t)
        (ev (A := B.val.level b) y t))) (h t).symm)

variable {A B C : SimSpec.{u}} {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)
  {Z : Sp.{u}}

def gen (X : SimSpec.{u}) (q : Deg) (a : ℕ) (x : (X.level a).obj.obj q) :=
  ev (A := (P.obj X).val.level a) (((show Hom _ _ from adj.unit.app X).app a).app q x)

def value (r : ProductMap A B (U.obj Z)) (q : Deg) (a b : ℕ) x y :=
  ev (A := Z.val.level (a+b)) (r.pair q a b x y)

def prePair {X Y T : SimSpec.{u}} (s : ProductMap X Y T) (f : Hom A X) (g : Hom B Y) : ProductMap A B T :=
  { pair := fun q a b x y => s.pair q a b ((f.app a).app q x) ((g.app b).app q y)
    simpNat := by
      intro q l i a b x y
      rw [s.simpNat, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    left := by intros; rw [f.pt,s.left]
    right := by intros; rw [g.pt,s.right]
    nat := by
      intro q a b c d i j k h x y
      rw [f.nat,g.nat,s.nat i j k h] }

def Extends (r : ProductMap A B (U.obj Z)) (s : Pairing (P.obj A) (P.obj B) Z) : Prop :=
  ∀ q a b x y t, value r q a b x y t =
    s.pair a b (gen adj A q a x t) (gen adj B q b y t)
 
def restrict (r : Pairing (P.obj A) (P.obj B) Z) : ProductMap A B (U.obj Z) :=
  prePair (restrictPair r) (adj.unit.app A) (adj.unit.app B)

theorem gen_ext {f g : Map (P.obj A) Z}
    (h : ∀ q a x t, f.level a (gen adj A q a x t) = g.level a (gen adj A q a x t)) :
    f = g := by
  apply (adj.homEquiv A Z).injective
  rw [Adjunction.homEquiv_apply,Adjunction.homEquiv_apply]
  apply Hom.ext
  funext a
  apply NatTrans.ext
  funext q
  exact ConcreteCategory.hom_ext _ _ fun x => extSing (A := Z.val.level a) (h q a x)

theorem factor (r : Hom A (U.obj Z)) :
    ∃ f : Map (P.obj A) Z, ∀ q a x t, f.level a (gen adj A q a x t) =
      ev (A := Z.val.level a) ((r.app a).app q x) t := by
  obtain ⟨f,h⟩ := (adj.homEquiv A Z).surjective r
  rw [Adjunction.homEquiv_apply] at h
  refine ⟨f, fun q a x t => ?_⟩
  exact congrArg (fun k : Hom A (U.obj Z) => ev (A := Z.val.level a)
    ((k.app a).app q x) t) h

open Convolution
def output (p : ProductMap A B C) : ProductMap A B (U.obj (P.obj C)) :=
  let f : Hom C (U.obj (P.obj C)) := adj.unit.app C
  { pair := fun q a b x y => (f.app _).app q (p.pair q a b x y)
    simpNat := by
      intro q l i a b x y
      rw [← NatTrans.naturality_apply,p.simpNat]
    left := by intros; rw [p.left,f.pt]
    right := by intros; rw [p.right,f.pt]
    nat := by
      intro q a b c d i j k h x y
      rw [p.nat i j k h,f.nat] }

theorem assemble (p : ProductMap A B C) (hp : universalPair p)
    (s : Pairing (P.obj A) (P.obj B) (P.obj C)) (hs : Extends adj (output adj p) s)
    (unique : ∀ r : Pairing (P.obj A) (P.obj B) (day (P.obj A) (P.obj B)),
      Extends adj (restrict adj (pair (P.obj A) (P.obj B))) r →
      r = pair (P.obj A) (P.obj B)) :
    ∃ d : Day (P.obj A) (P.obj B) (P.obj C), ∀ q a b x y t,
      gen adj C q (a+b) (p.pair q a b x y) t =
        d.p a b (gen adj A q a x t) (gen adj B q b y t) := by
  let T := day (P.obj A) (P.obj B)
  let d := canonical (P.obj A) (P.obj B)
  let f := liftPair d s
  let r := restrict adj (pair (P.obj A) (P.obj B))
  obtain ⟨k,hk,_⟩ := hp _ r
  obtain ⟨g,hg⟩ := factor adj (Z := T) (A := C) k
  have hgen (q a b x y t) :
      g.level _ (gen adj C q (a+b) (p.pair q a b x y) t) =
        d.p a b (gen adj A q a x t) (gen adj B q b y t) := by
    rw [hg,hk]
    rfl
  have hgf : postPair s g = pair (P.obj A) (P.obj B) := by
    apply unique
    intro q a b x y t
    exact (hgen q a b x y t).symm.trans (congrArg (g.level _) (hs q a b x y t))
  have left : thenMap f g = one T := by
    apply extP d
    intro a b x y
    rw [thenP,show f = liftPair d s from rfl,liftP]
    exact congrArg (fun z : Pairing _ _ T => z.pair a b x y) hgf
  have right : thenMap g f = one (P.obj C) := by
    apply (adj.homEquiv C (P.obj C)).injective
    apply (hp _ (output adj p)).unique
    · rw [Adjunction.homEquiv_apply]
      intro q a b x y
      apply extSing (A := (P.obj C).val.level (a+b))
      intro t
      change f.level _ (g.level _ (gen adj C q (a+b) (p.pair q a b x y) t)) = _
      rw [hgen,show f = liftPair d s from rfl,liftP]
      exact (hs q a b x y t).symm
    · rw [Adjunction.homEquiv_apply]
      intros
      rfl
  let e (n : ℕ) : T.val.level n ≃ₜ (P.obj C).val.level n :=
    { toFun := f.level n
      invFun := g.level n
      left_inv := fun x => congrArg (fun z : Map T T => z.level n x) left
      right_inv := fun x => congrArg (fun z : Map (P.obj C) (P.obj C) => z.level n x) right
      continuous_toFun := (f.level n).hom.continuous
      continuous_invFun := (g.level n).hom.continuous }
  refine ⟨⟨fun n => (d.equiv n).trans (e n),fun n =>
    (congrArg (f.level _) (d.base n)).trans (f.level n).point_eq,?_⟩,?_⟩
  · intro a b m n j k x y
    exact (f.natural j _).symm.trans (congrArg (f.level n) (d.action j k x y))
  · intro q a b x y t
    exact (hs q a b x y t).trans (liftP d s _ _ _ _).symm

namespace Interpolation
open JointTopology.Realization MonoidalCategory
open scoped Simplicial unitInterval
open Prism hiding J
variable {T : Type u} [TopologicalSpace T] {n m : ℕ}

lemma prism (F : ∀ k, Prism.A k n → Prism.A k 1 → C(Prism.D k,T))
    (h : ∀ k l (a : Prism.A k n) (b : Prism.A k 1) (c : Prism.A l k) t,
      F l (c ≫ a) (c ≫ b) t = F k a b (t.map c)) :
    ∃ G : C(I × Prism.D n,T), ∀ k (a : Prism.A k n) (b : Prism.A k 1) (t : Prism.D k), G (Prism.time b t,t.map a) = F k a b t := by
  let X : SSet.{0} := Δ[n]
  let x : X _⦋n⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  obtain ⟨g,hg⟩ := Prism.descend (X ⊗ Δ[1])
    (fun k z => F k (SSet.stdSimplex.objEquiv z.1) (SSet.stdSimplex.objEquiv z.2))
    (fun f z t => h _ _ _ _ f t)
  refine ⟨g.comp ⟨_,lift_cont (X := X) x⟩,?_⟩
  intro k a b t
  change g (liftPt (X := X) x _) = _
  rw [lift_eq]
  unfold pt
  refine (hg k (X.map a.op x,SSet.stdSimplex.objEquiv.symm b) t).trans ?_
  change F k (a ≫ 𝟙 _) b t = _
  rw [Category.comp_id]

lemma common (s : Prism.D n) (t : Prism.D m) :
    ∃ k, ∃ a : Prism.A k n, ∃ b : Prism.A k m, ∃ u : Prism.D k,
      u.map a = s ∧ u.map b = t := by
  induction n with
  | zero =>
    refine ⟨m,SimplexCategory.const _ _ 0,𝟙 _,t,?_,t.map_id⟩
    exact Subsingleton.elim _ _
  | succ n ih =>
    let i : Fin (n+1) := 0
    obtain ⟨k,a,b,u,ha,hb⟩ := ih (s.map (SimplexCategory.σ i))
    obtain ⟨⟨j,v⟩,hv⟩ := onto k (Prism.time (Prism.step i) s,u)
    have h₁ : v.map (SimplexCategory.σ j) = u := congrArg Prod.snd hv
    have h₂ : v.map (Prism.step j) = s.map (Prism.step i) := StdSimplex.homeomorphI.injective (congrArg Prod.fst hv)
    refine ⟨k+1,rankMap (SimplexCategory.σ j ≫ a) (Prism.step j),SimplexCategory.σ j ≫ b,v,?_,?_⟩
    · have e := Prism.unique (ordered (SimplexCategory.σ j ≫ a) (Prism.step j) v)
        (ordered (SimplexCategory.σ i) (Prism.step i) s)
      have e' := e (by
        unfold joint
        rw [StdSimplex.map_map,StdSimplex.map_map]
        exact (StdSimplex.map_map v (SimplexCategory.σ j) a).symm.trans (by rw [h₁,ha]))
        (by unfold joint; rw [StdSimplex.map_map,StdSimplex.map_map]; exact h₂)
      have ee := congrArg (StdSimplex.map (idx (n := n))) e'
      unfold joint at ee
      rw [StdSimplex.map_map,StdSimplex.map_map] at ee
      refine ee.trans ?_
      rw [show (fun l : Prism.V (n+1) => idx (n := n) (SimplexCategory.σ i l,Prism.step i l)) = id
        from funext (idx_step i)]
      exact s.map_id
    · exact (StdSimplex.map_map v (SimplexCategory.σ j) b).symm.trans (by rw [h₁,hb])

lemma interpolate (F : ∀ k, Prism.A k n → Prism.A k m → C(Prism.D k,T))
    (h : ∀ k l (a : Prism.A k n) (b : Prism.A k m) (c : Prism.A l k) t,
      F l (c ≫ a) (c ≫ b) t = F k a b (t.map c)) :
    ∃ G : C(Prism.D n × Prism.D m,T), ∀ k (a : Prism.A k n) (b : Prism.A k m) (t : Prism.D k),
      G (t.map a,t.map b) = F k a b t := by
  induction n generalizing T with
  | zero =>
    refine ⟨(F m (SimplexCategory.const _ _ 0) (𝟙 _)).comp ⟨_,continuous_snd⟩,?_⟩
    intro k a b t
    change F m (SimplexCategory.const _ _ 0) (𝟙 _) (t.map b) = _
    simpa only [Category.comp_id, Subsingleton.elim (b ≫ SimplexCategory.const _ ⦋0⦌ 0) a]
      using (h m k (SimplexCategory.const _ _ 0) (𝟙 _) b t).symm
  | succ n ih =>
    have aux (k) (a : Prism.A k n) (b : Prism.A k m) :=
      prism (n := k) (fun l c d => F l (rankMap (c ≫ a) d) (c ≫ b))
        (fun l r c d e t => h l r (rankMap (c ≫ a) d) (c ≫ b) e t)
    choose G hg using aux
    let R (k) (a : Prism.A k n) (b : Prism.A k m) : C(Prism.D k,C(I,T)) :=
      ContinuousMap.curry ((G k a b).comp ⟨_,continuous_swap⟩)
    have hr (k l) (a : Prism.A k n) (b : Prism.A k m) (c : Prism.A l k) (t : Prism.D l) :
        R l (c ≫ a) (c ≫ b) t = R k a b (t.map c) := by
      ext v
      obtain ⟨⟨j,w⟩,hw⟩ := onto l (v,t)
      have he : Prism.time (Prism.step j) w = v := congrArg Prod.fst hw
      have ht : w.map (SimplexCategory.σ j) = t := congrArg Prod.snd hw
      change G l _ _ (v,t) = G k a b (v,t.map c)
      rw [← he,← ht,hg,StdSimplex.map_map]
      exact (hg k a b _ (SimplexCategory.σ j ≫ c) (Prism.step j) w).symm
    obtain ⟨H,hH⟩ := ih R hr
    let i : Fin (n+1) := 0
    refine ⟨⟨fun p => H (p.1.map (SimplexCategory.σ i),p.2) (Prism.time (Prism.step i) p.1),
      (H.continuous.comp (((StdSimplex.continuous_map ℝ _).comp continuous_fst).prodMk
        continuous_snd)).eval (StdSimplex.homeomorphI.continuous.comp
          ((StdSimplex.continuous_map ℝ _).comp continuous_fst))⟩,?_⟩
    intro k a b t
    change H ((t.map a).map (SimplexCategory.σ i),t.map b) _ = _
    have e : rankMap (𝟙 _ ≫ a ≫ SimplexCategory.σ i) (a ≫ step i) = a := by
      ext j : 3
      exact idx_step i (a j)
    have hh := hg k (a ≫ SimplexCategory.σ i) b k (𝟙 _) (a ≫ step i) t
    rw [e,Category.id_comp] at hh
    rw [StdSimplex.map_map]
    refine (congrArg (fun z : C(I,T) => z (Prism.time (Prism.step i) (t.map a)))
      (hH k (a ≫ SimplexCategory.σ i) b t)).trans ?_
    unfold Prism.time at *
    rw [StdSimplex.map_map]
    rw [show t.map (𝟙 ⦋k⦌) = t from t.map_id] at hh
    exact hh
end Interpolation

open Opposite
lemma refinePoints {q l : Deg} (t : D q) (s : D l) :
    ∃ k : Deg, ∃ f : q ⟶ k, ∃ g : l ⟶ k, ∃ w : D k,
      w.map f.unop = t ∧ w.map g.unop = s := by
  obtain ⟨k,f,g,w,h,h'⟩ := Interpolation.common t s
  exact ⟨_,f.op,g.op,w,h,h'⟩

lemma expandPair (r : ProductMap A B (U.obj Z)) (q l : Deg) (a b : ℕ)
    (x : (A.level a).obj.obj q) (y : (B.level b).obj.obj l) :
    ∃ G : C(D q × D l,Z.val.level (a+b)), ∀ k (f : q ⟶ k) (g : l ⟶ k) (t : D k),
      G (t.map f.unop,t.map g.unop) =
        value r k a b ((A.level a).obj.map f x) ((B.level b).obj.map g y) t := by
  obtain ⟨G,hG⟩ := Interpolation.interpolate (n := q.unop.len) (m := l.unop.len)
    (fun k f g => value r _ a b ((A.level a).obj.map f.op x) ((B.level b).obj.map g.op y))
    (by
      intro k l f g c t
      unfold value
      rw [op_comp,op_comp,Functor.map_comp,Functor.map_comp,
        ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,← r.simpNat]
      rfl)
  exact ⟨G, fun k f g t => hG _ f.unop g.unop t⟩

def rect (r : ProductMap A B (U.obj Z)) (q l : Deg) (a b : ℕ)
    (x : (A.level a).obj.obj q) (y : (B.level b).obj.obj l) :=
  (expandPair r q l a b x y).choose

lemma rect_map (r : ProductMap A B (U.obj Z)) {q l k : Deg} (f : q ⟶ k) (g : l ⟶ k)
    (a b : ℕ) x y (t : D k) :
    rect r q l a b x y (t.map f.unop,t.map g.unop) =
      value r k a b ((A.level a).obj.map f x) ((B.level b).obj.map g y) t :=
  (expandPair r q l a b x y).choose_spec k f g t

lemma map_ev {X : SimSpec.{u}} (h : Hom X (singular Z)) {q k : Deg} (f : q ⟶ k) (a : ℕ) x (t : D k) :
    ev (A := Z.val.level a) ((h.app a).app k ((X.level a).obj.map f x)) t =
    ev (A := Z.val.level a) ((h.app a).app q x) (t.map f.unop) := by
  have he := NatTrans.naturality_apply (h.app a) f x
  exact congrArg (fun z : ((singular Z).level a).obj.obj k => ev (A := Z.val.level a) z t) he

lemma gen_map (X : SimSpec.{u}) {q k : Deg} (f : q ⟶ k) (a : ℕ) x (t : D k) :
    gen adj X k a ((X.level a).obj.map f x) t = gen adj X q a x (t.map f.unop) := by
  exact map_ev (X := X) (Z := P.obj X) (adj.unit.app X) f a x t

open scoped OnePoint
open TopologicalSpace
open private compactlyGenerated_kification continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

def shift (a : ℕ) (Z : Sp.{u}) : Sp.{u} :=
  ⟨{ level := fun b => Z.val.level (a+b)
     act := fun j x => Z.val.act (directSum (unit a) j) x },
   { convenient := fun b => Z.property.convenient _
     continuous := fun b d => (Z.property.continuous _ _).comp
       ((Enriched.dsC.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
     infinity := by
       intro b d x
       change Z.val.act (directSum (unit a) (∞ : J b d)) x = _
       rw [dsBase _ _ (.inr rfl),Z.property.infinity]
     based := fun j => Z.property.based _
     identity := by
       intro b x
       change Z.val.act (directSum (unit a) (unit b)) x = _
       rw [dsUnit,Z.property.identity]
     composition := by
       intro b c d j i x
       change Z.val.act (directSum (unit a) (compose j i)) x =
         Z.val.act (directSum (unit a) j) (Z.val.act (directSum (unit a) i) x)
       rw [← Z.property.composition,interchange,unit_compose] }⟩

lemma section_gen_ext {a : ℕ} {s t : SectionMap a (P.obj B) Z}
    (h : ∀ q b y v, s.app b (gen adj B q b y v) = t.app b (gen adj B q b y v)) :
    s = t := by
  have e : (⟨s.app,s.comm⟩ : Map (P.obj B) (shift a Z)) = ⟨t.app,t.comm⟩ :=
    gen_ext adj (A := B) (Z := shift a Z) h
  exact sectionExt fun b y => congrArg (fun f : Map (P.obj B) (shift a Z) =>
    f.level b y) e

theorem unique_extension (r : ProductMap A B (U.obj Z))
    {s t : Pairing (P.obj A) (P.obj B) Z} (hs : Extends adj r s) (ht : Extends adj r t) :
    s = t := by
  apply (endEquiv (internal (P.obj B) Z)).symm.injective
  apply gen_ext adj
  intro q a x v
  change sectionOf s a (gen adj A q a x v) = sectionOf t a (gen adj A q a x v)
  apply section_gen_ext adj
  intro l b y w
  obtain ⟨k,f,g,u,rfl,rfl⟩ := refinePoints v w
  rw [← gen_map,← gen_map]
  exact (hs _ _ _ _ _ _).symm.trans (ht _ _ _ _ _ _)

local instance simplexT2 (q : Deg) : T2Space (D q) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space

def paths (q : Deg) (Y : BasedSpace.{u}) : BasedSpace.{u} :=
  letI := compactlyGenerated.{u} C(D q,Y)
  based C(D q,Y) (ContinuousMap.const _ Y.point)

lemma pathsOut (q : Deg) (Y : BasedSpace.{u}) :
    Continuous (X := paths q Y) (Y := C(D q,Y)) (fun f => (show C(D q,Y) from f)) :=
  @continuous_from_kification_id.{u} C(D q,Y) ContinuousMap.compactOpen

lemma pathsCG (q : Deg) (Y : BasedSpace.{u}) (h : IsCGWH Y) :
    IsCGWH (paths q Y) := by
  refine ⟨@compactlyGenerated_kification.{u} C(D q,Y) _,?_⟩
  intro K f g
  convert isClosed_iInter (fun t : D q => h.2 K
    ⟨_,((pathsOut q Y).comp f.continuous).eval_const t⟩
    ⟨_,((pathsOut q Y).comp g.continuous).eval_const t⟩) using 1
  ext k
  simp only [Set.mem_ofPred_eq,Set.mem_iInter]
  exact ⟨fun e t => congrArg (fun z : C(D q,Y) => z t) e, ContinuousMap.ext⟩

def power (q : Deg) (Y : Sp.{u}) : Sp.{u} :=
  ⟨{ level := fun n => paths q (Y.val.level n)
     act := fun {m n} j f => (⟨fun t => Y.val.act j ((show C(D q,Y.val.level m) from f) t),
       (Y.property.continuous _ _).comp (continuous_const.prodMk
         (show C(D q,Y.val.level m) from f).continuous)⟩ : C(D q,Y.val.level n)) },
   { convenient := fun n => pathsCG q _ (Y.property.convenient n)
     continuous := by
       intro m n
       let := (pathsCG q _ (Y.property.convenient m)).1
       let := prodCG (m := m) (n := n) (paths q (Y.val.level m))
       apply @intoK.{u} _ C(D q,Y.val.level n) _ _ _
       apply ContinuousMap.continuous_of_continuous_uncurry
       exact (Y.property.continuous _ _).comp (continuous_fst.fst.prodMk
         (((pathsOut q _).comp continuous_fst.snd).eval continuous_snd))
     infinity := fun _ _ _ => ContinuousMap.ext fun _ => Y.property.infinity _ _ _
     based := fun _ => ContinuousMap.ext fun _ => Y.property.based _
     identity := fun _ _ => ContinuousMap.ext fun _ => Y.property.identity _ _
     composition := fun _ _ _ => ContinuousMap.ext fun _ => Y.property.composition _ _ _ }⟩

variable (r : ProductMap A B (U.obj Z))
lemma rect_pull {q l k m : Deg} (i : q ⟶ l) (j : k ⟶ m) (a b : ℕ)
    x y (t : D l) (s : D m) :
    rect r l m a b ((A.level a).obj.map i x) ((B.level b).obj.map j y) (t,s) =
    rect r q k a b x y (t.map i.unop,s.map j.unop) := by
  obtain ⟨n,f,g,w,rfl,rfl⟩ := refinePoints t s
  rw [rect_map, StdSimplex.map_map,StdSimplex.map_map]
  refine Eq.trans ?_ (rect_map r (i ≫ f) (j ≫ g) a b x y w).symm
  rw [Functor.map_comp,Functor.map_comp,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply]

lemma rect_action {q l : Deg} {a b c d : ℕ} (i : PermutationSpec.Arrow q a c)
    (j : PermutationSpec.Arrow l b d) x y (t : D q) (s : D l) :
    rect r q l c d (A.act i x) (B.act j y) (t,s) =
    Z.val.act (directSum (i.val t) (j.val s)) (rect r q l a b x y (t,s)) := by
  obtain ⟨n,f,g,w,rfl,rfl⟩ := refinePoints t s
  rw [rect_map,rect_map,A.nat,B.nat]
  let k : PermutationSpec.Arrow n (a+b) (c+d) :=
    ⟨_, .sum (pull f i).property (pull g j).property
      (Enriched.dsC.comp ((pull f i).val.continuous.prodMk (pull g j).val.continuous))⟩
  unfold value
  rw [r.nat _ _ k (fun _ => rfl)]
  rfl

lemma rect_left (q l : Deg) (a b : ℕ) y (t : D q) (s : D l) :
    rect r q l a b ((A.level a).pt q) y (t,s) = (Z.val.level (a+b)).point := by
  obtain ⟨n,f,g,w,rfl,rfl⟩ := refinePoints t s
  rw [rect_map,(A.level a).nat]
  unfold value
  rw [r.left]
  rfl

lemma rect_right (q l : Deg) (a b : ℕ) x (t : D q) (s : D l) :
    rect r q l a b x ((B.level b).pt l) (t,s) = (Z.val.level (a+b)).point := by
  obtain ⟨n,f,g,w,rfl,rfl⟩ := refinePoints t s
  rw [rect_map,(B.level b).nat]
  unfold value
  rw [r.right]
  rfl

lemma simplex_into {q : Deg} {Y : Type u} [TopologicalSpace Y]
    {f : D q → Y} (hf : Continuous f) :
    Continuous[inferInstance, compactlyGenerated.{u} Y] f := by
  let K := CompHaus.of (ULift.{u} (D q))
  let e : K ≃ₜ D q := Homeomorph.ulift
  exact @Continuous.comp (D q) K Y _ _ (compactlyGenerated.{u} Y) _ _
    (@continuous_to_kification.{u} Y _ K ⟨_,hf.comp e.continuous⟩) e.symm.continuous

def firstMap (q : Deg) (a : ℕ) (x : (A.level a).obj.obj q) :
    Hom B (singular (power q (shift a Z))) where
  app b :=
    { app := fun l => ↾fun y => pack (A := paths q (Z.val.level (a+b)))
        ⟨_,@simplex_into l C(D q,Z.val.level (a+b)) ContinuousMap.compactOpen _ (ContinuousMap.curry
          ((rect r q l a b x y).comp ⟨_,continuous_swap⟩)).continuous⟩
      naturality := by
        intro l m f
        apply ConcreteCategory.hom_ext; intro y
        apply extSing (A := paths q (Z.val.level (a+b)))
        intro s
        apply ContinuousMap.ext
        intro t
        have e := rect_pull r (𝟙 q) f a b x y t s
        rw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply,show t.map (𝟙 q).unop = t from t.map_id] at e
        exact e }
  pt := by
    intro b l
    apply extSing (A := paths q (Z.val.level (a+b)))
    intro s
    exact ContinuousMap.ext fun t => rect_right r q l a b x t s
  nat := by
    intro l b d j y
    apply extSing (A := paths q (Z.val.level (a+d)))
    intro s
    apply ContinuousMap.ext
    intro t
    have e := rect_action r (q := q) (a := a) (c := a) ⟨_,.identArrow⟩ j x y t s
    rw [A.ident] at e
    exact e

variable {q : Deg} {a : ℕ}

def sections (f : Map (P.obj B) (power q (shift a Z))) (t : D q) :
    SectionMap a (P.obj B) Z where
  app b :=
    ⟨⟨fun y => (show C(D q,Z.val.level (a+b)) from f.level b y) t,
      ((pathsOut q (Z.val.level (a+b))).comp (f.level b).hom.continuous).eval_const t⟩,by
        change (show C(D q,Z.val.level (a+b)) from f.level b _) t = _
        rw [(f.level b).point_eq]
        rfl⟩
  comm := by
    intro b d j y
    exact congrArg (fun z : C(D q,Z.val.level (a+d)) => z t) (f.natural j y)

lemma sections_cont (f : Map (P.obj B) (power q (shift a Z))) :
    Continuous (Y := endLevel (P.obj B) Z a) (sections (B := B) f) := by
  let K := CompHaus.of (ULift.{u} (D q))
  let e : K ≃ₜ D q := Homeomorph.ulift
  have h : Continuous (Y := endLevel (P.obj B) Z a) (fun k : K => sections (B := B) f (e k)) := by
    apply (intoEnd (fun k : K => sections (B := B) f (e k))).mpr
    intro b
    apply continuous_from_compactlyGenerated
    intro L g
    exact ((pathsOut q (Z.val.level (a+b))).comp
      ((f.level b).hom.continuous.comp g.continuous.snd)).eval (e.continuous.comp g.continuous.fst)
  exact h.comp e.symm.continuous

lemma existsSections (q : Deg) (a : ℕ) (x : (A.level a).obj.obj q) :
    ∃ S : C(D q,endLevel (P.obj B) Z a), ∀ t l b y s,
      (show SectionMap a (P.obj B) Z from S t).app b (gen adj B l b y s) =
        rect r q l a b x y (t,s) := by
  obtain ⟨f,hf⟩ := factor adj (Z := power q (shift a Z)) (A := B) (firstMap r q a x)
  refine ⟨⟨_,sections_cont (B := B) f⟩,?_⟩
  intro t l b y s
  exact congrArg (fun z : C(D q,Z.val.level (a+b)) => z t) (hf l b y s)

def family (q : Deg) (a : ℕ) (x : (A.level a).obj.obj q) :=
  (existsSections adj r q a x).choose

lemma family_gen (q : Deg) (a : ℕ) (x : (A.level a).obj.obj q) t l b y s :
    (show SectionMap a (P.obj B) Z from family adj r q a x t).app b (gen adj B l b y s) =
      rect r q l a b x y (t,s) :=
  (existsSections adj r q a x).choose_spec t l b y s

def secondMap : Hom A (singular (obj (internal (P.obj B) Z))) where
  app a :=
    { app := fun q => ↾fun x => pack (A := endLevel (P.obj B) Z a) (family adj r q a x)
      naturality := by
        intro q m i
        apply ConcreteCategory.hom_ext
        intro x
        apply extSing (A := endLevel (P.obj B) Z a)
        intro t
        change family adj r m a ((A.level a).obj.map i x) t =
          family adj r q a x (t.map i.unop)
        apply section_gen_ext adj (B := B) (Z := Z)
        intro l b y s
        rw [family_gen,family_gen]
        have e := rect_pull r i (𝟙 l) a b x y t s
        rw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply,show s.map (𝟙 l).unop = s from s.map_id] at e
        exact e }
  pt := by
    intro a q
    apply extSing (A := endLevel (P.obj B) Z a)
    intro t
    apply section_gen_ext adj (B := B) (Z := Z) (a := a)
    intro l b y s
    exact (family_gen adj r q a _ t l b y s).trans (rect_left r q l a b y t s)
  nat := by
    intro q a c i x
    apply extSing (A := endLevel (P.obj B) Z c)
    intro t
    apply section_gen_ext adj (B := B) (Z := Z) (a := c)
    intro l b y s
    have e := rect_action r (l := l) (b := b) (d := b) i ⟨_,.identArrow⟩ x y t s
    rw [B.ident] at e
    exact (family_gen adj r q c (A.act i x) t l b y s).trans (e.trans
      (congrArg (Z.val.act (directSum (i.val t) (unit b)))
        (family_gen adj r q a x t l b y s).symm))

theorem extend : ∃ s : Pairing (P.obj A) (P.obj B) Z, Extends adj r s := by
  obtain ⟨f,hf⟩ := factor adj (Z := obj (internal (P.obj B) Z)) (A := A) (secondMap adj r)
  refine ⟨Convolution.uncurry (internal (P.obj B) Z) f,?_⟩
  intro q a b x y t
  have h : f.level a (gen adj A q a x t) = family adj r q a x t := hf q a x t
  have e := rect_map r (𝟙 q) (𝟙 q) a b x y t
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply,ConcreteCategory.id_apply,
    show t.map (𝟙 q).unop = t from t.map_id] at e
  exact e.symm.trans ((family_gen adj r q a x t q b y t).symm.trans
    (congrArg (fun z : SectionMap a (P.obj B) Z => z.app b (gen adj B q b y t)) h.symm))

theorem transport : PermutationDaySpec.transport.{u} := by
  intro P adj A B C p _ _ _ hp
  obtain ⟨s,hs⟩ := extend adj (output adj p)
  refine assemble adj p hp s hs ?_
  intro r hr
  exact unique_extension adj _ hr (fun _ _ _ _ _ _ => rfl)

end IndexGeometry.TOP05.PermutationDay
