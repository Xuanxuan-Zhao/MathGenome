import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentComposition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.CoherentMapping
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.WideComposition

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.CoherentComposition
open Specs.JointFoundations.FND08.WideComposition Specs.JointFoundations.FND08.HC
noncomputable section
namespace TriangleProof
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
section
variable {A : Type v} [S : SimplicialCategory.{u} A] {a b c : A}
variable {n m d e k l : SimplexCategory} {i j z : V k}
open JointFoundations.FND08.Wide (joinLow joinHigh restrictW tracePre tracePush)
open JointFoundations.FND08.PQ (mapExt ordered compUnit)
open Wide (Path trace mk)

def col (a b c : A) (p : Fin 3) := if p = 0 then a else if p = 1 then b else c

abbrev El (a b : A) (d : SimplexCategory) := (S.Hom a b).obj (op d)

def val (p q : Fin 3) (h : p ≤ q) (x : El a b d) (y : El b c d) :
    El (col a b c p) (col a b c q) d := by
  change p.val ≤ q.val at h
  obtain ⟨(_|_|_|p),hp⟩ := p
  all_goals try exact False.elim (by simp only at h; omega)
  all_goals obtain ⟨(_|_|_|q),hq⟩ := q
  all_goals try exact False.elim (by simp only at h; omega)
  · exact PQ.unit a _
  · exact x
  · exact (S.comp a b c).app _ (y,x)
  · exact PQ.unit b _
  · exact y
  · exact PQ.unit c _

def lo : Fin 3 →o Fin 2 := ⟨fun p => if p = 0 then 0 else 1, by
  intro i j h; dsimp only; split <;> split <;> omega⟩
def hi : Fin 3 →o Fin 2 := ⟨fun p => if p = 2 then 1 else 0, by
  intro i j h; dsimp only; split <;> split <;> omega⟩

lemma val_congr (p q : Fin 3) (h : p ≤ q) (x x' : El a b d) (y y' : El b c d)
    (hx : lo p = 0 → lo q = 1 → x = x') (hy : hi p = 0 → hi q = 1 → y = y') :
    val p q h x y = val p q h x' y' := by
  fin_cases p <;> fin_cases q <;> try rfl
  all_goals first
    | (try rw [hx rfl rfl]); (try rw [hy rfl rfl]); try rfl

lemma val_nat (p q : Fin 3) (h : p ≤ q) (x : El a b d) (y : El b c d) (f : e ⟶ d) :
    val p q h ((S.Hom a b).map f.op x) ((S.Hom b c).map f.op y) =
      (S.Hom _ _).map f.op (val p q h x y) := by
  fin_cases p <;> fin_cases q <;> try rfl
  all_goals try exact absurd h (by decide)
  all_goals first
    | exact (S.id a).naturality_apply f.op PUnit.unit
    | exact (S.id b).naturality_apply f.op PUnit.unit
    | exact (S.id c).naturality_apply f.op PUnit.unit
    | exact congrArg (fun f : (S.Hom b c ⊗ S.Hom a b).obj (op d) ⟶ El a c e => f (y,x)) ((S.comp a b c).naturality f.op)

lemma val_unit (p : Fin 3) (x : El a b d) (y : El b c d) :
    val p p le_rfl x y = PQ.unit (col a b c p) _ := by fin_cases p <;> rfl

def Split (p q r : Fin 2) {T : Type u} (x y w : T) : Prop :=
  (p = 0 → q = 0 → r = 1 → w = y) ∧ (p = 0 → q = 1 → r = 1 → w = x)

lemma val_mul (p q r : Fin 3) (h : p ≤ q) (g : q ≤ r)
    (x y w : El a b d) (x' y' w' : El b c d)
    (l : Split (lo p) (lo q) (lo r) x y w) (t : Split (hi p) (hi q) (hi r) x' y' w') :
    val p r (h.trans g) w w' =
    (S.comp _ _ _).app _ (val q r g y y',val p q h x x') := by
  by_cases e : p = q
  · subst q
    rw [val_unit,PQ.unit_comp]
    exact val_congr _ _ _ _ _ _ _ (fun hp => l.1 hp hp) (fun hp => t.1 hp hp)
  by_cases f : q = r
  · subst r
    rw [val_unit,compUnit]
    exact val_congr _ _ _ _ _ _ _ (fun hp hq => l.2 hp hq hq) (fun hp hq => t.2 hp hq hq)
  have hp : p = 0 := by omega
  have hq : q = 1 := by omega
  have hr : r = 2 := by omega
  subst p q r
  rw [l.2 rfl rfl rfl,t.1 rfl rfl rfl]
  rfl

variable (s : V k →o V n) (r : V k →o Fin 2)
abbrev Δn (n : SimplexCategory) := stdSimplex.{u}.obj n

/-- Only crossed cuts are used by val. -/
def index (i j : V k) : hom.{u} i j ⟶ Δn n :=
  if h : r i = 0 ∧ r j = 1 then
    restrictW s r h.1 h.2 ≫ Wide.pinch.app n ≫ PQ.proj.app n
  else SSet.const (stdSimplex.objMk (OrderHom.const _ 0))

def atCut {X : SSet.{u}} (x : Δn n ⟶ X) (w : Path.{u} i j d) :=
  (index s r i j ≫ x).app (op d) w

lemma crossed {X : SSet.{u}} (x : Δn n ⟶ X) (w : Path.{u} i j d)
    (p : r i = 0) (q : r j = 1) :
    atCut s r x w = (Wide.pinch.app n ≫ PQ.proj.app n ≫ x).app (op d)
      (mk (trace s r p q w)) := by
  unfold atCut index
  rw [dite_eq_left ⟨p,q⟩]
  rfl

lemma splitCut {X : SSet.{u}} (x : Δn n ⟶ X) (w : Path.{u} i j d) (v : Path.{u} j z d) :
    Split (r i) (r j) (r z) (atCut s r x w) (atCut s r x v)
      (atCut s r x ((mul i j z).app (op d) (v,w))) := by
  constructor
  · intro p q h
    rw [crossed s r x _ p h,crossed s r x v q h,joinLow s r p q h w v]
  · intro p q h
    rw [crossed s r x _ p h,crossed s r x w p q,joinHigh s r p q h w v]

lemma preCut {X : SSet.{u}} (x : Δn n ⟶ X) (f : l ⟶ k) {i j : V l}
    (w : Path.{u} i j d) (p : r (f.toOrderHom i) = 0) (q : r (f.toOrderHom j) = 1) :
    atCut (s.comp f.toOrderHom) (r.comp f.toOrderHom) x w =
      atCut s r x (((action f).map i j).app (op d) w) := by
  rw [crossed _ _ x w p q,crossed s r x _ p q,tracePre]

lemma pushCut {X : SSet.{u}} (x : Δn m ⟶ X) (f : n ⟶ m)
    (w : Path.{u} i j d) (p : r i = 0) (q : r j = 1) :
    atCut s r (SSet.stdSimplex.map f ≫ x) w = atCut (f.toOrderHom.comp s) r x w := by
  rw [crossed _ _ _ w p q,crossed _ _ x w p q,tracePush,
    ← Category.assoc (PQ.proj.app n),← PQ.proj.naturality,Category.assoc,
    ← Category.assoc (Wide.pinch.app n),← Wide.pinch.naturality,Category.assoc]
  rfl

variable (R : V k →o Fin 3) (x : Δn n ⟶ S.Hom a b) (y : Δn n ⟶ S.Hom b c)
def raw (i j : V k) : hom i j ⟶ S.Hom (col a b c (R i)) (col a b c (R j)) where
  app d := ↾fun w => val (R i) (R j) (R.monotone (ordered w))
    (atCut s (lo.comp R) x w) (atCut s (hi.comp R) y w)
  naturality := by
    intro d e f
    apply ConcreteCategory.hom_ext
    intro w
    refine Eq.trans ?_ (val_nat _ _ (R.monotone (ordered w))
      (atCut s (lo.comp R) x w) (atCut s (hi.comp R) y w) f.unop)
    exact congrArg₂ (val _ _ _) ((index s (lo.comp R) i j ≫ x).naturality_apply f w)
      ((index s (hi.comp R) i j ≫ y).naturality_apply f w)

def diagram : SimplicialFunctor (V k) A where
  obj i := col a b c (R i)
  map := raw s R x y
  map_id i := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro w
    exact val_unit (R i) (atCut s (lo.comp R) x ((one i).app d w))
      (atCut s (hi.comp R) y ((one i).app d w))
  map_comp i j z := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨v,w⟩
    exact val_mul (R i) (R j) (R z) (R.monotone (ordered w)) (R.monotone (ordered v))
      _ _ _ _ _ _ (splitCut s (lo.comp R) x w v) (splitCut s (hi.comp R) y w v)

lemma diagramPre (f : l ⟶ k) :
    diagram (s.comp f.toOrderHom) (R.comp f.toOrderHom) x y =
      comp (action f) (diagram s R x y) := by
  refine mapExt (fun _ => rfl) ?_
  intro i j d w
  exact heq_of_eq (val_congr _ _ (R.monotone (f.toOrderHom.monotone (ordered w)))
    _ _ _ _ (preCut s (lo.comp R) x f w) (preCut s (hi.comp R) y f w))

def prism : Δn.{max u v} n ⊗ Δ[2] ⟶ CoherentNerve A where
  app _ := ↾fun v => diagram (stdSimplex.objEquiv v.1).toOrderHom
    (stdSimplex.objEquiv v.2).toOrderHom x y
  naturality := by
    intro i j f
    apply ConcreteCategory.hom_ext
    rintro ⟨u,v⟩
    exact diagramPre (stdSimplex.objEquiv u).toOrderHom (stdSimplex.objEquiv v).toOrderHom x y f.unop

lemma prismPush (f : m ⟶ n) :
    prism (SSet.stdSimplex.map f ≫ x) (SSet.stdSimplex.map f ≫ y) =
      SSet.stdSimplex.map f ▷ Δ[2] ≫ prism x y := by
  apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; rintro ⟨u,v⟩
  let s := (stdSimplex.objEquiv u).toOrderHom
  let R : V e.unop →o Fin 3 := (stdSimplex.objEquiv v).toOrderHom
  change diagram s R _ _ = diagram (f.toOrderHom.comp s) R x y
  refine mapExt (fun _ => rfl) ?_
  intro i j d w
  exact heq_of_eq (val_congr _ _ (R.monotone (ordered w))
    _ _ _ _ (pushCut s (lo.comp R) x f w) (pushCut s (hi.comp R) y f w))

open JointFoundations.FND08.Wide (rowUnit color objEq)
open JointFoundations.FND08.PQ (unit_heq)
abbrev face (t : Fin 3) : Fin 2 →o Fin 3 := (SimplexCategory.δ t).toOrderHom

lemma val_change {p q p' q' : Fin 3} (h : p ≤ q) (g : p' ≤ q')
    (hp : p = p') (hq : q = q') (u : El a b d) (v : El b c d) :
    HEq (val p q h u v) (val p' q' g u v) := by subst p q; rfl

lemma edge {a' b' : A} (t : Fin 3) (u : Δn n ⟶ S.Hom a' b')
    (v : (Wide.M a' b').obj (op n))
    (hv : Wide.Matches (n := n) v (Wide.pinch.app n ≫ PQ.proj.app n ≫ u))
    (ho : ∀ p, col a b c (face t p) = color a' b' p)
    (he : ∀ {k d} (s : V k →o V n) (r : V k →o Fin 2)
      {i j : V k} (w : Path.{u} i j d), r i = 0 → r j = 1 →
        HEq (val (face t 0) (face t 1) ((face t).monotone (by decide))
          (atCut s (lo.comp ((face t).comp r)) x w)
          (atCut s (hi.comp ((face t).comp r)) y w)) (atCut s r u w)) :
    side t (prism x y) = v.val := by
  apply NatTrans.ext; funext e; apply ConcreteCategory.hom_ext; rintro ⟨p,q⟩
  let s := (stdSimplex.objEquiv p).toOrderHom
  let r : V e.unop →o Fin 2 := (stdSimplex.objEquiv q).toOrderHom
  let R := (face t).comp r
  change diagram s R x y = Wide.dataOf v s r
  refine mapExt (fun i => (ho (r i)).trans (objEq v s r i).symm) ?_
  intro i j d w
  let X := atCut s (lo.comp R) x w
  let Y := atCut s (hi.comp R) y w
  by_cases h : r i = r j
  · exact (val_change (R.monotone (ordered w)) le_rfl rfl
      (congrArg (face t) h.symm) X Y).trans ((heq_of_eq (val_unit (R i) X Y)).trans
        ((unit_heq (ho (r i))).trans (rowUnit v s r w h).symm))
  have := r.monotone (ordered w)
  have h₀ : r i = 0 := by omega
  have h₁ : r j = 1 := by omega
  refine (val_change (R.monotone (ordered w)) ((face t).monotone (by decide : (0 : Fin 2) ≤ 1))
    (congrArg (face t) h₀) (congrArg (face t) h₁) X Y).trans ((he s r w h₀ h₁).trans ?_)
  rw [crossed s r u w h₀ h₁]
  exact (hv s r h₀ h₁ w).symm

lemma lowFace (r : V k →o Fin 2) : lo.comp ((face 2).comp r) = r := by
  apply OrderHom.ext; funext i
  change lo (face 2 (r i)) = r i
  generalize r i = p
  fin_cases p <;> rfl

lemma highFace (r : V k →o Fin 2) : hi.comp ((face 0).comp r) = r := by
  apply OrderHom.ext; funext i
  change hi (face 0 (r i)) = r i
  generalize r i = p
  fin_cases p <;> rfl

lemma bothFace (r : V k →o Fin 2) :
    lo.comp ((face 1).comp r) = r ∧ hi.comp ((face 1).comp r) = r := by
  constructor
  · apply OrderHom.ext; funext i
    change lo (face 1 (r i)) = r i
    generalize r i = p
    fin_cases p <;> rfl
  · apply OrderHom.ext; funext i
    change hi (face 1 (r i)) = r i
    generalize r i = p
    fin_cases p <;> rfl

variable (u : El a b n) (v : El b c n)
abbrev square := prism (yonedaEquiv.symm u) (yonedaEquiv.symm v)
end

variable {A : Type u} [S : SimplicialCategory.{u} A] {a b c : A}
variable {n : SimplexCategory} (u : El a b n) (v : El b c n)
open Wide (mk trace)
def theta : Comparison.{u} := fun a b => MappingProof.theta a b ≫ RightPinch _ _

lemma firstSide : side 2 (square u v) = ((theta a b).app (op n) u).val := by
  apply edge _ _ _ _ _ (MappingProof.theta_spec a b n u).2
  · intro p; fin_cases p <;> rfl
  intro k d s r i j w _ _
  rw [lowFace]
  rfl

lemma secondSide : side 0 (square u v) = ((theta b c).app (op n) v).val := by
  apply edge _ _ _ _ _ (MappingProof.theta_spec b c n v).2
  · intro p; fin_cases p <;> rfl
  intro k d s r i j w _ _
  rw [highFace]
  rfl

lemma thirdSide : side 1 (square u v) =
    ((theta a c).app (op n) ((S.comp a b c).app _ (v,u))).val := by
  apply edge _ _ _ _ _ (MappingProof.theta_spec a c n ((S.comp a b c).app _ (v,u))).2
  · intro p; fin_cases p <;> rfl
  intro k d s r i j w _ _
  rw [(bothFace r).1,(bothFace r).2,← yonedaEquiv_symm_comp]
  rfl

def triangle : (Tri (PQ.vertex a) (PQ.vertex b) (PQ.vertex c)).obj (op n) := by
  refine ⟨square u v,?_,?_,?_⟩
  · change (wideTests _ _).holds _ (side 2 (square u v))
    rw [firstSide]
    exact ((theta a b).app (op n) u).property
  · change (wideTests _ _).holds _ (side 0 (square u v))
    rw [secondSide]
    exact ((theta b c).app (op n) v).property
  · change (wideTests _ _).holds _ (side 1 (square u v))
    rw [thirdSide]
    exact ((theta a c).app (op n) _).property

def liftPair (a b c : A) : S.Hom b c ⊗ S.Hom a b ⟶
    Tri (PQ.vertex a) (PQ.vertex b) (PQ.vertex c) where
  app _ := ↾fun z => triangle z.2 z.1
  naturality := by
    intro i j f
    apply ConcreteCategory.hom_ext
    rintro ⟨v,u⟩
    apply Subtype.ext
    change square ((S.Hom a b).map f u) ((S.Hom b c).map f v) =
      SSet.stdSimplex.map f.unop ▷ Δ[2] ≫ square u v
    unfold square
    refine Eq.trans ?_ (prismPush (yonedaEquiv.symm u) (yonedaEquiv.symm v) f.unop)
    exact congrArg₂ prism (SSet.yonedaEquiv_symm_naturality_left f.unop u).symm
      (SSet.yonedaEquiv_symm_naturality_left f.unop v).symm

lemma shortEq (a b c : A) :
    liftPair a b c ≫ short _ _ _ = (β_ _ _).hom ≫ (theta a b ⊗ₘ theta b c) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨v,u⟩
  exact Prod.ext (Subtype.ext (firstSide u v)) (Subtype.ext (secondSide u v))

lemma longEq (a b c : A) :
    liftPair a b c ≫ long _ _ _ = S.comp a b c ≫ theta a c := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨v,u⟩
  exact Subtype.ext (thirdSide u v)

variable (W : Theory.{u})
lemma unitEq (a : A) :
    (theta a a).app _ (PQ.unit a (op ⦋0⦌)) =
      W.point (PQ.vertex a) (PQ.vertex a) (.id (PQ.vertex a)) := by
  obtain ⟨E,h,_⟩ := JointFoundations.FND08.Wide.Identification A a a
  apply (E ⦋0⦌).injective
  refine ((h _ _ _).mpr (MappingProof.theta_spec a a _ (PQ.unit a _)).2).trans ?_
  symm
  apply (h _ _ _).mpr
  intro k s r i j p q d w
  unfold Wide.dataOf
  rw [W.value]
  change HEq (PQ.unit a (op d)) ((yonedaEquiv.symm (PQ.unit a (op ⦋0⦌))).app (op d)
    ((Wide.pinch.{u}.app ⦋0⦌ ≫ PQ.proj.app ⦋0⦌).app _ (mk (trace s r p q w))))
  exact heq_of_eq ((S.id a).naturality_apply (stdSimplex.objEquiv
    ((Wide.pinch.{u}.app ⦋0⦌ ≫ PQ.proj.app ⦋0⦌).app _ (mk (trace s r p q w)))).op PUnit.unit)

lemma compatibility (h : LocallyKan A) [Quasicategory (CoherentNerve A)] (a b c : A) :
    compatible theta W a b c := by
  let P := PQ.vertex a
  let Q := PQ.vertex b
  let R := PQ.vertex c
  refine ⟨⟨liftPair a b c,shortEq a b c,longEq a b c⟩,?_,unitEq W a,?_,?_,?_⟩
  · obtain ⟨H,h₀,h₁,_⟩ := W.leftInv P Q R
    refine ⟨liftPair a b c ▷ Δ[1] ≫ H ≫ long P Q R,?_,?_⟩
    · rw [ι₀_comp_assoc,← Category.assoc ι₀,h₀,Category.assoc (short _ _ _),
        ← Category.assoc (liftPair a b c),shortEq,Category.assoc]
      rfl
    · rw [ι₁_comp_assoc,← Category.assoc ι₁,h₁,Category.id_comp]
      exact longEq a b c
  · exact (W.classes P Q).bijective.comp (MappingProof.theta_tests h a b).2.2.2.1
  · unfold onHom
    rw [Function.comp_apply,mapπ₀_mk,unitEq,W.represents,W.edges.unit]
  · intro x y
    have eq := W.triangle (triangle x y)
    have hs : (short P Q R).app _ (triangle x y) =
        ((theta a b).app _ x,(theta b c).app _ y) :=
      Prod.ext (Subtype.ext (firstSide x y)) (Subtype.ext (secondSide x y))
    have hl : (long P Q R).app _ (triangle x y) =
        (theta a c).app _ ((S.comp a b c).app _ (y,x)) := Subtype.ext (thirdSide x y)
    rw [hl,hs] at eq
    exact eq

lemma post {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (p : X ⟶ Y)
    {a b : X _⦋0⦌} {c d : Y _⦋0⦌} (ha : p.app _ a = c) (hb : p.app _ b = d)
    (x : (WideMap a b) _⦋0⦌) (y : (WideMap c d) _⦋0⦌) (e : y.val = x.val ≫ p) :
    HEq (W.classes c d (π₀.mk y)) (W.edges.push p (W.classes a b (π₀.mk x))) := by
  subst c d
  have h : y = (WideMapPost a b p).app _ x := Subtype.ext e
  rw [h]
  exact heq_of_eq (JointFoundations.FND08.WideComposition.postClass W p x)

lemma vertices (A : Type v) [SimplicialCategory.{u} A] :
    Function.Bijective (fun a : A => vertex (PQ.vertex a)) := by
  constructor
  · intro a b h
    exact congrArg (fun v : EdgeCategory (CoherentNerve A) => v.pt.obj 0) h
  · rintro ⟨x⟩
    exact ⟨x.obj 0,congrArg vertex (JointFoundations.FND08.Box.zero_ext (PQ.vertex (x.obj 0)) x rfl)⟩

end TriangleProof

open TriangleProof in
theorem JointFoundations.FND08.CoherentComposition.comparison :
    Specs.JointFoundations.FND08.CoherentComposition.result.{u} := by
  obtain ⟨W,H,_⟩ := JointFoundations.FND08.WideComposition.theory_exists.{u}
  refine ⟨theta,W,H,?_,?_,?_⟩
  · intro A S a b n x
    exact (MappingProof.theta_spec a b n x).2
  · intro A S h
    let := JointFoundations.FND08.coherentQuasicategory A h
    exact ⟨vertices A,this,fun a b c =>
      ⟨(MappingProof.theta_tests h a b).2.2,compatibility W h a b c⟩⟩
  · intro A B S U F a b
    refine ⟨fun n x => (MappingProof.theta_nat F a b n.unop x).2,?_⟩
    intro _ _ x
    obtain ⟨v,rfl⟩ := π₀.mk_surjective x
    exact post W (CoherentNerveMap F)
      (JointFoundations.FND08.Box.zero_ext _ (PQ.vertex (F.obj a)) rfl)
      (JointFoundations.FND08.Box.zero_ext _ (PQ.vertex (F.obj b)) rfl)
      ((theta a b).app _ v) ((theta _ _).app _ ((F.map a b).app _ v))
      (MappingProof.theta_nat F a b _ v).2

namespace LargeTriangle
open TriangleProof (El square prism prismPush edge lowFace highFace bothFace vertices post)
open Specs.JointFoundations.FND08.CoherentComposition.Large
open Wide (mk trace)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

variable {A B : Type v} [S : SimplicialCategory.{u} A] [T : SimplicialCategory.{u} B]
  {a b c : A} {n : SimplexCategory}

lemma wideModel (a b : A) :
    ∃ e : Wide.M a b ≅ Upl.{u,v} ((Models.R Wide.W).obj (S.Hom a b)),
      ∀ n z g, (e.hom.app (op n) z).down.down = g ↔ Wide.Matches (n := n) z g := by
  obtain ⟨E,h,k⟩ := JointFoundations.FND08.Wide.Identification A a b
  let e := NatIso.ofComponents (F := Wide.M a b)
    (G := Upl.{u,v} ((Models.R Wide.W).obj (S.Hom a b)))
    (fun n => Equiv.toIso (((E n.unop).trans Equiv.ulift.symm).trans Equiv.ulift.symm)) (by
      intro i j f
      apply ConcreteCategory.hom_ext
      intro x
      exact congrArg ULift.up (congrArg ULift.up (k f.unop x)))
  exact ⟨e,h⟩

def theta : Large.Comparison.{u,v} := fun a b =>
  SSet.uliftFunctor.{v,u}.map (Mapping.compare (Wide.pinch ≫ PQ.proj) _) ≫
    (wideModel a b).choose.inv

lemma matchesTheta (a b : A) (n : SimplexCategory) (x : El a b n) :
    Wide.Matches (n := n) ((theta a b).app _ ⟨x⟩)
      (Wide.pinch.app n ≫ PQ.proj.app n ≫ yonedaEquiv.symm x) := by
  apply ((wideModel a b).choose_spec _ _ _).mp
  change ((theta a b ≫ (wideModel a b).choose.hom).app (op n) ⟨x⟩).down.down = _
  unfold theta
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have e := MappingProof.formula JointFoundations.FND08.Models.modelAdjunction.2 x
  rw [NatTrans.comp_app,Category.assoc] at e
  exact e

lemma naturalTheta (F : SimplicialFunctor A B) (a b : A) (n : SimplexCategory) (x : El a b n) :
    ((theta (F.obj a) (F.obj b)).app _ ⟨(F.map a b).app _ x⟩).val =
      ((theta a b).app _ ⟨x⟩).val ≫ CoherentNerveMap F := by
  have h := @matchesTheta B T (F.obj a) (F.obj b) n ((F.map a b).app _ x)
  rw [← SSet.yonedaEquiv_symm_comp,← Category.assoc,← Category.assoc,
      Category.assoc (Wide.pinch.app n) (PQ.proj.app n)] at h
  obtain ⟨E,d,_⟩ := JointFoundations.FND08.Wide.Identification B (F.obj a) (F.obj b)
  obtain ⟨z,hz,hd⟩ := JointFoundations.FND08.Wide.Functorial F _ _ (matchesTheta a b n x)
  exact (congrArg Subtype.val ((E n).injective (((d _ _ _).mpr h).trans
    ((d _ _ _).mpr hd).symm))).trans hz

lemma upBij (X : SSet.{u}) : Function.Bijective (upComponents.{u,v} X) := by
  let down : π₀ (Upl.{u,v} X) → π₀ X :=
    π₀.lift (fun x => π₀.mk (X := X) x.down) fun _ _ e =>
      π₀.sound ⟨e.edge.down,congrArg ULift.down e.src_eq,congrArg ULift.down e.tgt_eq⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨down,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := π₀.mk_surjective x
    rfl
  · intro x
    obtain ⟨x,rfl⟩ := π₀.mk_surjective x
    rfl

lemma bij (h : LocallyKan A) (a b : A) :
    Function.Bijective (mapπ₀ (theta a b) ∘ upComponents.{u,v} (S.Hom a b)) := by
  let e := (wideModel a b).choose
  let f := Mapping.compare (Wide.pinch ≫ PQ.proj) (S.Hom a b)
  have := h a b
  have hf : Function.Bijective (mapπ₀ f) :=
    (JointFoundations.FND08.Mapping.models (S.Hom a b)).2.1.2.1
  have he : Function.Bijective (mapπ₀ e.inv) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨mapπ₀ e.hom,?_,?_⟩
    · intro x
      rw [← mapπ₀_comp_apply,Iso.inv_hom_id,mapπ₀_id_apply]
    · intro x
      rw [← mapπ₀_comp_apply,Iso.hom_inv_id,mapπ₀_id_apply]
  have eq : mapπ₀ (theta a b) ∘ upComponents.{u,v} (S.Hom a b) =
      mapπ₀ e.inv ∘ upComponents.{u,v} _ ∘ mapπ₀ f := by
    funext x
    obtain ⟨x,rfl⟩ := π₀.mk_surjective x
    rfl
  rw [eq]
  exact he.comp ((upBij _).comp hf)

variable (u : El a b n) (v : El b c n)
lemma firstSide : side 2 (square u v) = ((theta a b).app (op n) ⟨u⟩).val := by
  apply edge _ _ _ _ _ (matchesTheta a b n u)
  · intro p; fin_cases p <;> rfl
  intro k d s r i j w _ _
  rw [lowFace]
  rfl

lemma secondSide : side 0 (square u v) = ((theta b c).app (op n) ⟨v⟩).val := by
  apply edge _ _ _ _ _ (matchesTheta b c n v)
  · intro p; fin_cases p <;> rfl
  intro k d s r i j w _ _
  rw [highFace]
  rfl

lemma thirdSide : side 1 (square u v) =
    ((theta a c).app (op n) ⟨(S.comp a b c).app _ (v,u)⟩).val := by
  apply edge _ _ _ _ _ (matchesTheta a c n ((S.comp a b c).app _ (v,u)))
  · intro p; fin_cases p <;> rfl
  intro k d s r i j w _ _
  rw [(bothFace r).1,(bothFace r).2,← yonedaEquiv_symm_comp]
  rfl

def triangle : (Tri (PQ.vertex a) (PQ.vertex b) (PQ.vertex c)).obj (op n) := by
  refine ⟨square u v,?_,?_,?_⟩
  · change (wideTests _ _).holds _ (side 2 (square u v))
    rw [firstSide]
    exact ((theta a b).app (op n) ⟨u⟩).property
  · change (wideTests _ _).holds _ (side 0 (square u v))
    rw [secondSide]
    exact ((theta b c).app (op n) ⟨v⟩).property
  · change (wideTests _ _).holds _ (side 1 (square u v))
    rw [thirdSide]
    exact ((theta a c).app (op n) _).property

def liftPair (a b c : A) : Upl.{u,v} (S.Hom b c) ⊗ Upl.{u,v} (S.Hom a b) ⟶
    Tri (PQ.vertex a) (PQ.vertex b) (PQ.vertex c) where
  app _ := ↾fun z => triangle z.2.down z.1.down
  naturality := by
    intro i j f
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨v⟩,⟨u⟩⟩
    apply Subtype.ext
    change square ((S.Hom a b).map f u) ((S.Hom b c).map f v) =
      SSet.stdSimplex.map f.unop ▷ Δ[2] ≫ square u v
    unfold square
    refine Eq.trans ?_ (prismPush (yonedaEquiv.symm u) (yonedaEquiv.symm v) f.unop)
    exact congrArg₂ prism (SSet.yonedaEquiv_symm_naturality_left f.unop u).symm
      (SSet.yonedaEquiv_symm_naturality_left f.unop v).symm

lemma shortEq (a b c : A) :
    liftPair a b c ≫ short _ _ _ = (β_ _ _).hom ≫ (theta a b ⊗ₘ theta b c) := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨⟨v⟩,⟨u⟩⟩
  exact Prod.ext (Subtype.ext (firstSide u v)) (Subtype.ext (secondSide u v))

lemma longEq (a b c : A) :
    liftPair a b c ≫ long _ _ _ = upComp a b c ≫ theta a c := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨⟨v⟩,⟨u⟩⟩
  exact Subtype.ext (thirdSide u v)

variable (W : Theory.{max u v})
lemma unitEq (a : A) :
    (theta a a).app _ ⟨PQ.unit a (op ⦋0⦌)⟩ =
      W.point (PQ.vertex a) (PQ.vertex a) (.id (PQ.vertex a)) := by
  obtain ⟨E,h,_⟩ := JointFoundations.FND08.Wide.Identification A a a
  apply (E ⦋0⦌).injective
  refine ((h _ _ _).mpr (matchesTheta a a _ (PQ.unit a _))).trans ?_
  symm
  apply (h _ _ _).mpr
  intro k s r i j p q d w
  unfold Wide.dataOf
  rw [W.value]
  change HEq (PQ.unit a (op d)) ((yonedaEquiv.symm (PQ.unit a (op ⦋0⦌))).app (op d)
    ((Wide.pinch.{u}.app ⦋0⦌ ≫ PQ.proj.app ⦋0⦌).app _ (mk (trace s r p q w))))
  exact heq_of_eq ((S.id a).naturality_apply (stdSimplex.objEquiv
    ((Wide.pinch.{u}.app ⦋0⦌ ≫ PQ.proj.app ⦋0⦌).app _ (mk (trace s r p q w)))).op PUnit.unit)

lemma compatibility (h : LocallyKan A) [Quasicategory (CoherentNerve A)] (a b c : A) :
    Large.compatible theta W a b c := by
  let P := PQ.vertex a
  let Q := PQ.vertex b
  let R := PQ.vertex c
  refine ⟨⟨liftPair a b c,shortEq a b c,longEq a b c⟩,?_,unitEq W a,?_,?_,?_⟩
  · obtain ⟨H,h₀,h₁,_⟩ := W.leftInv P Q R
    refine ⟨liftPair a b c ▷ Δ[1] ≫ H ≫ long P Q R,?_,?_⟩
    · rw [ι₀_comp_assoc,← Category.assoc ι₀,h₀,Category.assoc (short _ _ _),
        ← Category.assoc (liftPair a b c),shortEq,Category.assoc]
      rfl
    · rw [ι₁_comp_assoc,← Category.assoc ι₁,h₁,Category.id_comp]
      exact longEq a b c
  · exact (W.classes P Q).bijective.comp (bij h a b)
  · unfold Large.onHom
    simp only [Function.comp_apply,upComponents,π₀.lift_mk,mapπ₀_mk]
    rw [unitEq W a,W.represents,W.edges.unit]
  · intro x y
    have eq := W.triangle (triangle x y)
    have hs : (short P Q R).app _ (triangle x y) =
        ((theta a b).app _ ⟨x⟩,(theta b c).app _ ⟨y⟩) :=
      Prod.ext (Subtype.ext (firstSide x y)) (Subtype.ext (secondSide x y))
    have hl : (long P Q R).app _ (triangle x y) =
        (theta a c).app _ ⟨(S.comp a b c).app _ (y,x)⟩ := Subtype.ext (thirdSide x y)
    rw [hl,hs] at eq
    exact eq

end LargeTriangle

open LargeTriangle in
theorem JointFoundations.FND08.CoherentComposition.comparisonLarge :
    Specs.JointFoundations.FND08.CoherentComposition.Large.result.{u,v} := by
  obtain ⟨W,H,_⟩ := JointFoundations.FND08.WideComposition.theory_exists.{max u v}
  refine ⟨theta,W,H,?_,?_,?_⟩
  · intro A S a b n x
    exact matchesTheta a b n x
  · intro A S h
    let := JointFoundations.FND08.coherentQuasicategory A h
    refine ⟨TriangleProof.vertices A,this,?_⟩
    intro a b c
    have := h a b
    exact ⟨⟨(JointFoundations.FND08.Mapping.models (S.Hom a b)).2.1,
      (wideModel a b).choose.symm,rfl⟩,compatibility W h a b c⟩
  · intro A B S U F a b
    refine ⟨fun n x => naturalTheta F a b n.unop x,?_⟩
    intro _ _ x
    obtain ⟨z,rfl⟩ := π₀.mk_surjective x
    exact TriangleProof.post W (CoherentNerveMap F)
      (JointFoundations.FND08.Box.zero_ext _ (PQ.vertex (F.obj a)) rfl)
      (JointFoundations.FND08.Box.zero_ext _ (PQ.vertex (F.obj b)) rfl)
      ((theta a b).app _ ⟨z⟩) ((theta _ _).app _ ⟨(F.map a b).app _ z⟩)
      (naturalTheta F a b _ z)
