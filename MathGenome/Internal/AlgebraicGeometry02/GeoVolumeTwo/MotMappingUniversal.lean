import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingUniversal

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.MappingUniversal
open GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotKan Pointwise Comparison SSet
variable {A B C D T U J Q : SSet.{u}}

open Mot.Kan
abbrev act (p : A ⟶ B) := (ihom Δ[1]).map p
abbrev base (f g : A ⟶ C) : paths f g ⟶ A := first _ _
abbrev leg (f g : A ⟶ C) : paths f g ⟶ Arr C := second _ _

lemma ev (a : T ⟶ Arr A) (p : A ⟶ B) (i : Fin 2) :
    (a ≫ act p) ≫ evalAt B 1 i = (a ≫ evalAt A 1 i) ≫ p := by
  rw [← end_uncurry,← end_uncurry,act,uncurry_natural_right,Category.assoc]

def pack {f g : A ⟶ C} (a : T ⟶ A) (e : T ⟶ Arr C)
    (s : e ≫ src C = a ≫ f) (t : e ≫ tgt C = a ≫ g) : T ⟶ paths f g :=
  pairOver a e (end_condition.mpr (by rw [end_uncurry,end_uncurry]; exact ⟨s,t⟩))

lemma endsOf {f g : A ⟶ C} (a : T ⟶ paths f g) :
    (a ≫ leg f g) ≫ src C = (a ≫ base f g) ≫ f ∧
    (a ≫ leg f g) ≫ tgt C = (a ≫ base f g) ≫ g := by
  have h := condition a
  rw [end_uncurry,end_uncurry] at h
  exact h

lemma mem {x y : Vertex C} (a : T ⟶ mappingSpace x y) :
    (a ≫ forgetEndpoints x y) ≫ src C = SSet.const x ∧
    (a ≫ forgetEndpoints x y) ≫ tgt C = SSet.const y := by
  have h := endsOf a
  rw [comp_const,comp_const] at h
  exact h

def restrictTo {x y : Vertex C} (a : T ⟶ Arr C)
    (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const y) :
    T ⟶ mappingSpace x y :=
  pack (toUnit _) a (by rw [comp_const]; exact s) (by rw [comp_const]; exact t)

lemma mapExt {x y : Vertex C} {a b : T ⟶ mappingSpace x y}
    (h : a ≫ forgetEndpoints x y = b ≫ forgetEndpoints x y) : a = b :=
  over_ext (SemiCartesianMonoidalCategory.toUnit_unique _ _) h

lemma extendFixed {x y : Vertex C} (h : Contractible (mappingSpace x y))
    {n} (e : (∂Δ[n] : SSet) ⟶ Arr C)
    (s : e ≫ src C = SSet.const x) (t : e ≫ tgt C = SSet.const y) :
    ∃ a : Δ[n] ⟶ Arr C, a ≫ src C = SSet.const x ∧ a ≫ tgt C = SSet.const y ∧
      ∂Δ[n].ι ≫ a = e := by
  obtain ⟨a,w⟩ := h n (restrictTo e s t)
  refine ⟨_,(mem a).1,(mem a).2,?_⟩
  rw [← Category.assoc,w]
  rfl

lemma goodAct [A.KanComplex] (e : T ⟶ Arr A) (p : A ⟶ B) :
    Good ((Pointwise.flip T B 1).symm (e ≫ act p)) := by
  rw [act,flip_map]
  exact good_map _ (kanGood _ _)

def expand (n : ℕ) : Δ[1] ⊗ Δ[n] ⟶ (Δ[n] : SSet.{u}) where
  app m := ↾fun z => stdSimplex.objMk
    ⟨fun j => if stdSimplex.asOrderHom z.1 j = 0 then stdSimplex.asOrderHom z.2 j else Fin.last n, by
      intro j k h
      have hx := (stdSimplex.asOrderHom z.2).monotone h
      have ht := (stdSimplex.asOrderHom z.1).monotone h
      dsimp only
      split_ifs with u v w
      · exact hx
      · exact Fin.le_last _
      · exact False.elim (u (le_antisymm (ht.trans_eq w) (Fin.zero_le _)))
      · exact le_rfl⟩
  naturality := by intros; rfl

lemma contract (n : ℕ) (z : Δ[n] ⟶ Q) :
    ∃ (e : Δ[n] ⟶ Arr Q) (x : Vertex Q), e ≫ src Q = z ∧ e ≫ tgt Q = SSet.const x := by
  refine ⟨curry (expand n ≫ z), z.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n)),?_,?_⟩
  · rw [src,← end_uncurry,uncurry_curry,← Category.assoc]
    have eq : MappingCore.atEnd 0 Δ[n] ≫ expand.{u} n = 𝟙 _ := by
      ext m y; apply stdSimplex.ext; intro; rfl
    rw [eq, Category.id_comp]
  · rw [tgt,← end_uncurry,uncurry_curry,← Category.assoc]
    exact const_comp (stdSimplex.obj₀Equiv.symm (Fin.last n)) z

lemma contract' (n : ℕ) (z : Δ[n] ⟶ Q) :
    ∃ (e : Δ[n] ⟶ Arr Q) (x : Vertex Q), e ≫ src Q = SSet.const x ∧ e ≫ tgt Q = z := by
  refine ⟨curry ((β_ _ _).hom ≫ shrink n ≫ z), z.app _ (stdSimplex.obj₀Equiv.symm 0),?_,?_⟩
  · rw [src,← end_uncurry,uncurry_curry]
    change ι₀ ≫ shrink n ≫ z = _
    rw [← Category.assoc,shrink_zero,const_comp]
  · rw [tgt,← end_uncurry,uncurry_curry]
    change ι₁ ≫ shrink n ≫ z = _
    rw [← Category.assoc,shrink_one,Category.id_comp]

/-- Contract the base simplex towards its last vertex, extend the composite using initiality, then cancel the equivalence relative to the boundary. -/
lemma qColim [C.Quasicategory] [Q.KanComplex] (b : Q ⟶ C) (c : Vertex C)
    (h : ∀ d, Contractible (mappingSpace c d)) : Trivial (base (SSet.const c) b) := by
  apply (GeoVolumeTwo.MotKan.boundary _).mp
  intro n
  refine ⟨fun {a z} sq => ?_⟩
  let i := ∂Δ[n].ι
  let e := a ≫ leg (SSet.const c) b
  obtain ⟨k,x,l,r⟩ := contract n z
  have s : e ≫ src C = SSet.const c := (endsOf a).1.trans (comp_const _ _)
  have t : e ≫ tgt C = i ≫ z ≫ b := by
    unfold e
    rw [(endsOf a).2,sq.w,Category.assoc]
  have u : (k ≫ act b) ≫ src C = z ≫ b := by rw [src,ev,l]
  have v : (k ≫ act b) ≫ tgt C = SSet.const (b.app _ x) := by rw [tgt,ev,r,const_comp]
  obtain ⟨d,m,p⟩ := Comparison.compose e (i ≫ k ≫ act b) (by rw [t,Category.assoc i,u])
  obtain ⟨w,w₀,w₁,j⟩ := extendFixed (h (b.app _ x)) (d ≫ edgeRestriction C 1)
    (by rw [(faceEnds d).1,m,s]) (by rw [(faceEnds d).2.1,p,Category.assoc,v,comp_const])
  obtain ⟨y,y₀,y₁,y₂⟩ := liftRight i (k ≫ act b) w d (v.trans w₁.symm) (goodAct k b) p j.symm
  let g := y ≫ edgeRestriction C 2
  have gs : g ≫ src C = z ≫ SSet.const c := by
    unfold g; rw [← (faceEnds y).1,y₁,w₀,comp_const]
  have gt : g ≫ tgt C = z ≫ b := by unfold g; rw [(faceEnds y).2.2,y₀,u]
  have ge : i ≫ g = e := by unfold g; rw [← Category.assoc,y₂,m]
  exact ⟨⟨pack z g gs gt,over_ext sq.w.symm ge,rfl⟩⟩

/-- For terminality contract from the first vertex and cancel on the other side. -/
lemma qLim [C.Quasicategory] [Q.KanComplex] (b : Q ⟶ C) (c : Vertex C)
    (h : ∀ d, Contractible (mappingSpace d c)) : Trivial (base b (SSet.const c)) := by
  apply (GeoVolumeTwo.MotKan.boundary _).mp
  intro n
  refine ⟨fun {a z} sq => ?_⟩
  let i := ∂Δ[n].ι
  let e := a ≫ leg b (SSet.const c)
  obtain ⟨k,x,l,r⟩ := contract' n z
  have t : e ≫ tgt C = SSet.const c := (endsOf a).2.trans (comp_const _ _)
  have s : e ≫ src C = i ≫ z ≫ b := by
    unfold e
    rw [(endsOf a).1,sq.w,Category.assoc]
  have v : (k ≫ act b) ≫ src C = SSet.const (b.app _ x) := by rw [src,ev,l,const_comp]
  have u : (k ≫ act b) ≫ tgt C = z ≫ b := by rw [tgt,ev,r]
  obtain ⟨d,m,p⟩ := Comparison.compose (i ≫ k ≫ act b) e (by rw [Category.assoc,u,s])
  obtain ⟨w,w₀,w₁,j⟩ := extendFixed (h (b.app _ x)) (d ≫ edgeRestriction C 1)
    (by rw [(faceEnds d).1,m,Category.assoc,v,comp_const]) (by rw [(faceEnds d).2.1,p,t])
  obtain ⟨y,y₀,y₁,y₂⟩ := liftLeft i (k ≫ act b) w d (v.trans w₀.symm) (goodAct k b) m j.symm
  let g := y ≫ edgeRestriction C 0
  have gs : g ≫ src C = z ≫ b := by unfold g; rw [← (faceEnds y).2.2,y₀,u]
  have gt : g ≫ tgt C = z ≫ SSet.const c := by
    unfold g; rw [← (faceEnds y).2.1,y₁,w₁,comp_const]
  have ge : i ≫ g = e := by unfold g; rw [← Category.assoc,y₂,p]
  exact ⟨⟨pack z g gs gt,over_ext sq.w.symm ge,rfl⟩⟩

namespace Square
open Pointwise.Prism
abbrev I := (Δ[1] : SSet.{u})
abbrev Sq := I ⊗ I
variable {m : SimplexCategoryᵒᵖ}
def raw (e : T ⟶ Arr (Arr C)) : Sq ⊗ T ⟶ C :=
  (α_ I I T).hom ≫ uncurry (uncurry e)
def tri (e : T ⟶ Arr (Arr C)) (i : Fin 2) : T ⟶ Tri C :=
  curry ((piece i ▷ T) ≫ raw e)

lemma triFace (e : T ⟶ Arr (Arr C)) (i : Fin 2) (j : Fin 3) :
    uncurry (tri e i ≫ edgeRestriction C j) =
      ((stdSimplex.δ j ≫ piece i) ▷ T) ≫ raw e := by
  rw [tri,edgeRestriction,uncurry_pre_app,uncurry_curry,← Category.assoc]
  rfl

lemma seam (e : T ⟶ Arr (Arr C)) :
    tri e 0 ≫ edgeRestriction C 1 = tri e 1 ≫ edgeRestriction C 1 := by
  apply uncurry_injective
  rw [triFace,triFace]
  have h : stdSimplex.δ 1 ≫ piece.{u} (n := 1) 0 = stdSimplex.δ 1 ≫ piece 1 := by
    apply SSet.yonedaEquiv.injective
    apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
  rw [h]

lemma bottom (e : T ⟶ Arr (Arr C)) :
    tri e 0 ≫ edgeRestriction C 2 = e ≫ src (Arr C) := by
  apply uncurry_injective
  rw [triFace,src,← end_uncurry,uncurry_natural_left]
  have h : stdSimplex.δ 2 ≫ piece.{u} (n := 1) 0 = ι₀ := by
    apply SSet.yonedaEquiv.injective
    apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
  rw [h]
  rfl

lemma top (e : T ⟶ Arr (Arr C)) :
    tri e 1 ≫ edgeRestriction C 0 = e ≫ tgt (Arr C) := by
  apply uncurry_injective
  rw [triFace,tgt,← end_uncurry,uncurry_natural_left]
  have h : stdSimplex.δ 0 ≫ piece.{u} (n := 1) 1 = ι₁ := by
    apply SSet.yonedaEquiv.injective
    apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
  rw [h]
  rfl

lemma left (e : T ⟶ Arr (Arr C)) :
    tri e 1 ≫ edgeRestriction C 2 = e ≫ act (src C) := by
  apply uncurry_injective
  rw [triFace,act,uncurry_natural_right,src,← end_uncurry]
  have h : stdSimplex.δ 2 ≫ piece.{u} (n := 1) 1 = MappingCore.atEnd 0 I := by
    apply SSet.yonedaEquiv.injective
    apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
  rw [h]
  rfl

lemma right (e : T ⟶ Arr (Arr C)) :
    tri e 0 ≫ edgeRestriction C 0 = e ≫ act (tgt C) := by
  apply uncurry_injective
  rw [triFace,act,uncurry_natural_right,tgt,← end_uncurry]
  have h : stdSimplex.δ 0 ≫ piece.{u} (n := 1) 0 = MappingCore.atEnd 1 I := by
    apply SSet.yonedaEquiv.injective
    apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> decide
  rw [h]
  rfl

lemma triPre (f : U ⟶ T) (e : T ⟶ Arr (Arr C)) (i : Fin 2) :
    tri (f ≫ e) i = f ≫ tri e i := by
  apply uncurry_injective
  rw [tri,uncurry_curry,tri,uncurry_natural_left,uncurry_curry,raw,raw,
    uncurry_natural_left,uncurry_natural_left]
  rfl

def idx (z : Chain.{u} 1 m) : (Δ[2] : SSet.{u}).obj m := stdSimplex.objEquiv.symm (total z)
variable (a : Fin 2 → (T ⟶ Tri C))
def coherent : Prop := a 0 ≫ edgeRestriction C 1 = a 1 ≫ edgeRestriction C 1

lemma compat (h : coherent a) (z : Chain.{u} 1 m) (x : T.obj m) {i j : Fin 2}
    (l : Fits z i) (r : Fits z j) :
    (uncurry (a i)).app m (idx z,x) = (uncurry (a j)).app m (idx z,x) := by
  have aux (s : Fits z 0) (t : Fits z 1) :
      (uncurry (a 0)).app m (idx z,x) = (uncurry (a 1)).app m (idx z,x) := by
    have eq : (stdSimplex.δ 1).app m z.1 = idx z := by
      apply stdSimplex.ext
      intro k
      have w : ∀ b c : Fin 2, (b = 0 → c ≤ 0) → (b = 1 → 1 ≤ c) →
          ((1 : Fin 3).succAbove b).val = b.val + c.val := by decide
      apply Fin.ext
      exact w _ _ (s k).1 (t k).2
    have p := congrArg uncurry h
    unfold edgeRestriction at p
    rw [uncurry_pre_app,uncurry_pre_app] at p
    let F (i : Fin 2) (b : (Δ[2] : SSet.{u}).obj m) := (uncurry (a i)).app m (b,x)
    let v : (Δ[1] ⊗ T : SSet.{u}).obj m := (z.1,x)
    have hp := ConcreteCategory.congr_hom (NatTrans.congr_app p m) v
    change F 0 ((stdSimplex.δ 1).app m z.1) = F 1 ((stdSimplex.δ 1).app m z.1) at hp
    exact (congrArg (F 0) eq).symm.trans (hp.trans (congrArg (F 1) eq))
  fin_cases i <;> fin_cases j
  · rfl
  · exact aux l r
  · exact (aux r l).symm
  · rfl

def join (h : coherent a) : Sq ⊗ T ⟶ C where
  app m := ↾fun z => (uncurry (a (fits_some z.1).choose)).app m (idx z.1,z.2)
  naturality := by
    intro m l f
    ext z
    let y := Sq.map f z.1
    have w : Fits y (fits_some z.1).choose :=
      fun t => (fits_some z.1).choose_spec (f.unop.toOrderHom t)
    change (uncurry (a (fits_some y).choose)).app l (idx y,T.map f z.2) =
      C.map f ((uncurry (a (fits_some z.1).choose)).app m (idx z.1,z.2))
    rw [compat a h y _ (fits_some y).choose_spec w]
    let v : (Δ[2] ⊗ T : SSet.{u}).obj m := (idx z.1,z.2)
    exact ConcreteCategory.congr_hom ((uncurry (a (fits_some z.1).choose)).naturality f) v

lemma joinPiece (h : coherent a) (i : Fin 2) :
    (piece i ▷ T) ≫ join a h = uncurry (a i) := by
  ext m z
  let y := (piece i).app m z.1
  have w : Fits y i := by
    intro t
    have aux : ∀ (i : Fin 2) (j : Fin 3),
        ((time (n := 1) i).toOrderHom j = 0 → i.predAbove j ≤ i) ∧
        ((time (n := 1) i).toOrderHom j = 1 → i ≤ i.predAbove j) := by decide
    exact aux i (stdSimplex.asOrderHom z.1 t)
  have e : idx y = z.1 := by
    apply stdSimplex.ext
    intro t
    apply Fin.ext
    have aux : ∀ (i : Fin 2) (j : Fin 3),
        ((time (n := 1) i).toOrderHom j).val + (i.predAbove j).val = j.val := by decide
    exact aux i (stdSimplex.asOrderHom z.1 t)
  change (uncurry (a (fits_some y).choose)).app m (idx y,z.2) = _
  rw [compat a h y _ (fits_some y).choose_spec w,e]
  rfl

/-- Glue the two triangles of the square over the entire parameter object. -/
lemma glue (b d : T ⟶ Tri C) (h : b ≫ edgeRestriction C 1 = d ≫ edgeRestriction C 1) :
    ∃ e : T ⟶ Arr (Arr C), tri e 0 = b ∧ tri e 1 = d := by
  let v : Fin 2 → (T ⟶ Tri C) := ![b,d]
  have hv : coherent v := h
  let e := curry (curry ((α_ I I T).inv ≫ join v hv))
  have w : raw e = join v hv := by
    unfold raw e
    rw [uncurry_curry,uncurry_curry,Iso.hom_inv_id_assoc]
  have p (i : Fin 2) : tri e i = v i := by
    rw [tri,w,joinPiece,curry_uncurry]
  exact ⟨e,p 0,p 1⟩

lemma ext {e g : T ⟶ Arr (Arr C)} (h : tri e 0 = tri g 0) (k : tri e 1 = tri g 1) :
    e = g := by
  have w (i : Fin 2) : (piece i ▷ T) ≫ raw e = (piece i ▷ T) ≫ raw g := by
    have p : tri e i = tri g i := by fin_cases i; exact h; exact k
    exact curry_injective p
  have p : curry ((β_ T Sq).hom ≫ raw e) = curry ((β_ T Sq).hom ≫ raw g) := by
    apply square_ext <;> apply uncurry_injective <;>
      rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_curry]
    · exact congrArg ((β_ T Δ[2]).hom ≫ ·) (w 0)
    · exact congrArg ((β_ T Δ[2]).hom ≫ ·) (w 1)
  exact uncurry_injective (uncurry_injective ((cancel_epi (α_ I I T).hom).mp
    ((cancel_epi (β_ T Sq).hom).mp (curry_injective p))))
end Square

variable {f g : A ⟶ C}

lemma arrSides (e : T ⟶ Arr (paths f g)) :
    (e ≫ act (leg f g)) ≫ act (src C) = (e ≫ act (base f g)) ≫ act f ∧
    (e ≫ act (leg f g)) ≫ act (tgt C) = (e ≫ act (base f g)) ≫ act g := by
  have h := endsOf (𝟙 (paths f g))
  rw [Category.id_comp,Category.id_comp] at h
  unfold act
  rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,
    ← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,h.1,h.2]
  exact ⟨rfl,rfl⟩

lemma arrExt {e d : T ⟶ Arr (paths f g)}
    (a : e ≫ act (base f g) = d ≫ act (base f g))
    (b : e ≫ act (leg f g) = d ≫ act (leg f g)) : e = d := by
  apply uncurry_injective
  apply over_ext
  · exact (uncurry_natural_right _ _).symm.trans ((congrArg uncurry a).trans (uncurry_natural_right _ _))
  · exact (uncurry_natural_right _ _).symm.trans ((congrArg uncurry b).trans (uncurry_natural_right _ _))

lemma bundle (d : T ⟶ Arr A) (w : T ⟶ Arr (Arr C))
    (s : w ≫ act (src C) = d ≫ act f) (t : w ≫ act (tgt C) = d ≫ act g) :
    ∃ e : T ⟶ Arr (paths f g), e ≫ act (base f g) = d ∧ e ≫ act (leg f g) = w := by
  have h := congrArg uncurry s
  have k := congrArg uncurry t
  unfold act at h k
  rw [uncurry_natural_right,uncurry_natural_right] at h k
  refine ⟨curry (pack (uncurry d) (uncurry w) h k),?_,?_⟩ <;>
    apply uncurry_injective <;> rw [act,uncurry_natural_right,uncurry_curry] <;> rfl

lemma fixedGood (d : T ⟶ Arr A) (y : Vertex C) :
    Good ((Pointwise.flip T C 1).symm (d ≫ act (SSet.const y))) := by
  have h := unitKan.{u}
  have w : SSet.const (X := A) y = toUnit A ≫ SSet.const y := (comp_const _ _).symm
  rw [w,act,Functor.map_comp,← Category.assoc]
  exact goodAct _ _

open Square
/-- Extend the triangle containing the fixed leg first. The constant side then allows a special outer horn lift for the other triangle. -/
lemma fillCol [C.Quasicategory] (i : U ⟶ T) [Mono i] (d : T ⟶ Arr A)
    (y : Vertex C) (g : A ⟶ C) (b : T ⟶ Arr C) (w : U ⟶ Arr (Arr C))
    (bs : b ≫ src C = (d ≫ act (SSet.const y)) ≫ src C)
    (bt : b ≫ tgt C = (d ≫ act g) ≫ src C)
    (u : w ≫ src (Arr C) = i ≫ b)
    (l : w ≫ act (src C) = i ≫ d ≫ act (SSet.const y))
    (r : w ≫ act (tgt C) = i ≫ d ≫ act g) :
    ∃ z : T ⟶ Arr (Arr C), z ≫ act (src C) = d ≫ act (SSet.const y) ∧
      z ≫ act (tgt C) = d ≫ act g ∧ z ≫ src (Arr C) = b ∧ i ≫ z = w := by
  obtain ⟨a,a₂,a₀,ia⟩ := liftSpine i b (d ≫ act g) (tri w 0) bt
    ((bottom w).trans u) ((right w).trans r)
  obtain ⟨v,v₂,v₁,iv⟩ := liftLeft i (d ≫ act (SSet.const y)) (a ≫ edgeRestriction C 1)
    (tri w 1) (by rw [(faceEnds a).1,a₂,bs]) (fixedGood d y) ((left w).trans l)
    (by rw [← Category.assoc,ia,seam])
  obtain ⟨z,j,k⟩ := Square.glue a v v₁.symm
  refine ⟨z,by rw [← left,k,v₂],by rw [← right,j,a₀],by rw [← bottom,j,a₂],?_⟩
  apply Square.ext <;> rw [triPre]
  · rw [j,ia]
  · rw [k,iv]

lemma fillLim [C.Quasicategory] (i : U ⟶ T) [Mono i] (d : T ⟶ Arr A)
    (y : Vertex C) (f : A ⟶ C) (b : T ⟶ Arr C) (w : U ⟶ Arr (Arr C))
    (bs : b ≫ src C = (d ≫ act f) ≫ tgt C)
    (bt : b ≫ tgt C = (d ≫ act (SSet.const y)) ≫ tgt C)
    (u : w ≫ tgt (Arr C) = i ≫ b)
    (l : w ≫ act (src C) = i ≫ d ≫ act f)
    (r : w ≫ act (tgt C) = i ≫ d ≫ act (SSet.const y)) :
    ∃ z : T ⟶ Arr (Arr C), z ≫ act (src C) = d ≫ act f ∧
      z ≫ act (tgt C) = d ≫ act (SSet.const y) ∧ z ≫ tgt (Arr C) = b ∧ i ≫ z = w := by
  obtain ⟨a,a₂,a₀,ia⟩ := liftSpine i (d ≫ act f) b (tri w 1) bs.symm
    ((left w).trans l) ((top w).trans u)
  obtain ⟨v,v₀,v₁,iv⟩ := liftRight i (d ≫ act (SSet.const y)) (a ≫ edgeRestriction C 1)
    (tri w 0) (by rw [(faceEnds a).2.1,a₀,bt]) (fixedGood d y) ((right w).trans r)
    (by rw [← Category.assoc,ia,seam])
  obtain ⟨z,j,k⟩ := Square.glue v a v₁
  refine ⟨z,by rw [← left,k,a₂],by rw [← right,j,v₀],by rw [← top,k,a₀],?_⟩
  apply Square.ext <;> rw [triPre]
  · rw [j,iv]
  · rw [k,ia]

abbrev atI (i : Fin 2) (C : SSet.{u}) := evalAt C 1 i

def chooseEnd {X : Sort*} (i : Fin 2) (x y : X) := if i = 0 then x else y
abbrev between (i : Fin 2) (x y : Vertex A) :=
  mappingSpace (chooseEnd i x y) (chooseEnd i y x)
abbrev incl (i : Fin 2) (x y : Vertex A) : between i x y ⟶ Arr A := forgetEndpoints _ _

lemma endPair (i : Fin 2) (x y : Vertex A) (d : T ⟶ between i x y) :
    (d ≫ incl i x y) ≫ atI i A = SSet.const x ∧
    (d ≫ incl i x y) ≫ atI i.rev A = SSet.const y := by
  fin_cases i
  · exact mem d
  · exact ⟨(mem d).2,(mem d).1⟩

lemma intoPair (i : Fin 2) (x y : Vertex A) (d : T ⟶ Arr A)
    (s : d ≫ atI i A = SSet.const x) (t : d ≫ atI i.rev A = SSet.const y) :
    ∃ p : T ⟶ between i x y, p ≫ incl i x y = d := by
  fin_cases i
  · exact ⟨restrictTo d s t,rfl⟩
  · exact ⟨restrictTo d t s,rfl⟩

abbrev fiberAt (f g : A ⟶ C) (x : Vertex A) := mappingSpace (f.app _ x) (g.app _ x)
abbrev inc (f g : A ⟶ C) (x : Vertex A) : fiberAt f g x ⟶ Arr C := forgetEndpoints _ _

def intoPaths (f g : A ⟶ C) (x : Vertex A) : fiberAt f g x ⟶ paths f g :=
  pack (SSet.const x) (inc f g x)
    (by rw [const_comp]; simpa only [Category.id_comp] using (mem (𝟙 (fiberAt f g x))).1)
    (by rw [const_comp]; simpa only [Category.id_comp] using (mem (𝟙 (fiberAt f g x))).2)

lemma factorAt (x : Vertex A) (a : T ⟶ paths f g) (h : a ≫ base f g = SSet.const x) :
    ∃ q : T ⟶ fiberAt f g x, q ≫ intoPaths f g x = a := by
  obtain ⟨s,t⟩ := endsOf a
  rw [h,const_comp] at s t
  exact ⟨restrictTo _ s t,over_ext h.symm rfl⟩

lemma intoInj (x : Vertex A) {a b : T ⟶ fiberAt f g x}
    (h : a ≫ intoPaths f g x = b ≫ intoPaths f g x) : a = b :=
  mapExt (congrArg (· ≫ leg f g) h)

abbrev start (i : Fin 2) (c : Vertex (paths f g)) (x : Vertex A) :=
  chooseEnd i (SSet.const c) (intoPaths f g x)
abbrev finish (i : Fin 2) (c : Vertex (paths f g)) (x : Vertex A) :=
  chooseEnd i (intoPaths f g x) (SSet.const c)
/-- Arrows between the universal cone or cocone and a variable one with apex x. The fixed end is at time i. -/
abbrev R (i : Fin 2) (c : Vertex (paths f g)) (x : Vertex A) :=
  paths (start i c x) (finish i c x)
abbrev q (i : Fin 2) (c : Vertex (paths f g)) (x : Vertex A) : R i c x ⟶ fiberAt f g x :=
  base _ _
abbrev arrow (i : Fin 2) (c : Vertex (paths f g)) (x : Vertex A) :
    R i c x ⟶ Arr (paths f g) := leg _ _

variable (i : Fin 2) (c : Vertex (paths f g)) (x : Vertex A)
lemma arrowEnds :
    arrow i c x ≫ atI i _ = SSet.const c ∧
    arrow i c x ≫ atI i.rev _ = q i c x ≫ intoPaths f g x := by
  obtain ⟨s,t⟩ := endsOf (𝟙 (R i c x))
  rw [Category.id_comp,Category.id_comp] at s t
  fin_cases i
  · exact ⟨s.trans (comp_const _ _),t⟩
  · exact ⟨t.trans (comp_const _ _),s⟩

lemma arrowExt {a b : T ⟶ R i c x} (h : a ≫ arrow i c x = b ≫ arrow i c x) : a = b := by
  apply over_ext _ h
  apply intoInj x
  change (a ≫ q i c x) ≫ _ = (b ≫ q i c x) ≫ _
  rw [Category.assoc,Category.assoc,← (arrowEnds i c x).2,← Category.assoc,h,Category.assoc]

lemma fromArrow (e : T ⟶ Arr (paths f g)) (s : e ≫ atI i _ = SSet.const c)
    (t : (e ≫ atI i.rev _) ≫ base f g = SSet.const x) :
    ∃ a : T ⟶ R i c x, a ≫ arrow i c x = e := by
  obtain ⟨b,h⟩ := factorAt x _ t
  fin_cases i
  · exact ⟨pack (f := SSet.const c) (g := intoPaths f g x) b e
      (s.trans (comp_const _ _).symm) h.symm,rfl⟩
  · exact ⟨pack (f := intoPaths f g x) (g := SSet.const c) b e
      h.symm (s.trans (comp_const _ _).symm),rfl⟩

abbrev foot (c : Vertex (paths f g)) : Vertex A := c.val.1
abbrev bar (c : Vertex (paths f g)) : Vertex (Arr C) := c.val.2
abbrev W := arrow i c x ≫ act (leg f g)

lemma wEnds :
    W i c x ≫ atI i _ = SSet.const (bar c) ∧
    W i c x ≫ atI i.rev _ = q i c x ≫ inc f g x := by
  unfold W atI
  rw [ev,ev,(arrowEnds i c x).1,(arrowEnds i c x).2,const_comp]
  exact ⟨rfl,rfl⟩

lemma projection :
    ∃ p : R i c x ⟶ between i (foot c) x,
      p ≫ incl i (foot c) x = arrow i c x ≫ act (base f g) := by
  apply intoPair
  · rw [atI,ev,(arrowEnds i c x).1,const_comp]; rfl
  · rw [atI,ev,(arrowEnds i c x).2]
    change q i c x ≫ SSet.const x = SSet.const x
    rw [comp_const]

variable {i c x} {p : R i c x ⟶ between i (foot c) x}
def Projects (p : R i c x ⟶ between i (foot c) x) : Prop :=
  p ≫ incl i (foot c) x = arrow i c x ≫ act (base f g)

lemma detectR (hp : Projects p) {a b : T ⟶ R i c x} (h : a ≫ p = b ≫ p)
    (k : a ≫ W i c x = b ≫ W i c x) : a = b := by
  apply arrowExt i c x
  apply arrExt
  · rw [Category.assoc,Category.assoc,← hp,← Category.assoc,h,Category.assoc]
  · rw [Category.assoc,Category.assoc]; exact k

/-- Recover an arrow between cones from its apex arrow and its square of legs. -/
lemma realize (hp : Projects p) (d : T ⟶ between i (foot c) x) (w : T ⟶ Arr (Arr C))
    (l : w ≫ act (src C) = (d ≫ incl i (foot c) x) ≫ act f)
    (r : w ≫ act (tgt C) = (d ≫ incl i (foot c) x) ≫ act g)
    (s : w ≫ atI i _ = SSet.const (bar c)) :
    ∃ a : T ⟶ R i c x, a ≫ p = d ∧ a ≫ W i c x = w := by
  obtain ⟨e,m,n⟩ := bundle _ _ l r
  obtain ⟨u,v⟩ := endPair _ _ _ d
  have k : e ≫ atI i _ = SSet.const c := by
    apply over_ext
    · change (e ≫ atI i _) ≫ base f g = SSet.const c ≫ base f g
      rw [atI,← ev,m,u,const_comp]; rfl
    · change (e ≫ atI i _) ≫ leg f g = SSet.const c ≫ leg f g
      rw [atI,← ev,n,s,const_comp]; rfl
  obtain ⟨a,j⟩ := fromArrow i c x e k (by rw [atI,← ev,m]; exact v)
  refine ⟨a,mapExt ?_,?_⟩
  · change (a ≫ p) ≫ incl i (foot c) x = _
    rw [Category.assoc,hp,← Category.assoc,j,m]
  · rw [W,← Category.assoc,j,n]

def Fill (i : Fin 2) (c : Vertex (paths f g)) (x : Vertex A) : Prop :=
  ∀ {U T : SSet.{u}} (j : U ⟶ T) [Mono j] (d : T ⟶ between i (foot c) x)
    (w : U ⟶ Arr (Arr C)),
    w ≫ atI i _ = j ≫ SSet.const (bar c) →
    w ≫ act (src C) = j ≫ (d ≫ incl i (foot c) x) ≫ act f →
    w ≫ act (tgt C) = j ≫ (d ≫ incl i (foot c) x) ≫ act g →
    ∃ z : T ⟶ Arr (Arr C), z ≫ act (src C) = (d ≫ incl i (foot c) x) ≫ act f ∧
      z ≫ act (tgt C) = (d ≫ incl i (foot c) x) ≫ act g ∧
      z ≫ atI i _ = SSet.const (bar c) ∧ j ≫ z = w

lemma pTrivial (hp : Projects p) (hf : Fill i c x) : Trivial p := by
  intro U T j hj
  have : Mono j := hj
  refine ⟨fun {a d} sq => ?_⟩
  have ha : a ≫ arrow i c x ≫ act (base f g) = j ≫ d ≫ incl i (foot c) x := by
    rw [← hp,← Category.assoc,sq.w,Category.assoc]
  obtain ⟨z,l,r,s,k⟩ := hf j d (a ≫ W i c x)
    (by rw [Category.assoc,(wEnds i c x).1,comp_const,comp_const])
    (by rw [Category.assoc,W,(arrSides _).1,← Category.assoc a,ha,Category.assoc])
    (by rw [Category.assoc,W,(arrSides _).2,← Category.assoc a,ha,Category.assoc])
  obtain ⟨b,u,v⟩ := realize hp d z l r s
  exact ⟨⟨b,detectR hp (by rw [Category.assoc,u,sq.w]) (by rw [Category.assoc,v,k]),u⟩⟩

def deg (i : Fin 2) (e : T ⟶ Arr C) : T ⟶ Tri C :=
  curry ((stdSimplex.σ i ▷ T) ≫ uncurry e)

lemma degFace (i : Fin 2) (e : T ⟶ Arr C) (j : Fin 3) :
    uncurry (deg i e ≫ edgeRestriction C j) =
    ((stdSimplex.δ j ≫ stdSimplex.σ i) ▷ T) ≫ uncurry e := by
  rw [deg,edgeRestriction,uncurry_pre_app,uncurry_curry,← Category.assoc]; rfl

lemma degId (i : Fin 2) (e : T ⟶ Arr C) (j : Fin 3)
    (h : j = i.castSucc ∨ j = i.succ) :
    deg i e ≫ edgeRestriction C j = e := by
  have w : stdSimplex.δ j ≫ stdSimplex.σ.{u} i = 𝟙 Δ[1] := by
    rcases h with rfl | rfl <;> fin_cases i <;>
      apply SSet.yonedaEquiv.injective <;> apply stdSimplex.objEquiv.injective <;> decide
  apply uncurry_injective
  rw [degFace,w,id_whiskerRight,Category.id_comp]

lemma degConst (i : Fin 2) (e : T ⟶ Arr C) (d : T ⟶ Arr A) (y : Vertex C)
    (j : Fin 3) (h : e ≫ atI i C = SSet.const y)
    (hj : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0)) :
    deg i e ≫ edgeRestriction C j = d ≫ act (SSet.const y) := by
  have w : stdSimplex.δ j ≫ stdSimplex.σ.{u} i =
      SSet.const (stdSimplex.const 1 i _) := by
    rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      apply SSet.yonedaEquiv.injective <;> apply stdSimplex.objEquiv.injective <;> decide
  apply uncurry_injective
  rw [degFace,w,act,uncurry_natural_right,comp_const]
  change (snd Δ[1] T ≫ MappingCore.atEnd i T) ≫ uncurry e = _
  rw [Category.assoc,end_uncurry,h,comp_const]

lemma barEnds (c : Vertex (paths f g)) (T : SSet.{u}) :
    SSet.const (X := T) (bar c) ≫ src C = SSet.const (foot c) ≫ f ∧
    SSet.const (X := T) (bar c) ≫ tgt C = SSet.const (foot c) ≫ g := by
  have h := endsOf (SSet.const (X := T) c)
  rw [const_comp,const_comp (g := base f g)] at h
  exact h

lemma barPair (i : Fin 2) (c : Vertex (paths f g)) (x : Vertex A)
    (d : T ⟶ between i (foot c) x) :
    SSet.const (X := T) (bar c) ≫ src C = ((d ≫ incl i (foot c) x) ≫ act f) ≫ atI i C ∧
    SSet.const (X := T) (bar c) ≫ tgt C = ((d ≫ incl i (foot c) x) ≫ act g) ≫ atI i C := by
  rw [atI,ev,ev,(endPair _ _ _ d).1]
  exact barEnds c T

lemma barIncl (i : Fin 2) (c : Vertex (paths f g)) (x : Vertex A) :
    SSet.const (bar c) ≫ src C = (incl i (foot c) x ≫ act f) ≫ atI i C ∧
    SSet.const (bar c) ≫ tgt C = (incl i (foot c) x ≫ act g) ≫ atI i C := by
  simpa only [Category.id_comp] using barPair i c x (𝟙 _)

/-- The square defines a section of the apex projection. Composing this section with the other trivial fibration gives the comparison. -/
lemma compare [A.Quasicategory] [C.Quasicategory]
    (i : Fin 2) (c : Vertex (paths f g)) (x : Vertex A)
    (hq : Trivial (q i c x)) (hf : Fill i c x)
    (z : between i (foot c) x ⟶ Arr (Arr C))
    (l : z ≫ act (src C) = incl i (foot c) x ≫ act f)
    (r : z ≫ act (tgt C) = incl i (foot c) x ≫ act g)
    (s : z ≫ atI i _ = SSet.const (bar c)) :
    ∃ e : between i (foot c) x ⟶ fiberAt f g x,
      WeakEquivalence e ∧ z ≫ atI i.rev _ = e ≫ inc f g x := by
  obtain ⟨p,h⟩ := projection i c x
  have hp : Projects p := h
  obtain ⟨a,u,v⟩ := realize hp (𝟙 _) z (by rw [Category.id_comp,l]) (by rw [Category.id_comp,r]) s
  have : (between i (foot c) x).KanComplex := mappingKan _ _
  have : (fiberAt f g x).KanComplex := mappingKan _ _
  refine ⟨a ≫ q i c x, (weakIso _).mpr
    ((sectionIso p (pTrivial hp hf) a u).comp (trivialIso _ hq)),?_⟩
  rw [← v,Category.assoc,(wEnds _ _ _).2,Category.assoc]

lemma col [A.Quasicategory] [C.Quasicategory] (y : Vertex C) (g : A ⟶ C)
    (x : Vertex A) (c : Vertex (paths (SSet.const y) g))
    (h : ∀ d, Contractible (mappingSpace c d)) :
    ∃ (e : mappingSpace (foot c) x ⟶ fiberAt (SSet.const y) g x)
      (t : mappingSpace (foot c) x ⟶ Tri C),
      WeakEquivalence e ∧ t ≫ edgeRestriction C 2 = SSet.const (bar c) ∧
      t ≫ edgeRestriction C 0 = forgetEndpoints _ _ ≫ act g ∧
      t ≫ edgeRestriction C 1 = e ≫ inc (SSet.const y) g x := by
  have : (paths (SSet.const y) g).Quasicategory := pathsQuasi _ _
  have : (fiberAt (SSet.const y) g x).KanComplex := mappingKan _ _
  have hq : Trivial (q 0 c x) := qColim (intoPaths (SSet.const y) g x) c h
  have hf : Fill 0 c x := by
    intro U T j _ d w s l r
    exact fillCol j (d ≫ incl 0 (foot c) x) y g _ w
      (barPair 0 c x d).1 (barPair 0 c x d).2 s l r
  obtain ⟨s,t⟩ := barIncl 0 c x
  obtain ⟨a,k,m⟩ := Comparison.compose (SSet.const (bar c)) (incl 0 (foot c) x ≫ act g) t
  let d := a ≫ edgeRestriction C 1
  have ds : d ≫ atI 0 C = SSet.const y := by
    change (a ≫ edgeRestriction C 1) ≫ src C = _
    rw [(faceEnds a).1,k,(barEnds c _).1,comp_const]
  obtain ⟨z,u,v⟩ := Square.glue a (deg 0 d) (degId 0 d 1 (.inr rfl)).symm
  obtain ⟨e,he,w⟩ := compare 0 c x hq hf z
    (by rw [← left,v]; exact degConst 0 d _ y 2 ds (.inl ⟨rfl,rfl⟩))
    (by rw [← right,u,m]) (by rw [atI,← bottom,u,k])
  refine ⟨e,a,he,k,m,?_⟩
  change d = e ≫ inc (SSet.const y) g x
  rw [← w]
  exact ((top z).symm.trans (by rw [v]; exact degId 0 d 0 (.inl rfl))).symm

lemma lim [A.Quasicategory] [C.Quasicategory] (y : Vertex C) (f : A ⟶ C)
    (x : Vertex A) (c : Vertex (paths f (SSet.const y)))
    (h : ∀ d, Contractible (mappingSpace d c)) :
    ∃ (e : mappingSpace x (foot c) ⟶ fiberAt f (SSet.const y) x)
      (t : mappingSpace x (foot c) ⟶ Tri C),
      WeakEquivalence e ∧ t ≫ edgeRestriction C 0 = SSet.const (bar c) ∧
      t ≫ edgeRestriction C 2 = forgetEndpoints _ _ ≫ act f ∧
      t ≫ edgeRestriction C 1 = e ≫ inc f (SSet.const y) x := by
  have : (paths f (SSet.const y)).Quasicategory := pathsQuasi _ _
  have : (fiberAt f (SSet.const y) x).KanComplex := mappingKan _ _
  have hq : Trivial (q 1 c x) := qLim (intoPaths f (SSet.const y) x) c h
  have hf : Fill 1 c x := by
    intro U T j _ d w s l r
    exact fillLim j (d ≫ incl 1 (foot c) x) y f _ w
      (barPair 1 c x d).1 (barPair 1 c x d).2 s l r
  obtain ⟨s,t⟩ := barIncl 1 c x
  obtain ⟨a,k,m⟩ := Comparison.compose (incl 1 (foot c) x ≫ act f) (SSet.const (bar c)) s.symm
  let d := a ≫ edgeRestriction C 1
  have dt : d ≫ atI 1 C = SSet.const y := by
    change (a ≫ edgeRestriction C 1) ≫ tgt C = _
    rw [(faceEnds a).2.1,m,(barEnds c _).2,comp_const]
  obtain ⟨z,u,v⟩ := Square.glue (deg 1 d) a (degId 1 d 1 (.inl rfl))
  obtain ⟨e,he,w⟩ := compare 1 c x hq hf z
    (by rw [← left,v,k])
    (by rw [← right,u]; exact degConst 1 d _ y 0 dt (.inr ⟨rfl,rfl⟩))
    (by rw [atI,← top,v,m])
  refine ⟨e,a,he,m,k,?_⟩
  change d = e ≫ inc f (SSet.const y) x
  rw [← w]
  exact ((bottom z).symm.trans (by rw [u]; exact degId 1 d 2 (.inr rfl))).symm

lemma constVertex (y : Vertex C) (x : Vertex A) : (SSet.const y).app _ x = y := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by
    decide
  change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [h,op_id]
  rw [C.map_id]; rfl

theorem universalMaps : Expected.universalMaps.{u} := by
  intro J C _ f x
  unfold IsColimit IsLimit apex cocones cones
  have h : fixedDiagram f = SSet.const (Named f) := (constName C f).symm
  rw [h]
  constructor
  · intro c hc
    have a := col (Named f) (diagonal J C) x c hc
    unfold inc fiberAt at a
    rw [constVertex] at a
    exact a
  · intro c hc
    have a := lim (Named f) (diagonal J C) x c hc
    unfold inc fiberAt at a
    rw [constVertex] at a
    exact a

end GeoVolumeTwo.Mot.MappingUniversal

