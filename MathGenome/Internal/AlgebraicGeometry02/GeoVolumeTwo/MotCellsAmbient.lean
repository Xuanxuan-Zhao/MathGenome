import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingUniversal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCellsAmbient

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Ambient
open GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotKan Pointwise Comparison MappingUniversal
open MappingUniversal.Square SSet.HomotopyCategory
variable {X C T K : SSet.{u}}

def full (P : Vertex X → Prop) : X.Subcomplex where
  obj m := {x | ∀ f : m ⟶ Opposite.op ⦋0⦌, P (X.map f x)}
  map f := by
    intro x h g
    simpa using h (f ≫ g)

lemma fullMem {P : Vertex X → Prop} {x : Vertex X} (h : P x) :
    x ∈ (full P).obj _ := by
  intro f
  have e : f = 𝟙 _ := by apply Quiver.Hom.unop_inj; ext i; change (_ : Fin 1).val = (_ : Fin 1).val; omega
  simpa [e]

lemma fullVal {P : Vertex X → Prop} (x : Vertex (full P : SSet)) : P x.val := by
  simpa using x.property (𝟙 _)

lemma intoFull {P : Vertex X → Prop} (f : T ⟶ X) (h : ∀ j : Vertex T, P (f.app _ j)) :
    Subcomplex.range f ≤ full P := by
  rintro m _ ⟨z,rfl⟩ g
  rw [← NatTrans.naturality_apply]
  exact h _

lemma fullQuasi [X.Quasicategory] (P : Vertex X → Prop) :
    (full P : SSet).Quasicategory := by
  constructor
  intro n i a l r
  obtain ⟨b,h⟩ := Quasicategory.hornFilling' (a ≫ (full P).ι) l r
  have hb := intoFull (P := P) b (by
    intro j
    let t : Vertex (horn (n+2) i : SSet) := ⟨j,by rw [horn_obj_zero]; trivial⟩
    change P (((horn (n+2) i).ι ≫ b).app _ t)
    rw [← h]
    exact fullVal _)
  exact ⟨Subcomplex.lift b hb, (cancel_mono (full P).ι).mp h⟩

lemma liftHom {P : Vertex X → Prop} (f g : T ⟶ (full P : SSet))
    (H : T ⊗ Δ[1] ⟶ X) (s : ι₀ ≫ H = f ≫ (full P).ι)
    (t : ι₁ ≫ H = g ≫ (full P).ι) :
    ∃ D : T ⊗ Δ[1] ⟶ (full P : SSet), ι₀ ≫ D = f ∧ ι₁ ≫ D = g ∧ D ≫ (full P).ι = H := by
  have h := intoFull (P := P) H (by
    rintro ⟨j,k⟩
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    fin_cases i
    · change P ((ι₀ ≫ H).app _ j)
      rw [s]; exact fullVal _
    · change P ((ι₁ ≫ H).app _ j)
      rw [t]; exact fullVal _)
  exact ⟨Subcomplex.lift H h,(cancel_mono (full P).ι).mp s,(cancel_mono (full P).ι).mp t,rfl⟩

abbrev pt := 𝟙_ SSet.{u}
def read {n : ℕ} (a : pt ⟶ Mapping Δ[n] C) := SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry a)
lemma point (a : pt ⟶ X) : SSet.const (X := pt) (a.app _ PUnit.unit) = a := by
  rw [← const_comp (X := pt) PUnit.unit a,show SSet.const (X := pt) PUnit.unit = 𝟙 pt from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]

lemma readFace (v : pt ⟶ Tri C) (j : Fin 3) :
    C.δ j (read v) = read (v ≫ edgeRestriction C j) := by
  unfold read
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,Equiv.symm_apply_apply,Equiv.symm_apply_apply,
    edgeRestriction,uncurry_pre_app,← Category.assoc,← Category.assoc]
  rfl

lemma readEnd (a : pt ⟶ Arr C) (i : Fin 2) :
    C.δ i.rev (read a) = (a ≫ evalAt C 1 i).app _ PUnit.unit := by
  rw [← end_uncurry]
  have e : stdSimplex.objEquiv.{u} (stdSimplex.const 1 i (Opposite.op ⦋0⦌)) =
      SimplexCategory.δ i.rev := by ext j; fin_cases i <;> fin_cases j <;> rfl
  change C.map (SimplexCategory.δ i.rev).op (read a) = _
  rw [← e]
  change (SSet.yonedaEquiv.symm (read a)).app _ (stdSimplex.const 1 i _) = _
  rw [read,Equiv.symm_apply_apply]
  rfl

abbrev under (x : Vertex C) := paths (SSet.const x) (𝟙 C)
abbrev pr (x : Vertex C) : under x ⟶ C := base _ _
abbrev arrow (x : Vertex C) : under x ⟶ Arr C := leg _ _

lemma start (x : Vertex C) (a : T ⟶ under x) :
    (a ≫ arrow x) ≫ src C = SSet.const x :=
  (endsOf a).1.trans (comp_const _ _)
lemma finish (x : Vertex C) (a : T ⟶ under x) :
    (a ≫ arrow x) ≫ tgt C = a ≫ pr x :=
  (endsOf a).2.trans (Category.comp_id _)

lemma unique {x : Vertex C} {a b : T ⟶ under x}
    (h : a ≫ arrow x = b ≫ arrow x) : a = b := by
  apply over_ext _ h
  change a ≫ pr x = b ≫ pr x
  rw [← finish,← finish,h]

def root (x : Vertex C) : Vertex (under x) :=
  (pack (f := SSet.const x) (g := 𝟙 C) (SSet.const (X := pt) x)
    (curry (SSet.const x)) (by rw [src,← end_uncurry,uncurry_curry,comp_const,comp_const])
    (by rw [tgt,← end_uncurry,uncurry_curry,comp_const,Category.comp_id])).app _ PUnit.unit

lemma rootArrow (x : Vertex C) (T : SSet.{u}) :
    SSet.const (X := T) (root x) ≫ arrow x = curry (SSet.const x) := by
  rw [const_comp]
  change SSet.const ((curry (Y := pt) (SSet.const x) : pt ⟶ Arr C).app _ PUnit.unit) = _
  rw [← SSet.const_comp,← curry_natural_left,comp_const]

def back (a : T ⟶ Arr C) : T ⊗ Δ[1] ⟶ C := (β_ _ _).hom ≫ uncurry a
lemma back0 (a : T ⟶ Arr C) : ι₀ ≫ back a = a ≫ src C := end_uncurry a 0
lemma back1 (a : T ⟶ Arr C) : ι₁ ≫ back a = a ≫ tgt C := end_uncurry a 1
lemma backPre (a : T ⟶ Arr C) (b : K ⟶ T) :
    back (b ≫ a) = (b ▷ Δ[1]) ≫ back a := by
  rw [back,back,uncurry_natural_left]; rfl

def cut (a : T ⟶ Arr C) : T ⊗ Δ[1] ⟶ Arr C :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ shrink 1)
    (snd _ _ ≫ fst _ _) ≫ uncurry a)

lemma cutSrc (a : T ⟶ Arr C) :
    cut a ≫ src C = fst _ _ ≫ a ≫ src C := by
  rw [src,← end_uncurry,cut,uncurry_curry,← end_uncurry,← Category.assoc,← Category.assoc]
  congr 1
  ext m z
  · apply stdSimplex.ext
    intro i
    change (if _ then (0 : Fin 2) else 0) = 0
    simp
  · rfl

lemma cutTgt (a : T ⟶ Arr C) : cut a ≫ tgt C = back a := by
  rw [tgt,← end_uncurry,cut,uncurry_curry,back,← Category.assoc]
  congr 1
  ext m z
  · apply stdSimplex.ext
    intro i
    change (if stdSimplex.asOrderHom z.2 i = 0 then (0 : Fin 2) else 1) = _
    change _ = stdSimplex.asOrderHom z.2 i
    generalize stdSimplex.asOrderHom z.2 i = k
    fin_cases k <;> decide
  · rfl

lemma cut0 (a : T ⟶ Arr C) (x : Vertex C) (h : a ≫ src C = SSet.const x) :
    ι₀ ≫ cut a = curry (SSet.const x) := by
  apply uncurry_injective
  rw [uncurry_natural_left,cut,uncurry_curry,uncurry_curry]
  change (snd _ _ ≫ MappingCore.atEnd 0 T) ≫ uncurry a = _
  rw [Category.assoc,end_uncurry,h,comp_const]

lemma cut1 (a : T ⟶ Arr C) : ι₁ ≫ cut a = a := by
  apply uncurry_injective
  rw [uncurry_natural_left,cut,uncurry_curry]
  rw [← Category.assoc,← Category.id_comp (uncurry a)]
  congr 1
  ext m z
  · apply stdSimplex.ext; intro; rfl
  · rfl

lemma cutFixed (a : T ⟶ Arr C) (r : Vertex T) (x : Vertex C)
    (h : SSet.const (X := Δ[1]) r ≫ a = curry (SSet.const x)) :
    lift (SSet.const r) (𝟙 Δ[1]) ≫ cut a = curry (SSet.const x) := by
  have k := congrArg uncurry h
  rw [uncurry_natural_left,uncurry_curry] at k
  apply uncurry_injective
  rw [uncurry_natural_left,cut,uncurry_curry,uncurry_curry]
  change (lift (shrink 1) (snd _ _) ≫ (Δ[1] ◁ SSet.const r)) ≫ uncurry a = _
  rw [Category.assoc,k,comp_const]

def allowed (x : Vertex C) (W : C _⦋1⦌ → Prop) (j : Vertex (under x)) :=
  W (read (SSet.const j ≫ arrow x))

lemma rootAllowed (x : Vertex C) (W : C _⦋1⦌ → Prop) (h : W (Edge.id x).edge) :
    allowed x W (root x) := by
  unfold allowed read
  rw [rootArrow,uncurry_curry,comp_const]
  have e : SSet.yonedaEquiv (SSet.const (X := Δ[1]) x) = C.σ 0 x := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply,← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,comp_const]
  rw [e]; exact h

lemma contractFull {x : Vertex C} {P : Vertex (under x) → Prop}
    (o : Vertex (full P : SSet)) (ho : o.val = root x) :
    ∃ H : (full P : SSet) ⊗ Δ[1] ⟶ (full P : SSet), contraction o H ∧
      H ≫ (full P).ι ≫ pr x = back ((full P).ι ≫ arrow x) := by
  let a := (full P).ι ≫ arrow x
  have s : a ≫ src C = SSet.const x := start x _
  let D : (full P : SSet) ⊗ Δ[1] ⟶ under x :=
    pack (back a) (cut a) (by rw [cutSrc,s,comp_const,comp_const])
      (by rw [cutTgt,Category.comp_id])
  have e : D ≫ arrow x = cut a := rfl
  obtain ⟨H,l,r,h⟩ := liftHom (SSet.const o) (𝟙 _) D
    (unique (by rw [Category.assoc,e,cut0 a x s,const_comp]; exact
      (rootArrow x _).symm.trans (by rw [← ho]; rfl)))
    (unique (by rw [Category.assoc,e,cut1,Category.id_comp]))
  refine ⟨H,⟨l,r,?_⟩,by rw [← Category.assoc,h]; rfl⟩
  apply (cancel_mono (full P).ι).mp
  rw [Category.assoc,h,const_comp,show (full P).ι.app _ o = root x from ho]
  apply unique
  rw [Category.assoc,e,rootArrow]
  apply cutFixed
  unfold a
  rw [← Category.assoc,const_comp,show (full P).ι.app _ o = root x from ho,rootArrow]

lemma makeHom (x : Vertex C) (a b : T ⟶ under x) (d : T ⟶ Arr C)
    (t : T ⟶ Tri C) (l : t ≫ edgeRestriction C 2 = a ≫ arrow x)
    (r : t ≫ edgeRestriction C 0 = d) (m : t ≫ edgeRestriction C 1 = b ≫ arrow x) :
    ∃ H : T ⊗ Δ[1] ⟶ under x, ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧ H ≫ pr x = back d := by
  obtain ⟨w,u,v⟩ := Square.glue t (deg 0 (b ≫ arrow x))
    (m.trans (degId 0 _ 1 (.inr rfl)).symm)
  obtain ⟨e,he,hw⟩ := bundle (f := SSet.const x) (g := 𝟙 C) d w
    (by rw [← left,v]; exact degConst 0 _ d x 2 (start x b) (.inl ⟨rfl,rfl⟩))
    (by rw [← right,u,r,act,CategoryTheory.Functor.map_id,Category.comp_id])
  refine ⟨back e,?_,?_,?_⟩
  · rw [back0]
    apply unique
    rw [arrow,src,← ev,hw,← bottom,u,l]
  · rw [back1]
    apply unique
    rw [arrow,tgt,← ev,hw,← top,v,degId 0 _ 0 (.inl rfl)]
  · rw [← he,back,back,act,uncurry_natural_right,Category.assoc]

lemma encode (a : C _⦋1⦌) : ∃ d : pt ⟶ Arr C, read d = a := by
  refine ⟨name (SSet.yonedaEquiv.symm a),?_⟩
  rw [read,name,uncurry_curry,← Category.assoc,Iso.inv_hom_id,Category.id_comp,Equiv.apply_symm_apply]

def tip (x : Vertex C) (d : pt ⟶ Arr C) (s : d ≫ src C = SSet.const x) :
    Vertex (under x) :=
  (pack (f := SSet.const x) (g := 𝟙 C) (d ≫ tgt C) d
    (by rw [s,comp_const]) (Category.comp_id _).symm).app _ PUnit.unit

lemma tipArrow (x : Vertex C) (d : pt ⟶ Arr C) (s : d ≫ src C = SSet.const x) :
    SSet.const (X := pt) (tip x d s) ≫ arrow x = d := by
  rw [const_comp]; exact point d

lemma edgeFromHom (j k : Vertex X) (H : pt ⊗ Δ[1] ⟶ X)
    (s : ι₀ ≫ H = SSet.const j) (t : ι₁ ≫ H = SSet.const k)
    (p : X ⟶ C) (d : pt ⟶ Arr C) (h : H ≫ p = back d) :
    ∃ e : Edge j k, (e.map p).edge = read d := by
  let a : pt ⟶ Arr X := curry ((β_ _ _).hom ≫ H)
  have u : back a = H := by rw [back]; unfold a; rw [uncurry_curry]; rfl
  refine ⟨Edge.mk (read a) ?_ ?_,?_⟩
  · change X.δ (0 : Fin 2).rev (read a) = _
    rw [readEnd,← back0,u,s]; exact constVertex _ _
  · change X.δ (1 : Fin 2).rev (read a) = _
    rw [readEnd,← back1,u,t]; exact constVertex _ _
  · change p.app _ (read a) = _
    rw [read,← SSet.yonedaEquiv_comp]
    unfold a
    rw [uncurry_curry,Category.assoc,Category.assoc,h]; rfl

def closed (W : C _⦋1⦌ → Prop) : Prop :=
  ∀ {y z t : Vertex C} {e : Edge y z} {f : Edge z t} {g : Edge y t},
    Edge.CompStruct e f g → W e.edge → W f.edge → W g.edge

lemma step [C.Quasicategory] (x : Vertex C) (W : C _⦋1⦌ → Prop) (hw : closed W)
    (j : Vertex (full (allowed x W) : SSet)) {z : Vertex C}
    (e : Edge ((pr x).app _ j.val) z) (he : W e.edge) :
    ∃ (k : Vertex (full (allowed x W) : SSet)) (f : Edge j k),
      (f.map ((full (allowed x W)).ι ≫ pr x)).edge = e.edge ∧
      ((full (allowed x W)).ι ≫ pr x).app _ k = z := by
  let a := SSet.const (X := pt) j.val
  obtain ⟨d,hd⟩ := encode e.edge
  have h : (a ≫ arrow x) ≫ tgt C = d ≫ src C := by
    rw [finish,← point (d ≫ src C),← readEnd d 0,hd]
    change SSet.const j.val ≫ pr x = SSet.const (C.δ 1 e.edge)
    rw [const_comp,e.src_eq]
  obtain ⟨t,l,r⟩ := Comparison.compose _ _ h
  let b := t ≫ edgeRestriction C 1
  have s : b ≫ src C = SSet.const x := by rw [show b = _ from rfl,(faceEnds t).1,l,start]
  have q : b ≫ tgt C = SSet.const z := by
    unfold b
    rw [(faceEnds t).2.1,r,← point (d ≫ tgt C),← readEnd d 1,hd]
    exact congrArg SSet.const e.tgt_eq
  let k := tip x b s
  have m : SSet.const (X := pt) k ≫ arrow x = b := tipArrow _ _ _
  have wk : allowed x W k := by
    unfold allowed
    rw [m]
    let g : Edge x z := Edge.mk (read b)
      (by change C.δ (0 : Fin 2).rev _ = _; rw [readEnd,s]; exact constVertex _ _)
      (by change C.δ (1 : Fin 2).rev _ = _; rw [readEnd,q]; exact constVertex _ _)
    let f : Edge x ((pr x).app _ j.val) := Edge.mk (read (a ≫ arrow x))
      (by change C.δ (0 : Fin 2).rev _ = _; rw [readEnd,start]; exact constVertex _ _)
      (by change C.δ (1 : Fin 2).rev _ = _; rw [readEnd,finish]; unfold a; rw [const_comp]; exact constVertex _ _)
    exact hw (Edge.CompStruct.mk (e₀₁ := f) (e₁₂ := e) (e₀₂ := g) (read t)
      (by rw [readFace,l]; rfl) (by rw [readFace,r,hd]) (readFace _ _)) (fullVal j) he
  let k' : Vertex (full (allowed x W) : SSet) := ⟨k,fullMem wk⟩
  obtain ⟨H,u,v,w⟩ := makeHom x a (SSet.const k) d t l r m.symm
  obtain ⟨D,i,o,p⟩ := liftHom (SSet.const j) (SSet.const k') H
    (by rw [u,const_comp]; rfl) (by rw [v,const_comp]; rfl)
  obtain ⟨f,hf⟩ := edgeFromHom j k' D i o ((full (allowed x W)).ι ≫ pr x) d
    (by rw [← Category.assoc,p,w])
  refine ⟨k',f,hf.trans hd,?_⟩
  have eq := finish x (SSet.const (X := pt) k)
  rw [m,q] at eq
  rw [const_comp] at eq
  have hq := ConcreteCategory.congr_hom (NatTrans.congr_app eq.symm (Opposite.op ⦋0⦌)) PUnit.unit
  rw [constVertex,constVertex] at hq
  exact hq

def layers (A : X.Subcomplex) (o : Vertex X) (H : X ⊗ Δ[1] ⟶ X) : ℕ → X.Subcomplex
  | 0 => A
  | 1 => Subcomplex.range (SSet.const (X := pt) o)
  | n+2 => Subcomplex.range (((layers A o H n).ι ▷ Δ[1]) ≫ H)

lemma smallHull (A : X.Subcomplex) (o : Vertex X) (H : X ⊗ Δ[1] ⟶ X)
    (h : ∀ m, Small.{v} ((A : SSet).obj m)) :
    Small.{v} ((⨆ n, layers A o H n : X.Subcomplex) : SSet).N := by
  let B := layers A o H
  have hs (n : ℕ) (m) : Small.{v} ((B n : SSet).obj m) := by
    induction n using Nat.twoStepInduction with
    | zero => exact h m
    | one =>
      change Small.{v} ((Subcomplex.range (SSet.const (X := pt) o) : SSet).obj m)
      have : Small.{v} (pt.{u}.obj m) := by change Small.{v} PUnit.{u+1}; infer_instance
      apply small_of_surjective (f := (Subcomplex.toRange (SSet.const (X := pt) o)).app m)
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩
    | more n ih _ =>
      let f := ((B n).ι ▷ Δ[1]) ≫ H
      have : Small.{v} (((B n : SSet) ⊗ Δ[1]).obj m) := by
        change Small.{v} (((B n : SSet).obj m) × (Δ[1] : SSet.{u}).obj m)
        infer_instance
      change Small.{v} ((Subcomplex.range f : SSet).obj m)
      apply small_of_surjective (f := (Subcomplex.toRange f).app m)
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩
  let L : X.Subcomplex := ⨆ n, B n
  have hL (n : ℕ) : Small.{v} ((L : SSet) _⦋n⦌) := by
    have : ∀ i, Small.{v} ((B i : SSet) _⦋n⦌) := fun i => hs i _
    apply small_of_surjective (f := fun p : Σ i, (B i : SSet) _⦋n⦌ =>
      (Subcomplex.homOfLE (le_iSup B p.1)).app _ p.2)
    rintro ⟨x,hx⟩
    simp only [Subfunctor.iSup_obj,Set.mem_iUnion] at hx
    obtain ⟨i,hi⟩ := hx
    exact ⟨⟨i,⟨x,hi⟩⟩,rfl⟩
  apply small_of_injective (f := fun x : (L : SSet).N =>
    (⟨x.dim,x.simplex⟩ : Σ n : ℕ, (L : SSet) _⦋n⦌))
  rintro ⟨@⟨n,a⟩,ha⟩ ⟨@⟨m,b⟩,hb⟩ e
  change (Sigma.mk n a : Σ n : ℕ, (L : SSet) _⦋n⦌) = ⟨m,b⟩ at e
  cases e
  rfl

lemma hull (A : X.Subcomplex) (o : Vertex X) (H : X ⊗ Δ[1] ⟶ X)
    (c : contraction o H) (h : ∀ m, Small.{v} ((A : SSet).obj m)) :
    ∃ B : X.Subcomplex, A ≤ B ∧ Small.{v} (B : SSet).N ∧
      ∃ (r : Vertex (B : SSet)) (D : (B : SSet) ⊗ Δ[1] ⟶ (B : SSet)),
        contraction r D ∧ D ≫ B.ι = (B.ι ▷ Δ[1]) ≫ H := by
  let L := layers A o H
  let B := ⨆ n, L n
  have ho : o ∈ B.obj _ := by
    apply (le_iSup L 1 : L 1 ≤ B) _
    exact ⟨PUnit.unit,constVertex o (A := pt) PUnit.unit⟩
  let r : Vertex (B : SSet) := ⟨o,ho⟩
  have hs : Subcomplex.range ((B.ι ▷ Δ[1]) ≫ H) ≤ B := by
    rintro m _ ⟨⟨⟨x,hx⟩,t⟩,rfl⟩
    unfold B at hx
    simp only [Subfunctor.iSup_obj,Set.mem_iUnion] at hx
    obtain ⟨i,hi⟩ := hx
    apply (le_iSup L (i+2) : L (i+2) ≤ B) _
    exact ⟨(⟨x,hi⟩,t),rfl⟩
  refine ⟨B,le_iSup L 0,smallHull A o H h,r,Subcomplex.lift _ hs,⟨?_,?_,?_⟩,rfl⟩
  all_goals rw [← cancel_mono B.ι,Category.assoc,Subcomplex.lift_ι]
  · rw [ι₀_comp_assoc,c.1,comp_const,const_comp]; rfl
  · rw [ι₁_comp_assoc,c.2.1,Category.comp_id,Category.id_comp]
  · rw [← Category.assoc,const_comp]
    have e : lift (SSet.const r) (𝟙 Δ[1]) ≫ (B.ι ▷ Δ[1]) =
        lift (SSet.const o) (𝟙 Δ[1]) := by
      change lift (SSet.const r ≫ B.ι) (𝟙 Δ[1]) = _
      rw [const_comp]; rfl
    rw [e,c.2.2]; rfl

def obj (f : T ⟶ C) := (Pointwise.flip T C 0).symm (f ≫ diagonal Δ[0] C)

def asEdge {f g : T ⟶ C} (a : T ⟶ Arr C) (s : a ≫ src C = f) (t : a ≫ tgt C = g) :
    Edge (obj f) (obj g) := by
  refine Edge.mk ((Pointwise.flip T C 1).symm a) ?_ ?_ <;>
    apply (Pointwise.flip T C 0).injective <;>
    rw [flip_ends,obj,Equiv.apply_symm_apply,← Category.assoc]
  · rw [← s]; rfl
  · rw [← t]; rfl

lemma flipId (y : Vertex C) :
    (Pointwise.flip T C 1).symm (curry (SSet.const y)) =
      (Edge.id (obj (SSet.const (X := T) y))).edge := by
  have h : obj (SSet.const (X := T) y) = (diagonal T C).app _ y := by
    rw [obj,Equiv.symm_apply_eq,flip_def,yonedaEquiv_symm_zero,← const_comp,diagonal,
      uncurry_natural_left,diagonal,uncurry_curry,← curry_natural_left]
    rfl
  rw [h]
  change _ = (Mapping T C).σ 0 ((diagonal T C).app _ y)
  rw [Equiv.symm_apply_eq,flip_def,← stdSimplex.σ_comp_yonedaEquiv_symm,
    yonedaEquiv_symm_zero,comp_const,← const_comp,diagonal,uncurry_natural_left,uncurry_curry]
  rfl

lemma composeTriangle [C.Quasicategory] (w : T ⟶ Arr (Arr C))
    (a b d : T ⟶ Arr C) (x y : Vertex C) (f : T ⟶ C)
    (sa : a ≫ src C = SSet.const x) (ta : a ≫ tgt C = f)
    (sb : b ≫ src C = f) (tb : b ≫ tgt C = SSet.const y)
    (sd : d ≫ src C = SSet.const x) (td : d ≫ tgt C = SSet.const y)
    (l : w ≫ act (src C) = a) (r : w ≫ act (tgt C) = curry (SSet.const y))
    (u : w ≫ src _ = d) (v : w ≫ tgt _ = b) :
    ∃ t : T ⟶ Tri C, t ≫ edgeRestriction C 2 = a ∧
      t ≫ edgeRestriction C 0 = b ∧ t ≫ edgeRestriction C 1 = d := by
  let e := asEdge a sa ta
  let g := asEdge b sb tb
  let h := asEdge d sd td
  let i := Edge.id (obj (SSet.const (X := T) y))
  let z := tri w 0 ≫ edgeRestriction C 1
  let j := asEdge z (by unfold z; rw [(faceEnds _).1,bottom,u,sd] : _ = SSet.const x)
    (by unfold z; rw [seam,(faceEnds _).2.1,top,v,tb] : _ = SSet.const y)
  have hj : homMk h ≫ homMk i = homMk j := by
    apply homMk_comp_homMk
    refine Edge.CompStruct.mk ((Pointwise.flip T C 2).symm (tri w 0)) ?_ ?_ ?_
    · rw [face_flip,bottom,u]; rfl
    · rw [face_flip,right,r,flipId]
    · rw [face_flip]; rfl
  have hg : homMk e ≫ homMk g = homMk j := by
    apply homMk_comp_homMk
    refine Edge.CompStruct.mk ((Pointwise.flip T C 2).symm (tri w 1)) ?_ ?_ ?_
    · rw [face_flip,left,l]; rfl
    · rw [face_flip,top,v]; rfl
    · rw [face_flip,← seam]; rfl
  unfold i at hj
  rw [homMk_id,Category.comp_id] at hj
  obtain ⟨⟨t,p,q,k⟩⟩ := triangle e g h (hg.trans hj.symm)
  refine ⟨Pointwise.flip T C 2 t,?_,?_,?_⟩ <;>
    apply (Pointwise.flip T C 1).symm.injective <;>
    rw [← face_flip,Equiv.symm_apply_apply]
  · exact p
  · exact q
  · exact k

def forward (H : T ⊗ Δ[1] ⟶ X) : T ⟶ Arr X := curry ((β_ _ _).hom ≫ H)

lemma forward0 (H : T ⊗ Δ[1] ⟶ X) : forward H ≫ src X = ι₀ ≫ H := by
  rw [src,← end_uncurry,forward,uncurry_curry]; rfl
lemma forward1 (H : T ⊗ Δ[1] ⟶ X) : forward H ≫ tgt X = ι₁ ≫ H := by
  rw [tgt,← end_uncurry,forward,uncurry_curry]; rfl

lemma cone [C.Quasicategory] (x : Vertex C) (W : C _⦋1⦌ → Prop)
    (i : K ⟶ (full (allowed x W) : SSet)) (r : Vertex K) (D : K ⊗ Δ[1] ⟶ K)
    (c : contraction r D)
    (hd : D ≫ i ≫ (full (allowed x W)).ι ≫ pr x =
      back ((i ≫ (full (allowed x W)).ι) ≫ arrow x))
    (a : K ⟶ Arr C) (y : Vertex C)
    (s : a ≫ src C = i ≫ (full (allowed x W)).ι ≫ pr x)
    (t : a ≫ tgt C = SSet.const y) (h : W (read (SSet.const (a.app _ r)))) :
    ∃ (b : K ⟶ Arr (full (allowed x W) : SSet)) (k : Vertex (full (allowed x W) : SSet)),
      b ≫ src _ = i ∧ b ≫ tgt _ = SSet.const k := by
  let F := full (allowed x W)
  let j := i ≫ F.ι
  let f := j ≫ pr x
  let w := forward (D ≫ a)
  have l : w ≫ act (src C) = j ≫ arrow x := by
    apply uncurry_injective
    rw [act,uncurry_natural_right]
    unfold w forward
    rw [uncurry_curry,Category.assoc,Category.assoc,s,hd]; rfl
  have q : w ≫ act (tgt C) = curry (SSet.const y) := by
    apply uncurry_injective
    rw [act,uncurry_natural_right]
    unfold w forward
    rw [uncurry_curry,uncurry_curry,Category.assoc,Category.assoc,t,comp_const,comp_const]
  have u : w ≫ src _ = SSet.const (a.app _ r) := by
    unfold w
    rw [forward0,← Category.assoc,c.1,const_comp]
  have v : w ≫ tgt _ = a := by
    unfold w
    rw [forward1,← Category.assoc,c.2.1,Category.id_comp]
  have ds (T : SSet.{u}) : SSet.const (X := T) (a.app _ r) ≫ src C = SSet.const x := by
    have e := ev w (src C) 0
    change (w ≫ act (src C)) ≫ src C = (w ≫ src _) ≫ src C at e
    rw [l,start,u,const_comp] at e
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) r
    rw [constVertex,constVertex] at k
    rw [const_comp,← k]
  have dt : SSet.const (X := K) (a.app _ r) ≫ tgt C = SSet.const y := by
    rw [← const_comp,Category.assoc,t,comp_const]
  let k := tip x (SSet.const (a.app _ r)) (ds pt)
  have m (T : SSet.{u}) : SSet.const (X := T) k ≫ arrow x = SSet.const (a.app _ r) := by
    have e := tipArrow x (SSet.const (a.app _ r)) (ds pt)
    rw [const_comp] at e
    have z := ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) PUnit.unit
    rw [constVertex,constVertex] at z
    rw [const_comp]; exact congrArg SSet.const z
  have wk : allowed x W k := by unfold allowed; rw [m]; exact h
  let k' : Vertex (F : SSet) := ⟨k,fullMem wk⟩
  obtain ⟨z,p₁,p₂,p₃⟩ := composeTriangle w (j ≫ arrow x) a (SSet.const (a.app _ r))
    x y f (start x j) (finish x j) s t (ds K) dt l q u v
  obtain ⟨H,h₀,h₁,_⟩ := makeHom x j (SSet.const k) a z p₁ p₂ (p₃.trans (m K).symm)
  obtain ⟨E,e₀,e₁,_⟩ := liftHom i (SSet.const k') H h₀ (by rw [h₁,const_comp]; rfl)
  exact ⟨forward E,k',(forward0 _).trans e₀,(forward1 _).trans e₁⟩

lemma tracks (x : Vertex C) (W : C _⦋1⦌ → Prop) (i : K ⟶ (full (allowed x W) : SSet))
    (D : K ⊗ Δ[1] ⟶ K)
    (hd : D ≫ i ≫ (full (allowed x W)).ι ≫ pr x =
      back ((i ≫ (full (allowed x W)).ι) ≫ arrow x)) (j : Vertex K) :
    W (SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ D ≫
      i ≫ (full (allowed x W)).ι ≫ pr x)) := by
  rw [hd]
  let b := (i ≫ (full (allowed x W)).ι) ≫ arrow x
  have e : lift (SSet.const j) (𝟙 Δ[1]) ≫ back b =
      (ρ_ Δ[1]).inv ≫ uncurry (SSet.const (X := pt) j ≫ b) := by
    rw [uncurry_natural_left]; rfl
  rw [e]
  unfold b
  rw [← Category.assoc,← Category.assoc,const_comp,const_comp]
  exact fullVal (i.app _ j)

lemma transportR (R : ∀ {y z : Vertex C}, Edge y z → Prop) {x y z : Vertex C}
    (e : Edge x y) (f : Edge x z) (h : f.edge = e.edge) (k : z = y) (a : R e) : R f := by
  subst z
  have : f = e := by ext; exact h
  rwa [this]

theorem exists_ambient : expected.{u,v} := by
  intro C _ x W R hw hc hs coc
  let F := full (allowed x W)
  let J : SSet := F
  let o : Vertex J := ⟨root x,fullMem (rootAllowed x W (hw x))⟩
  let p := F.ι ≫ pr x
  obtain ⟨H,c,h⟩ := contractFull (x := x) o rfl
  have : (under x).Quasicategory := pathsQuasi _ _
  refine ⟨J,fullQuasi _,p,o,H,?_,c,?_,?_,?_⟩
  · exact constVertex x (A := pt) PUnit.unit
  · intro j
    have d : H ≫ 𝟙 J ≫ F.ι ≫ pr x = back ((𝟙 J ≫ F.ι) ≫ arrow x) := by
      rw [Category.id_comp,Category.id_comp]; exact h
    have k := tracks x W (𝟙 J) H d j
    rw [Category.id_comp] at k
    exact k
  · intro j
    obtain ⟨z,e,he,we⟩ := hs (p.app _ j)
    obtain ⟨k,f,hf,hk⟩ := step x W hc j e we
    exact ⟨k,f,transportR R e (f.map p) hf hk he⟩
  · intro A ha
    obtain ⟨B,l,s,r,D,cd,hd⟩ := hull A o H c ha
    have d : D ≫ B.ι ≫ F.ι ≫ pr x = back ((B.ι ≫ F.ι) ≫ arrow x) := by
      rw [← Category.assoc,hd,Category.assoc,h,Category.assoc,backPre _ B.ι]
    obtain ⟨a,y,u,v,w⟩ := coc B s r D cd (B.ι ≫ F.ι ≫ pr x) (tracks x W B.ι D d)
    obtain ⟨b,t,bs,bt⟩ := cone x W B.ι r D cd d a y u v w
    exact ⟨Subcomplex.homOfLE l ≫ b,t,by rw [Category.assoc,bs]; rfl,
      by rw [Category.assoc,bt,comp_const]⟩

end GeoVolumeTwo.Mot.Ambient
