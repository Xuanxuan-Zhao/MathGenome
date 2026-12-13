import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaClassifierHorns
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaClassifier

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotYoneda.Pointed.Classifier
open Mot Mot.MappingCore Mot.MappingUniversal MotMappingCore Pointwise Comparison SSet
open MotMappingPointwise.Border

variable {C T E K : SSet.{u}}

lemma targetInner (C : SSet.{u}) [C.Quasicategory] : InnerFibration (tgt C) := by
  have := endsInner C
  have : InnerFibration (snd C C) := by
    constructor
    rintro _ _ _ ⟨i,l,r⟩
    refine ⟨fun {a b} w => ?_⟩
    obtain ⟨z,k⟩ := Quasicategory.hornFilling l r (a ≫ fst C C)
    exact ⟨⟨CartesianMonoidalCategory.lift z b,
      CartesianMonoidalCategory.hom_ext _ _ k.symm w.w.symm,rfl⟩⟩
  exact ⟨innerFibrations.comp_mem (ends (src C) (tgt C)) (snd C C)
    (mem_innerFibrations _) (mem_innerFibrations _)⟩

open Square in
lemma targetLocal [C.Quasicategory] (x : Vertex (Arr C)) (y : Vertex C) :
    Local (tgt C) x (frozen Δ[1] y) := by
  intro T U a b s t l r w
  let e := SSet.const (X := T) x
  let f := SSet.const (X := T) (frozen Δ[1] y)
  have hf : f = still (SSet.const y) := by
    apply uncurry_injective
    rw [frozenEq,still,uncurry_curry,comp_const]
  have hg : Good ((Pointwise.flip T C 1).symm f) := by
    rw [hf,← SSet.comp_const (toUnit T) y,← stillPost]
    have := Pointwise.unitKan.{u}
    exact goodAct _ _
  obtain ⟨u,h₂,h₀,hu⟩ := liftSpine U.ι e b (tri a 0)
    (by rw [const_comp]; exact l.symm)
    (by rw [bottom,s,comp_const]) ((right a).trans w)
  obtain ⟨v,k₀,k₁,hv⟩ := liftRight U.ι f (u ≫ edgeRestriction C 1) (tri a 1)
    (by rw [(faceEnds u).2.1,h₀,const_comp]; exact r.symm) hg
    (by rw [top,t,comp_const]) (by rw [← Category.assoc,hu,seam])
  obtain ⟨z,j,k⟩ := Square.glue u v k₁.symm
  refine ⟨z,by rw [← bottom,j,h₂],by rw [← top,k,k₀],?_,by rw [← right,j,h₀]⟩
  apply Square.ext <;> rw [triPre]
  · rw [j,hu]
  · rw [k,hv]
lemma stationary {B : SSet.{u}} (j : B ⟶ E) [Mono j] (a : B ⟶ C)
    (H : E ⟶ Arr E) (W : B ⟶ Arr B) (hw : W ≫ act j = j ≫ H)
    (x : Vertex B) (h : H.app _ (j.app _ x) = (still (𝟙 E)).app _ (j.app _ x)) :
    (W ≫ act a).app _ x = frozen Δ[1] (a.app _ x) := by
  have hj : Mono (act j) := by
    constructor
    intro Z f g e
    apply uncurry_injective
    apply (cancel_mono j).mp
    rw [← uncurry_natural_right,← uncurry_natural_right]
    exact congrArg uncurry e
  have e : W.app _ x = (still (𝟙 B)).app _ x := by
    apply (mono_iff_injective ((act j).app _)).mp ((NatTrans.mono_iff_mono_app _).mp hj _)
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app hw _) x
    refine k.trans (h.trans ?_)
    have e' : still (𝟙 B) ≫ act j = j ≫ still (𝟙 E) := by
      rw [stillPost,stillPre,Category.id_comp,Category.comp_id]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e' _) x).symm
  change (act a).app _ (W.app _ x) = _
  rw [e,← stillVertex]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (show still (𝟙 B) ≫ act a = still a by rw [stillPost,Category.id_comp]) _) x

lemma liftAll {D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (p : D ⟶ C)
    [InnerFibration p] (S : E.Subcomplex) (b : E ⟶ C)
    (q : (S : SSet) ⟶ D) (hq : q ≫ p = S.ι ≫ b)
    (all : ∀ x : Vertex E, x ∈ S.obj _)
    (hl : ∀ (n : ℕ) (x : E _⦋n+1⦌), x ∉ S.obj _ →
      let y := (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))
      ∀ u, Local p u (q.app _ ⟨y,all y⟩)) :
    ∃ z : E ⟶ D, S.ι ≫ z = q := by
  let v (x : Vertex E) : Vertex D := q.app _ ⟨x,all x⟩
  have hv (x : Vertex E) : p.app _ (v x) = b.app _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hq _) (⟨x,all x⟩ : Vertex (S : SSet))
  obtain ⟨z,_,k,_⟩ := relativeLift p b S q hq v hv (fun _ => rfl)
    (fun n x hx => hl n x hx _)
  exact ⟨z,k⟩

lemma backLift [C.Quasicategory] (S : E.Subcomplex) (b : E ⟶ C)
    (q : (S : SSet) ⟶ Arr C) (hq : q ≫ tgt C = S.ι ≫ b)
    (all : ∀ x : Vertex E, x ∈ S.obj _)
    (hl : ∀ (n : ℕ) (x : E _⦋n+1⦌), x ∉ S.obj _ →
      let y := (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))
      ∃ c : Vertex C, q.app _ ⟨y,all y⟩ = frozen Δ[1] c) :
    ∃ z : E ⟶ Arr C, S.ι ≫ z = q := by
  have hi := targetInner C
  apply liftAll (tgt C) S b q hq all
  intro n x hx y u
  obtain ⟨c,hc⟩ := hl n x hx
  rw [hc]
  exact targetLocal u c

lemma backAux [C.Quasicategory] (S : E.Subcomplex) (a : (S : SSet) ⟶ C)
    (H : E ⟶ Arr E) (b : E ⟶ (S : SSet)) (W : (S : SSet) ⟶ Arr (S : SSet))
    (hw : W ≫ act S.ι = S.ι ≫ H)
    (ws : W ≫ src (S : SSet) = 𝟙 _)
    (wt : W ≫ tgt (S : SSet) = S.ι ≫ b)
    (all : ∀ x : Vertex E, x ∈ S.obj _)
    (hl : ∀ (n : ℕ) (x : E _⦋n+1⦌), x ∉ S.obj _ →
      let y := (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))
      H.app _ y = (still (𝟙 E)).app _ y) :
    ∃ d : E ⟶ C, S.ι ≫ d = a := by
  let q := W ≫ act a
  have hq : q ≫ tgt C = S.ι ≫ b ≫ a := by
    unfold q; rw [tgt,ev,wt,Category.assoc]
  obtain ⟨z,k⟩ := backLift S (b ≫ a) q hq all (by
    intro n x hx y
    exact ⟨a.app _ ⟨y,all y⟩,stationary S.ι a H W hw ⟨y,all y⟩ (hl n x hx)⟩)
  refine ⟨z ≫ src C,?_⟩
  rw [← Category.assoc,k]
  unfold q
  rw [src,ev,ws,Category.id_comp]

set_option maxHeartbeats 600000 in

/-- Extend backwards from the end of a deformation. Only the last vertices
of simplices outside the prescribed subcomplex need stationary tracks. -/
lemma extendBack [C.Quasicategory] (S : E.Subcomplex) (a : (S : SSet) ⟶ C)
    (H : E ⟶ Arr E) (h₀ : H ≫ src E = 𝟙 E)
    (h₁ : ∀ m x, (H ≫ tgt E).app m x ∈ S.obj m)
    (hS : ∀ m x, (uncurry (S.ι ≫ H)).app m x ∈ S.obj m)
    (all : ∀ x : Vertex E, x ∈ S.obj _)
    (hl : ∀ (n : ℕ) (x : E _⦋n+1⦌), x ∉ S.obj _ →
      let y := (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))
      H.app _ y = (still (𝟙 E)).app _ y) :
    ∃ d : E ⟶ C, S.ι ≫ d = a := by
  let b : E ⟶ (S : SSet) := Subcomplex.lift (H ≫ tgt E) (by rintro m _ ⟨x,rfl⟩; exact h₁ m x)
  let c : Δ[1] ⊗ (S : SSet) ⟶ (S : SSet) := Subcomplex.lift (uncurry (S.ι ≫ H))
    (by rintro m _ ⟨x,rfl⟩; exact hS m x)
  let W := curry c
  have hw : W ≫ act S.ι = S.ι ≫ H := by
    apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry]; rfl
  have ws : W ≫ src (S : SSet) = 𝟙 _ := by
    apply (cancel_mono S.ι).mp
    rw [src,← ev,hw,Category.assoc,h₀,Category.comp_id,Category.id_comp]
  have wt : W ≫ tgt (S : SSet) = S.ι ≫ b := by
    apply (cancel_mono S.ι).mp
    rw [tgt,← ev,hw,Category.assoc,Category.assoc]; rfl
  exact backAux S a H b W hw ws wt all hl

section Shift
variable {n : ℕ} (i : Fin (n+1))

def shift (t : Fin 2) (j : Fin (n+1)) := if t = 1 ∧ j.val+1 = i.val then i else j

lemma shiftMono {t t' : Fin 2} {j j' : Fin (n+1)} (ht : t ≤ t') (hj : j ≤ j') :
    shift i t j ≤ shift i t' j' := by
  unfold shift
  split_ifs <;> omega

def move : Δ[1] ⊗ Δ[n] ⟶ stdSimplex.{u}.obj ⦋n⦌ where
  app _ := ↾fun x => stdSimplex.objMk
    ⟨fun j => shift i (stdSimplex.asOrderHom x.1 j) (stdSimplex.asOrderHom x.2 j),
      fun _ _ h => shiftMono i ((stdSimplex.asOrderHom x.1).monotone h)
        ((stdSimplex.asOrderHom x.2).monotone h)⟩
  naturality _ _ _ := rfl

lemma moveStart : MappingCore.atEnd 0 _ ≫ move.{u} i = 𝟙 _ := by
  ext m x
  apply stdSimplex.ext
  intro j
  change shift i 0 _ = _
  simp [shift]
  rfl

lemma moveEnd (hi : 0 < i) {m} (x : Δ[n].obj m) :
    (MappingCore.atEnd 1 _ ≫ move.{u} i).app _ x ∈ (Λ[n,i]).obj _ := by
  rw [mem_horn_iff]
  intro h
  let j : Fin (n+1) := ⟨i.val-1,by omega⟩
  have e : j.val+1 = i.val := by dsimp [j]; omega
  have k : j ∈ Set.range (stdSimplex.asOrderHom ((MappingCore.atEnd 1 _ ≫ move.{u} i).app _ x)) ∪ {i} :=
    h.symm ▸ Set.mem_univ _
  rcases k with ⟨a,ha⟩|ha
  · change shift i 1 (stdSimplex.asOrderHom x a) = j at ha
    unfold shift at ha
    split at ha <;> omega
  · change j = i at ha; omega

lemma moveHorn {m} (x : Δ[n].obj m) (hx : x ∈ (Λ[n,i]).obj m) (t : Δ[1].obj m) :
    (move.{u} i).app _ (t,x) ∈ (Λ[n,i]).obj m := by
  rw [mem_horn_iff] at *
  intro e
  apply hx
  apply Set.eq_univ_of_forall
  intro j
  have k : j ∈ Set.range (stdSimplex.asOrderHom ((move.{u} i).app _ (t,x))) ∪ {i} :=
    e.symm ▸ Set.mem_univ _
  rcases k with ⟨a,rfl⟩|h
  · change shift i (stdSimplex.asOrderHom t a) (stdSimplex.asOrderHom x a) ∈ _
    unfold shift
    split
    · exact Or.inr rfl
    · exact Or.inl ⟨a,rfl⟩
  · exact Or.inr h
end Shift

structure Motion (S : E.Subcomplex) where
  H : E ⟶ Arr E
  start : H ≫ src E = 𝟙 E
  stop : ∀ m x, (H ≫ tgt E).app m x ∈ S.obj m
  stays : ∀ m (t : Δ[1].obj m) (x : E.obj m), x ∈ S.obj m →
    (uncurry H).app m (t,x) ∈ S.obj m
  all : ∀ x : Vertex E, x ∈ S.obj _
  last : ∀ (n : ℕ) (x : E _⦋n+1⦌), x ∉ S.obj _ →
    let y := (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _))
    H.app _ y = (still (𝟙 E)).app _ y

lemma Motion.extend {S : E.Subcomplex} (M : Motion S) [C.Quasicategory]
    (a : (S : SSet) ⟶ C) : ∃ d : E ⟶ C, S.ι ≫ d = a := by
  refine extendBack S a M.H M.start M.stop ?_ M.all M.last
  rw [uncurry_natural_left]
  exact fun m x => M.stays m x.1 _ x.2.property

def Motion.product {S : E.Subcomplex} (M : Motion S) (U : K.Subcomplex) :
    Motion (U.unionProd S) where
  H := curry (CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _)
    (uncurry (snd K E ≫ M.H)))
  start := by
    rw [src,← end_uncurry,uncurry_curry]
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · change MappingCore.atEnd 0 _ ≫ uncurry (snd K E ≫ M.H) = _
      rw [end_uncurry,Category.assoc,M.start,Category.comp_id,Category.id_comp]
  stop := by
    rw [tgt,← end_uncurry,uncurry_curry]
    intro m x
    apply (Subcomplex.mem_unionProd_iff _ _ _).mpr
    left
    change (MappingCore.atEnd 1 _ ≫ uncurry (snd K E ≫ M.H)).app _ x ∈ _
    rw [end_uncurry,Category.assoc]
    exact M.stop m x.2
  stays := by
    rw [uncurry_curry,uncurry_natural_left]
    intro m t x h
    apply (Subcomplex.mem_unionProd_iff U S _).mpr
    exact Or.imp (M.stays m t x.2) id ((Subcomplex.mem_unionProd_iff U S _).mp h)
  all x := (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inl (M.all x.2))
  last := by
    intro n x hx y
    have e := M.last n x.2 (fun h => hx ((Subcomplex.mem_unionProd_iff _ _ _).mpr (.inl h)))
    let a := SSet.const (X := 𝟙_ SSet) y
    have eq : a ≫ snd K E ≫ M.H = a ≫ snd K E ≫ still (𝟙 E) := by
      rw [const_comp,const_comp]
      exact congrArg SSet.const e
    suffices h : a ≫ curry (CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _)
        (uncurry (snd K E ≫ M.H))) = a ≫ still (𝟙 (K ⊗ E)) by
      rw [const_comp,const_comp] at h
      exact (constVertex (A := 𝟙_ SSet) _ PUnit.unit).symm.trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app h _) PUnit.unit).trans (constVertex _ _))
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,stillPre,still,uncurry_curry]
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · change (Δ[1] ◁ a) ≫ uncurry (snd K E ≫ M.H) = _
      rw [← uncurry_natural_left,eq,stillPre,stillPre,still,uncurry_curry]
      rfl

variable {p : Vertex C} {X Y : E ⟶ C}

abbrev Points (p : Vertex C) (X : E ⟶ C) := paths (SSet.const p) X
abbrev footMap (p : Vertex C) (X : E ⟶ C) := base (SSet.const p) X
abbrev pointMap (p : Vertex C) (X : E ⟶ C) := leg (SSet.const p) X

def fixedPart (d : T ⟶ Arr E) (b : T ⟶ E) : T.Subcomplex where
  obj m := {x | d.app m x = (still b).app m x}
  map f := by
    intro x h
    change d.app _ _ = (still b).app _ _
    rw [NatTrans.naturality_apply,NatTrans.naturality_apply,h]

lemma pathMotion [C.Quasicategory] (p : Vertex C) (X : E ⟶ C)
    (h : E ⟶ Arr E) (hs : h ≫ src E = 𝟙 E) :
    let b := footMap p X
    let F := fixedPart (b ≫ h) b
    ∃ H : Points p X ⟶ Arr (Points p X), H ≫ src _ = 𝟙 _ ∧ H ≫ act b = b ≫ h ∧
      F.ι ≫ H = F.ι ≫ still (𝟙 _) := by
  intro b F
  let e := pointMap p X
  have stop : F.ι ≫ b ≫ h = F.ι ≫ still b := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro x; exact x.property
  have es : e ≫ src C = b ≫ SSet.const p := (endsOf (𝟙 (Points p X))).1
  have et : e ≫ tgt C = b ≫ X := (endsOf (𝟙 (Points p X))).2
  obtain ⟨z,l,r,s,w⟩ := fillCol F.ι (b ≫ h) p X e (F.ι ≫ still e)
    (by rw [src,ev,Category.assoc b h,hs,Category.comp_id,es])
    (by rw [src,ev,Category.assoc b h,hs,Category.comp_id,et])
    (by rw [Category.assoc,stillEnd])
    (by rw [Category.assoc,stillPost,es,← Category.assoc,stop,
          Category.assoc,stillPost])
    (by rw [Category.assoc,stillPost,et,← Category.assoc,stop,
          Category.assoc,stillPost])
  obtain ⟨H,u,v⟩ := bundle _ _ l r
  refine ⟨H,?_,u,?_⟩
  · apply over_ext
    · change _ ≫ b = _
      rw [src,← ev,u,Category.assoc,hs,Category.comp_id]; rfl
    · change _ ≫ e = _
      rw [src,← ev,v,s]; rfl
  · apply arrExt
    · change _ ≫ act b = _ ≫ act b
      rw [Category.assoc,u,stop,Category.assoc,stillPost,Category.id_comp]
    · change _ ≫ act e = _ ≫ act e
      rw [Category.assoc,v,w,Category.assoc,stillPost,Category.id_comp]

lemma Motion.points {S : E.Subcomplex} (M : Motion S) [C.Quasicategory]
    (p : Vertex C) (X : E ⟶ C) : Nonempty (Motion (S.preimage (footMap p X))) := by
  let b := footMap p X
  obtain ⟨H,s,k,w⟩ := pathMotion p X M.H M.start
  refine ⟨⟨H,s,?_,?_,fun x => M.all (b.app _ x),?_⟩⟩
  · intro m x
    change ((H ≫ tgt _) ≫ b).app _ x ∈ S.obj _
    rw [tgt,← ev,k,Category.assoc]
    exact M.stop _ _
  · intro m t x hx
    change (uncurry H ≫ b).app _ (t,x) ∈ S.obj _
    rw [← uncurry_natural_right,k,uncurry_natural_left]
    exact M.stays _ t _ hx
  · intro n x hx y
    have e : b.app _ y = (SSet.yonedaEquiv.symm (b.app _ x)).app _
        (stdSimplex.obj₀Equiv.symm (Fin.last _)) := by
      rw [← SSet.yonedaEquiv_symm_comp]; rfl
    have h : y ∈ (fixedPart (b ≫ M.H) b).obj _ := by
      change M.H.app _ (b.app _ y) = (still b).app _ y
      rw [e,M.last n _ hx,stillVertex,stillVertex,← e]; rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w _) (⟨y,h⟩ :
      Vertex (fixedPart (b ≫ M.H) b : SSet))

variable {n : ℕ} {i : Fin (n+1)}

lemma hornMotion (l : 0 < i) (r : i < Fin.last _) : Nonempty (Motion (horn.{u} n i)) := by
  refine ⟨⟨curry (move i),?_,?_,?_,?_,?_⟩⟩
  · rw [src,← end_uncurry,uncurry_curry,moveStart]
  · rw [tgt,← end_uncurry,uncurry_curry]
    exact fun _ x => moveEnd i l x
  · rw [uncurry_curry]
    exact fun _ t x hx => moveHorn i x hx t
  · intro x
    rw [mem_horn_iff_notMem_range]
    by_cases h : x 0 = 0
    · refine ⟨Fin.last _,r.ne',?_⟩
      rintro ⟨a,ha⟩
      obtain rfl : a = 0 := by omega
      omega
    · refine ⟨0,l.ne,?_⟩
      rintro ⟨a,ha⟩
      obtain rfl : a = 0 := by omega
      exact h ha
  · intro d x hx y
    have hy : stdSimplex.asOrderHom x (Fin.last _) = Fin.last _ := by
      by_contra h
      apply hx
      rw [mem_horn_iff_notMem_range]
      refine ⟨Fin.last _,r.ne',?_⟩
      rintro ⟨j,hj⟩
      apply h
      exact le_antisymm (Fin.le_last _) ((show stdSimplex.asOrderHom x j = _ from hj) ▸
        (stdSimplex.asOrderHom x).monotone (Fin.le_last j))
    let a := SSet.const (X := 𝟙_ SSet) y
    have e : a ≫ curry (move i) = a ≫ still (𝟙 _) := by
      apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry,stillPre,still,uncurry_curry]
      ext m z
      apply stdSimplex.ext
      intro j
      change shift i (stdSimplex.asOrderHom z.1 j) (stdSimplex.asOrderHom x (Fin.last _)) =
        stdSimplex.asOrderHom x (Fin.last _)
      rw [hy]
      unfold shift
      split <;> omega
    rw [const_comp,const_comp] at e
    exact (constVertex (A := 𝟙_ SSet) _ PUnit.unit).symm.trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app e _) PUnit.unit).trans (constVertex _ _))

lemma Motion.lift {S : E.Subcomplex} (M : Motion S) [C.Quasicategory]
    (U : K.Subcomplex) (a : (S : SSet) ⟶ Mapping K C) (b : E ⟶ Mapping (U : SSet) C)
    (h : a ≫ (pre U.ι).app C = S.ι ≫ b) :
    ∃ d : E ⟶ Mapping K C, S.ι ≫ d = a ∧ d ≫ (pre U.ι).app C = b := by
  let q := Subcomplex.unionProd.isPushout U S
  have e := congrArg uncurry h
  rw [uncurry_pre_app,uncurry_natural_left] at e
  obtain ⟨z,k⟩ := (M.product U).extend (q.desc _ _ e)
  refine ⟨curry z,uncurry_injective ?_,uncurry_injective ?_⟩
  · rw [uncurry_natural_left,uncurry_curry,← Subcomplex.unionProd.ι₁_ι,Category.assoc,k]
    exact q.inl_desc _ _ _
  · rw [uncurry_pre_app,uncurry_curry,← Subcomplex.unionProd.ι₂_ι,Category.assoc,k]
    exact q.inr_desc _ _ _

lemma Motion.arrows {S : E.Subcomplex} (M : Motion S) [C.Quasicategory]
    (a : (S : SSet) ⟶ Arr C) (x y : E ⟶ C)
    (s : a ≫ src C = S.ι ≫ x) (t : a ≫ tgt C = S.ι ≫ y) :
    ∃ d : E ⟶ Arr C, S.ι ≫ d = a ∧ d ≫ src C = x ∧ d ≫ tgt C = y := by
  obtain ⟨d,h,k⟩ := M.lift ∂Δ[1] a (pairEnds x y)
    (by rw [pairPre]; exact (pairIff _ _ _).mpr ⟨s,t⟩)
  exact ⟨d,h,(pairIff _ _ _).mp k⟩

open SimplexCategory in
lemma rim (a b c : E ⟶ Arr C) (ab : a ≫ src C = b ≫ src C)
    (ac : a ≫ tgt C = c ≫ src C) (bc : b ≫ tgt C = c ≫ tgt C) :
    ∃ r : (∂Δ[2] : SSet) ⟶ Mapping E C,
      SSet.boundary.ι 2 ≫ r = SSet.yonedaEquiv.symm ((Pointwise.flip E C 1).symm a) ∧
      SSet.boundary.ι 1 ≫ r = SSet.yonedaEquiv.symm ((Pointwise.flip E C 1).symm b) ∧
      SSet.boundary.ι 0 ≫ r = SSet.yonedaEquiv.symm ((Pointwise.flip E C 1).symm c) := by
  let e : Fin 3 → (E ⟶ Arr C) := ![c,b,a]
  let D := Mapping E C
  let x (i) := (Pointwise.flip E C 1).symm (e i)
  have casesEq : ∀ (i j : Fin 3) (k l : Fin 2), i ≠ j → δ k ≫ δ i = δ l ≫ δ j →
      (i = 2 ∧ j = 1 ∧ k = 1 ∧ l = 1) ∨ (i = 1 ∧ j = 2 ∧ k = 1 ∧ l = 1) ∨
      (i = 2 ∧ j = 0 ∧ k = 0 ∧ l = 1) ∨ (i = 0 ∧ j = 2 ∧ k = 1 ∧ l = 0) ∨
      (i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 0) := by decide
  have compatible (i j : Fin 3) (k l : Fin 2) (h : i ≠ j) (w : δ k ≫ δ i = δ l ≫ δ j) :
      D.δ k (x i) = D.δ l (x j) := by
    apply (endpoint_iff (e i) (e j) k l).mpr
    rcases casesEq i j k l h w with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · exact ab
    · exact ab.symm
    · exact ac
    · exact ac.symm
    · exact bc
    · exact bc.symm
  suffices h : ∃ r : (∂Δ[2] : SSet) ⟶ D, ∀ i : Fin 3,
      SSet.boundary.ι i ≫ r = SSet.yonedaEquiv.symm (x i) by
    obtain ⟨r,h⟩ := h
    exact ⟨r,h 2,h 1,h 0⟩
  apply MotMappingPointwise.Border.desc
  intro m i j f g w
  by_cases h : i = j
  · subst j
    rw [(cancel_mono (δ i)).mp w]
  obtain ⟨k,u,rfl⟩ := eq_comp_δ_of_not_surjective f (overlap i j h f g w)
  obtain ⟨l,v,rfl⟩ := eq_comp_δ_of_not_surjective g (overlap j i (Ne.symm h) g _ w.symm)
  have vu : v = u := Subsingleton.elim _ _; subst v
  have hw : δ k ≫ δ i = δ l ≫ δ j := by
    ext z : 3
    have : u.toOrderHom 0 = z := @Subsingleton.elim (Fin 1) _ _ _
    rw [← this]
    exact congrArg (fun q : m ⟶ ⦋2⦌ => q.toOrderHom 0) w
  change D.map (u ≫ δ k).op (x i) = D.map (u ≫ δ l).op (x j)
  rw [op_comp,op_comp,D.map_comp_apply,D.map_comp_apply]
  exact congrArg (D.map u.op) (compatible i j k l h hw)

def turnMap (a : T ⟶ Mapping K C) : K ⟶ Mapping T C :=
  curry ((β_ _ _).hom ≫ uncurry a)

lemma turnTwice (a : T ⟶ Mapping K C) : turnMap (turnMap a) = a := by
  rw [turnMap,turnMap,uncurry_curry]
  change curry (uncurry a) = _
  rw [curry_uncurry]

lemma turnPre (a : T ⟶ Mapping K C) (i : E ⟶ K) :
    turnMap (i ≫ turnMap a) = a ≫ (pre i).app C := by
  apply uncurry_injective
  rw [turnMap,turnMap,uncurry_curry,uncurry_natural_left,uncurry_curry,uncurry_pre_app]
  rfl

lemma flipTurn (a : E ⟶ Arr C) :
    turnMap (SSet.yonedaEquiv.symm ((Pointwise.flip E C 1).symm a)) = a :=
  (Pointwise.flip E C 1).apply_symm_apply _

lemma turnEdge (a : T ⟶ Mapping (∂Δ[2] : SSet) C) (i : Fin 3) :
    turnMap (SSet.boundary.ι i ≫ turnMap a) = a ≫ (pre (SSet.boundary.ι i)).app C :=
  turnPre a _

lemma edgeComp (d : E ⟶ Tri C) (i : Fin 3) :
    (d ≫ (pre ∂Δ[2].ι).app C) ≫ (pre (SSet.boundary.ι i)).app C =
      d ≫ edgeRestriction C i := by
  apply uncurry_injective
  rw [edgeRestriction,uncurry_pre_app,uncurry_pre_app,uncurry_pre_app]
  rfl

lemma Motion.triangles {S : E.Subcomplex} (M : Motion S) [C.Quasicategory]
    (q : (S : SSet) ⟶ Tri C) (a b c : E ⟶ Arr C)
    (ab : a ≫ src C = b ≫ src C) (ac : a ≫ tgt C = c ≫ src C) (bc : b ≫ tgt C = c ≫ tgt C)
    (l : q ≫ edgeRestriction C 2 = S.ι ≫ a) (m : q ≫ edgeRestriction C 1 = S.ι ≫ b)
    (r : q ≫ edgeRestriction C 0 = S.ι ≫ c) :
    ∃ d : E ⟶ Tri C, S.ι ≫ d = q ∧ d ≫ edgeRestriction C 2 = a ∧
      d ≫ edgeRestriction C 1 = b ∧ d ≫ edgeRestriction C 0 = c := by
  obtain ⟨v,h₂,h₁,h₀⟩ := rim a b c ab ac bc
  let R := turnMap v
  have e₂ : R ≫ (pre (SSet.boundary.ι 2)).app C = a := by
    rw [← turnEdge,show turnMap R = v from turnTwice _,h₂,flipTurn]
  have e₁ : R ≫ (pre (SSet.boundary.ι 1)).app C = b := by
    rw [← turnEdge,show turnMap R = v from turnTwice _,h₁,flipTurn]
  have e₀ : R ≫ (pre (SSet.boundary.ι 0)).app C = c := by
    rw [← turnEdge,show turnMap R = v from turnTwice _,h₀,flipTurn]
  have inj {T K : SSet.{u}} {A B : T ⟶ Mapping K C} (h : turnMap A = turnMap B) : A = B := by
    rw [← turnTwice A,h,turnTwice]
  have h : q ≫ (pre ∂Δ[2].ι).app C = S.ι ≫ R := by
    apply inj
    apply SSet.boundary.hom_ext
    intro i
    apply inj
    rw [turnEdge,turnEdge,edgeComp,Category.assoc]
    fin_cases i
    · exact r.trans (congrArg (S.ι ≫ ·) e₀.symm)
    · exact m.trans (congrArg (S.ι ≫ ·) e₁.symm)
    · exact l.trans (congrArg (S.ι ≫ ·) e₂.symm)
  obtain ⟨d,k,w⟩ := M.lift ∂Δ[2] q R h
  refine ⟨d,k,?_,?_,?_⟩ <;> rw [← edgeComp,w]
  · exact e₂
  · exact e₁
  · exact e₀

namespace Horn
variable {p : Vertex C} {X Y : E ⟶ C} {m n : SimplexCategoryᵒᵖ}

lemma atApp {f g : E ⟶ T} (h : f = g) (x : E.obj m) : f.app _ x = g.app _ x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h m) x

def firstObj (p : Vertex C) (K : SSet.{u}) : families p K ⟶ C where
  app _ := ↾fun z => z.x
  naturality _ _ _ := rfl

def secondObj (p : Vertex C) (K : SSet.{u}) : families p K ⟶ C where
  app _ := ↾fun z => z.y
  naturality _ _ _ := rfl

def index (X : E ⟶ C) (x : E.obj n) (f : n ⟶ m) (w : (Arr C).obj m)
    (h : Input p (X.app _ x) f w) : (Points p X).obj m :=
  ⟨(E.map f x,w),by
    apply Prod.ext h.1.symm
    change X.app m (E.map f x) = (tgt C).app m w
    rw [NatTrans.naturality_apply,h.2]⟩

def write (X Y : E ⟶ C) (d : Points p X ⟶ K) : E ⟶ families p K where
  app n := ↾fun x => {
    x := X.app _ x
    y := Y.app _ x
    get f w h := d.app _ (index X x f w h)
    nat := by
      intro m f w h l g k
      erw [← NatTrans.naturality_apply d g]
      apply congrArg (d.app _)
      exact Subtype.ext (Prod.ext (by simp [index]; rfl) rfl) }
  naturality := by
    intro n m f
    ext x
    apply Family.ext (NatTrans.naturality_apply X f x) (NatTrans.naturality_apply Y f x)
    intro l g w h k
    apply congrArg (d.app _)
    exact Subtype.ext (Prod.ext (by simp [index]; rfl) rfl)

def read (F : T ⟶ families p K) (e : T ⟶ Arr C)
    (h : ∀ {m} (x : T.obj m), Input p (F.app _ x).x (𝟙 m) (e.app _ x)) : T ⟶ K where
  app n := ↾fun z => (F.app _ z).get (𝟙 _) _ (h z)
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro z
    have hv : F.app m (T.map f z) = (F.app _ z).res f := NatTrans.naturality_apply F f z
    have he := NatTrans.naturality_apply e f z
    have k : Input p ((F.app _ z).res f).x (𝟙 m) (e.app _ (T.map f z)) := by
      rw [← hv]; exact h _
    have l : Input p (F.app n z).x (𝟙 n ≫ f) ((Arr C).map f (e.app _ z)) := by
      rw [Category.id_comp,← he]
      exact ⟨k.1,by simpa [Family.res] using k.2⟩
    refine (Family.eq_get hv _ _ (h _) k).trans ?_
    refine Eq.trans ?_ ((F.app _ z).nat (𝟙 n) _ (h z) f l)
    dsimp [Family.res]
    simp [he]

abbrev Part (S : E.Subcomplex) (p : Vertex C) (X : E ⟶ C) :=
  S.preimage (footMap p X)

def down (S : E.Subcomplex) (p : Vertex C) (X : E ⟶ C) :
    (Part S p X : SSet) ⟶ (S : SSet) where
  app _ := ↾fun z => ⟨z.val.val.1,z.property⟩
  naturality _ _ _ := rfl

lemma inputPart {S : E.Subcomplex} (F : (S : SSet) ⟶ families p K)
    (hx : F ≫ firstObj p K = S.ι ≫ X) (z : (Part S p X : SSet).obj m) :
    Input p ((down S p X ≫ F).app _ z).x (𝟙 m) z.val.val.2 := by
  refine ⟨(congrArg Prod.fst z.val.property).symm,?_⟩
  rw [C.map_id]
  exact (congrArg Prod.snd z.val.property).symm.trans (atApp hx ((down S p X).app _ z)).symm

def restrict {S : E.Subcomplex} (F : (S : SSet) ⟶ families p K)
    (hx : F ≫ firstObj p K = S.ι ≫ X) : (Part S p X : SSet) ⟶ K :=
  read (down S p X ≫ F) ((Part S p X).ι ≫ pointMap p X) (inputPart F hx)

lemma agree {S : E.Subcomplex} (F : (S : SSet) ⟶ families p K)
    (hx : F ≫ firstObj p K = S.ι ≫ X) (hy : F ≫ secondObj p K = S.ι ≫ Y)
    {d : Points p X ⟶ K} (hd : (Part S p X).ι ≫ d = restrict F hx) :
    S.ι ≫ write X Y d = F := by
  ext n z
  refine Family.ext (atApp hx z).symm (atApp hy z).symm ?_
  intro m f w h k
  let u : (Part S p X : SSet).obj m := ⟨index X z.val f w h,S.map f z.property⟩
  have e : F.app _ ((S : SSet).map f z) = (F.app _ z).res f := NatTrans.naturality_apply F f z
  have i : Input p ((F.app n z).res f).x (𝟙 m) w :=
    ⟨k.1,by rw [C.map_id]; exact k.2⟩
  refine (atApp hd u).trans ((Family.eq_get e _ w (inputPart F hx u) i).trans ?_)
  dsimp [Family.res]
  simp

lemma outputExtend [C.Quasicategory] {S : E.Subcomplex} (M : Motion S)
    (a : (S : SSet) ⟶ (output p : SSet))
    (hx : (a ≫ (output p).ι) ≫ firstObj p _ = S.ι ≫ X)
    (hy : (a ≫ (output p).ι) ≫ secondObj p _ = S.ι ≫ Y) :
    ∃ z : E ⟶ (output p : SSet), a = S.ι ≫ z := by
  let F := a ≫ (output p).ι
  let U := Part S p X
  let q := restrict F hx
  have h {m} (z : (U : SSet).obj m) :
      Input p (F.app _ ((down S p X).app _ z)).y (𝟙 m) (q.app _ z) :=
    (a.app _ ((down S p X).app _ z)).property _ _ (inputPart F hx z)
  have s : q ≫ src C = U.ι ≫ SSet.const p := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    exact (h z).1
  have t : q ≫ tgt C = U.ι ≫ footMap p X ≫ Y := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    have k := (h z).2
    rw [C.map_id] at k
    exact k.trans (atApp hy ((down S p X).app _ z))
  obtain ⟨N⟩ := M.points p X
  obtain ⟨d,hd,l,r⟩ := N.arrows q (SSet.const p) (footMap p X ≫ Y) s t
  have ok : Subcomplex.range (write X Y d) ≤ output p := by
    rintro n _ ⟨x,rfl⟩ m f w k
    let z := index X x f w k
    exact ⟨atApp l z,(atApp r z).trans (NatTrans.naturality_apply Y f x)⟩
  refine ⟨Subcomplex.lift _ ok,(cancel_mono (output p).ι).mp ?_⟩
  rw [Category.assoc,Subcomplex.lift_ι]
  exact (agree F hx hy hd).symm

lemma quasi [C.Quasicategory] (p : Vertex C) : (output p : SSet).Quasicategory where
  hornFilling' n i a l r := by
    obtain ⟨X,hx⟩ := Quasicategory.hornFilling l r ((a ≫ (output p).ι) ≫ firstObj p _)
    obtain ⟨Y,hy⟩ := Quasicategory.hornFilling l r ((a ≫ (output p).ι) ≫ secondObj p _)
    obtain ⟨M⟩ := hornMotion.{u} l r
    exact outputExtend M a hx hy

lemma inputWhole (F : E ⟶ families p K)
    (hx : F ≫ firstObj p K = X) (z : (Points p X).obj m) :
    Input p ((footMap p X ≫ F).app _ z).x (𝟙 m) z.val.2 := by
  refine ⟨(congrArg Prod.fst z.property).symm,?_⟩
  rw [C.map_id]
  exact (congrArg Prod.snd z.property).symm.trans (atApp hx z.val.1).symm

def whole (F : E ⟶ families p K) (hx : F ≫ firstObj p K = X) : Points p X ⟶ K :=
  read (footMap p X ≫ F) (pointMap p X) (inputWhole F hx)

lemma wholeEq (F : E ⟶ families p K) (hx : F ≫ firstObj p K = X)
    (hy : F ≫ secondObj p K = Y) : write X Y (whole F hx) = F := by
  ext n z
  refine Family.ext (atApp hx z).symm (atApp hy z).symm ?_
  intro m f w h k
  have e : F.app _ (E.map f z) = (F.app _ z).res f := NatTrans.naturality_apply F f z
  have i : Input p ((F.app n z).res f).x (𝟙 m) w :=
    ⟨k.1,by rw [C.map_id]; exact k.2⟩
  refine (Family.eq_get e _ w (inputWhole F hx (index X z f w h)) i).trans ?_
  dsimp [Family.res]
  simp

lemma wholeEnds (a : E ⟶ (output p : SSet))
    (hx : (a ≫ (output p).ι) ≫ firstObj p _ = X)
    (hy : (a ≫ (output p).ι) ≫ secondObj p _ = Y) :
    whole (a ≫ (output p).ι) hx ≫ src C = SSet.const p ∧
    whole (a ≫ (output p).ι) hx ≫ tgt C = footMap p X ≫ Y := by
  let F := a ≫ (output p).ι
  have h {m} (z : (Points p X).obj m) :
      Input p (F.app _ z.val.1).y (𝟙 m) ((whole F hx).app _ z) :=
    (a.app _ z.val.1).property _ _ (inputWhole F hx z)
  constructor
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    exact (h z).1
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    have k := (h z).2
    rw [C.map_id] at k
    exact k.trans (atApp hy z.val.1)

abbrev arrowsOf (a : T ⟶ (decorated p : SSet)) := a ≫ (decorated p).ι ≫ fst _ _
abbrev facesOf (a : T ⟶ (decorated p : SSet)) := a ≫ (decorated p).ι ≫ snd _ _

lemma prescribed {S : E.Subcomplex} (a : (S : SSet) ⟶ (decorated p : SSet))
    (F : E ⟶ families p (Arr C)) (hx : F ≫ firstObj p _ = X)
    (k : facesOf a ≫ firstObj p _ = S.ι ≫ X)
    (e : facesOf a ≫ edgeFam 1 p = S.ι ≫ F)
    (b : E ⟶ Arr C) (hb : S.ι ≫ b = arrowsOf a) :
    let U := Part S p X
    let q := restrict (facesOf a) k
    q ≫ edgeRestriction C 2 = U.ι ≫ pointMap p X ∧
    q ≫ edgeRestriction C 1 = U.ι ≫ whole F hx ∧
    q ≫ edgeRestriction C 0 = U.ι ≫ footMap p X ≫ b := by
  intro U q
  have sides {m} (z : (U : SSet).obj m) :
      (edgeRestriction C 2).app _ (q.app _ z) = z.val.val.2 ∧
      (edgeRestriction C 0).app _ (q.app _ z) = (arrowsOf a).app _ ((down S p X).app _ z) := by
    let y := (down S p X).app _ z
    have h := (a.app _ y).property.1.2.2 (𝟙 m) _ (inputPart (facesOf a) k z)
    rw [(Arr C).map_id] at h
    exact h
  refine ⟨?_,?_,?_⟩
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    exact (sides z).1
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    exact Family.eq_get (atApp e ((down S p X).app _ z)) _ _ (inputPart (facesOf a) k z)
      (inputWhole F hx z.val)
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    exact (sides z).2.trans (atApp hb ((down S p X).app _ z)).symm

lemma decorate (F : E ⟶ families p (Arr C)) (hx : F ≫ firstObj p _ = X)
    (hy : F ≫ secondObj p _ = Y) (o : E ⟶ (output p : SSet)) (ho : F = o ≫ (output p).ι)
    (b : E ⟶ Arr C) (s : b ≫ src C = X) (t : b ≫ tgt C = Y)
    (d : Points p X ⟶ Tri C) (l : d ≫ edgeRestriction C 2 = pointMap p X)
    (m : d ≫ edgeRestriction C 1 = whole F hx) (r : d ≫ edgeRestriction C 0 = footMap p X ≫ b) :
    ∃ z : E ⟶ (decorated p : SSet), arrowsOf z = b ∧ facesOf z = write X Y d ∧
      z ≫ project p = o := by
  have eq : write X Y d ≫ edgeFam 1 p = F := by
    change write X Y (d ≫ edgeRestriction C 1) = F
    rw [m,wholeEq F hx hy]
  let g := CartesianMonoidalCategory.lift b (write X Y d)
  have good : Subcomplex.range g ≤ decorated p := by
    rintro n _ ⟨x,rfl⟩
    constructor
    · refine ⟨atApp s x,atApp t x,?_⟩
      intro j f w h
      let u := index X x f w h
      exact ⟨atApp l u,(atApp r u).trans (NatTrans.naturality_apply b f x)⟩
    · change (write X Y d ≫ edgeFam 1 p).app _ x ∈ (output p).obj _
      rw [eq,ho]
      exact (o.app _ x).property
  exact ⟨Subcomplex.lift g good,rfl,rfl,(cancel_mono (output p).ι).mp (eq.trans ho)⟩

lemma extendDecoration [C.Quasicategory] {S : E.Subcomplex} (M : Motion S)
    (a : (S : SSet) ⟶ (decorated p : SSet)) (o : E ⟶ (output p : SSet))
    (sq : a ≫ project p = S.ι ≫ o) :
    ∃ z : E ⟶ (decorated p : SSet), S.ι ≫ z = a ∧ z ≫ project p = o := by
  let F := o ≫ (output p).ι
  let X := F ≫ firstObj p _
  let Y := F ≫ secondObj p _
  have e : facesOf a ≫ edgeFam 1 p = S.ι ≫ F := congrArg (· ≫ (output p).ι) sq
  have k : facesOf a ≫ firstObj p _ = S.ι ≫ X := congrArg (· ≫ firstObj p _) e
  have j : facesOf a ≫ secondObj p _ = S.ι ≫ Y := congrArg (· ≫ secondObj p _) e
  have asrc : arrowsOf a ≫ src C = S.ι ≫ X := by
    rw [← k]
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    exact (a.app _ z).property.1.1
  have atgt : arrowsOf a ≫ tgt C = S.ι ≫ Y := by
    rw [← j]
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    exact (a.app _ z).property.1.2.1
  obtain ⟨b,hb,s,t⟩ := M.arrows (arrowsOf a) X Y asrc atgt
  obtain ⟨u,v,w⟩ := prescribed a F rfl k e b hb
  obtain ⟨N⟩ := M.points p X
  have ends := wholeEnds (X := X) (Y := Y) o rfl rfl
  have ps : pointMap p X ≫ src C = footMap p X ≫ SSet.const p :=
    (endsOf (𝟙 (Points p X))).1
  have pt : pointMap p X ≫ tgt C = footMap p X ≫ X :=
    (endsOf (𝟙 (Points p X))).2
  obtain ⟨d,hd,l,m,r⟩ := N.triangles (restrict (facesOf a) k) (pointMap p X)
    (whole F (X := X) rfl) (footMap p X ≫ b)
    (ps.trans ((SSet.comp_const _ _).trans ends.1.symm))
    (by rw [pt,Category.assoc,s]) (by rw [Category.assoc (footMap p X) b,t]; exact ends.2) u v w
  obtain ⟨z,zb,zd,zo⟩ := decorate F rfl rfl o rfl b s t d l m r
  refine ⟨z,?_,zo⟩
  apply (cancel_mono (decorated p).ι).mp
  apply CartesianMonoidalCategory.hom_ext
  · change S.ι ≫ arrowsOf z = arrowsOf a
    rw [zb,hb]
  · change S.ι ≫ facesOf z = facesOf a
    rw [zd]
    exact agree (facesOf a) k j hd

lemma inner [C.Quasicategory] (p : Vertex C) : InnerFibration (project p) := by
  constructor
  rintro _ _ _ ⟨i,l,r⟩
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨M⟩ := hornMotion.{u} l r
  obtain ⟨z,h,k⟩ := extendDecoration M a b sq.w
  exact ⟨⟨z,h,k⟩⟩

end Horn

theorem outputQuasicategory (p : Vertex Spaces.{u}) (_hp : Diagram.objectSpace p = 𝟙_ SSet) :
    (output p : SSet).Quasicategory := by
  have := MotMapping.spaces.{u}.1
  exact Horn.quasi p

theorem projectInner (p : Vertex Spaces.{u}) (_hp : Diagram.objectSpace p = 𝟙_ SSet) :
    InnerFibration (project p) := by
  have := MotMapping.spaces.{u}.1
  exact Horn.inner p

end GeoVolumeTwo.MotYoneda.Pointed.Classifier
