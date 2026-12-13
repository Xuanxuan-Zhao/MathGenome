import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayRelativeInterpolation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayOperations

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Long
open Opposite
open Mot SSet Transitions
variable {n l : SimplexCategory} {T U : SSet.{v+1}}
lemma tileRestrict (h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) (x : base.obj (op n))
    (t : n ⟶ ⦋2⦌) (z : T.obj (op n)) (α : l ⟶ n) :
    (tile h x t z).restrict α =
      tile h (base.map α.op x) (α ≫ t) (T.map α.op z) := by
  let y : (base ⊗ (Δ[2] ⊗ T)).obj (op n) := (x,stdSimplex.objEquiv.symm t,z)
  have e : (base ⊗ (Δ[2] ⊗ T)).map α.op y =
      (base.map α.op x,stdSimplex.objEquiv.symm (α ≫ t),T.map α.op z) := rfl
  have w := NatTrans.naturality_apply (panel h) α.op y
  rw [e] at w
  exact w.symm

lemma tilePre (h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) (x : base.obj (op n))
    (t : n ⟶ ⦋2⦌) (z : U.obj (op n)) (f : U ⟶ T) :
    tile (f ≫ h) x t z = tile h x t (f.app _ z) := by
  unfold tile panel
  rw [uncurry_natural_left,uncurry_natural_left]
  rfl

end GeoVolumeTwo.MotDay.Restriction.Relative.Long
namespace GeoVolumeTwo.MotDay.Restriction.Relative.Interpolation
open Opposite Mot SSet
variable {n l m : SimplexCategory} {i j k : Index n}

open Classical in
/-- Read the latest interval value among the vertices before 2 in each flag level,
using zero if no such vertex occurs. -/
def clock (t : n ⟶ ⦋2⦌) (u : Index n →o Fin 2) (s : Flag n m)
    (hs : Monotone s) : Index m →o Fin 2 where
  toFun b := if ∃ a ∈ s b, t.toOrderHom a < 2 ∧ u a = 1 then 1 else 0
  monotone' := by
    intro b c e
    dsimp only
    split
    · rename_i h
      obtain ⟨a,ha,v⟩ := h
      rw [ite_eq_left (show ∃ a ∈ s c, t.toOrderHom a < 2 ∧ u a = 1 from ⟨a,hs e ha,v⟩)]
    · exact Fin.zero_le _

lemma bit_eq (a b : Fin 2) (e : a = 1 ↔ b = 1) : a = b := by omega

lemma clock_one (t : n ⟶ ⦋2⦌) (u : Index n →o Fin 2) (s : Flag n m)
    (hs : Monotone s) (b : Index m) :
    clock t u s hs b = 1 ↔ ∃ a ∈ s b, t.toOrderHom a < 2 ∧ u a = 1 := by
  classical
  change (if ∃ a ∈ s b, t.toOrderHom a < 2 ∧ u a = 1 then (1 : Fin 2) else 0) = 1 ↔ _
  split <;> simp_all

lemma clock_image (t : n ⟶ ⦋2⦌) (u : Index n →o Fin 2) (a : l ⟶ n)
    (s : Flag l m) (h : Monotone s) (g : Monotone (imageFlag a s)) :
    clock (a ≫ t) (u.comp a.toOrderHom) s h = clock t u (imageFlag a s) g := by
  apply OrderHom.ext
  funext b
  apply bit_eq
  rw [clock_one,clock_one]
  constructor
  · rintro ⟨x,hx,p⟩
    exact ⟨a.toOrderHom x,Set.mem_image_of_mem _ hx,p⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,p⟩
    exact ⟨x,hx,p⟩

lemma clock_comp (t : n ⟶ ⦋2⦌) (u : Index n →o Fin 2)
    {s r w : Flag n m} (h : Admissible i j s) (g : Admissible j k r)
    (d : Admissible i k w) (e : ∀ b, w b = s b ∪ r b) :
    t.toOrderHom j < 2 ∧
      clock t u r g.1 = clock t u w d.1 ∨
    clock t u s h.1 = clock t u w d.1 ∧ ¬ t.toOrderHom j < 2 := by
  by_cases hj : t.toOrderHom j < 2
  · left
    refine ⟨hj,?_⟩
    apply OrderHom.ext
    funext b
    have key : (∃ a ∈ r b, t.toOrderHom a < 2 ∧ u a = 1) ↔
        (∃ a ∈ w b, t.toOrderHom a < 2 ∧ u a = 1) := by
      rw [e b]
      constructor
      · rintro ⟨a,ha,v⟩
        exact ⟨a,Or.inr ha,v⟩
      rintro ⟨a,ha|ha,v,z⟩
      · have aj := ((h.2 b).2.2 ha).2
        have m := u.monotone aj
        exact ⟨j,(g.2 b).1,hj,by omega⟩
      · exact ⟨a,ha,v,z⟩
    apply bit_eq
    rw [clock_one,clock_one]
    exact key
  · right
    have k' : ∀ b a, a ∈ r b → ¬ t.toOrderHom a < 2 := by
      intro b a ha
      have := t.toOrderHom.monotone ((g.2 b).2.2 ha).1
      exact fun v => hj (lt_of_le_of_lt this v)
    refine ⟨?_,hj⟩
    apply OrderHom.ext
    funext b
    have key : (∃ a ∈ s b, t.toOrderHom a < 2 ∧ u a = 1) ↔
        (∃ a ∈ w b, t.toOrderHom a < 2 ∧ u a = 1) := by
      rw [e b]
      constructor
      · rintro ⟨a,ha,v⟩
        exact ⟨a,Or.inl ha,v⟩
      rintro ⟨a,ha|ha,v,z⟩
      · exact ⟨a,ha,v,z⟩
      · exact (k' b a ha v).elim
    apply bit_eq
    rw [clock_one,clock_one]
    exact key

def Track.sample (X : Track.{v} n) (t : n ⟶ ⦋2⦌) (h : X.Stable t)
    (u : Index n →o Fin 2) : Cell.{v} n where
  ob := X.ob
  act i j m s g := X.act i j m s g (clock t u s g.1)
  inv _ _ _ _ _ _ := X.inv _ _ _ _ _ _
  natural i j m s g l a d := X.natural i j m s g (clock t u s g.1) l a d
  unit i m s g _ := X.unit i m s g _
  comp := by
    intro i j k m s r w a b c e x
    rw [X.comp i j k m s r w a b c _ e]
    rcases clock_comp t u a b c e with ⟨l,r'⟩|⟨l,r'⟩
    · rw [r',h i j (.inl l) m s a (clock t u s a.1) (clock t u w c.1)]
    · rw [l,h j k (.inr r') m r b (clock t u r b.1) (clock t u w c.1)]

lemma Track.sample_restrict (X : Track.{v} n) (t : n ⟶ ⦋2⦌) (h : X.Stable t)
    (u : Index n →o Fin 2) (a : l ⟶ n)
    (g : (X.restrict a).Stable (a ≫ t)) :
    (X.sample t h u).restrict a =
      (X.restrict a).sample (a ≫ t) g (u.comp a.toOrderHom) := by
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext i j m s d
  dsimp only [CoherentSimplex.restrict, Track.sample, Track.restrict]
  rw [clock_image t u a s d.1 (admissible_image a d).1]

lemma Track.sample_end (X : Track.{v} n) (t : n ⟶ ⦋2⦌) (h : X.Stable t) (b : Fin 2) :
    X.sample t h (OrderHom.const _ b) = X.atTime b := by
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext i j m s d
  dsimp only [Track.sample,Track.atTime]
  by_cases e : t.toOrderHom i < 2
  · have a : clock t (OrderHom.const _ b) s d.1 = OrderHom.const _ b := by
      apply OrderHom.ext
      funext l
      have v : (∃ a ∈ s l, t.toOrderHom a < 2 ∧ b = 1) ↔ b = 1 :=
        ⟨fun ⟨_,_,_,k⟩ => k,fun k => ⟨i,(d.2 l).1,e,k⟩⟩
      apply bit_eq
      rw [clock_one]
      exact v
    rw [a]
  · exact h i j (.inr e) m s d _ _

lemma Track.sample_fixed (X : Track.{v} n) (t : n ⟶ ⦋2⦌) (h : X.Stable t)
    (u : Index n →o Fin 2) (e : ∀ i j, X.Still i j) :
    X.sample t h u = X.atTime 0 := by
  apply CoherentSimplex.ext_act
  · rfl
  apply heq_of_eq
  funext i j m s d
  exact e i j m s d _ _
end GeoVolumeTwo.MotDay.Restriction.Relative.Interpolation

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Interpolation
open Opposite Mot SSet Transitions Long
variable {T U : SSet.{v+1}} {n l : SimplexCategory}
  {a b : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}

lemma sameTiles (e : ∀ (n : SimplexCategory) (x : base.obj (op n)) (t : n ⟶ ⦋2⦌)
    (z : T.obj (op n)), tile a x t z = tile b x t z) : a = b := by
  apply uncurry_injective
  apply uncurry_injective
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨x,t,z⟩
  obtain ⟨t,rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  exact e m.unop x t z

lemma sameSide (i : Fin 3) (e : ∀ (n : SimplexCategory) (x : base.obj (op n)) (t : n ⟶ ⦋1⦌)
    (z : T.obj (op n)), tile a x (t ≫ SimplexCategory.δ i) z =
      tile b x (t ≫ SimplexCategory.δ i) z) :
    a ≫ edgeRestriction _ i = b ≫ edgeRestriction _ i := by
  apply uncurry_injective
  apply uncurry_injective
  rw [edgeRestriction,uncurry_pre_app,uncurry_pre_app,uncurry_natural_left,uncurry_natural_left]
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨x,t,z⟩
  obtain ⟨t,rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  exact e m.unop x t z

variable (M : Motion.{v} T)

def Motion.eval (x : base.obj (op n)) (t : n ⟶ ⦋2⦌) (z : T.obj (op n))
    (u : Index n →o Fin 2) := (M.track x t z).sample t (M.stable x t z) u

lemma Motion.eval_natural (x : base.obj (op n)) (t : n ⟶ ⦋2⦌) (z : T.obj (op n))
    (u : Index n →o Fin 2) (α : l ⟶ n) :
    (M.eval x t z u).restrict α =
      M.eval (base.map α.op x) (α ≫ t) (T.map α.op z) (u.comp α.toOrderHom) := by
  have h : ((M.track x t z).restrict α).Stable (α ≫ t) := by
    rw [M.natural]
    apply M.stable
  unfold Motion.eval
  rw [Track.sample_restrict _ _ _ _ _ h]
  congr 1
  exact M.natural x t z α

def Motion.diagram : base ⊗ (Δ[2] ⊗ (T ⊗ Δ[1])) ⟶ Categories.{v} where
  app m := ↾fun y => M.eval y.1 (stdSimplex.objEquiv y.2.1) y.2.2.1
    (stdSimplex.asOrderHom y.2.2.2)
  naturality := by
    intro n l f
    apply ConcreteCategory.hom_ext
    rintro ⟨x,t,z,u⟩
    exact (M.eval_natural x (stdSimplex.objEquiv t) z (stdSimplex.asOrderHom u) f.unop).symm

def Motion.realize : T ⊗ Δ[1] ⟶ Mapping Δ[2] Monoidal.Ambient.{v} :=
  curry (curry M.diagram)

lemma Motion.tile_realize (x : base.obj (op n)) (t : n ⟶ ⦋2⦌) (z : T.obj (op n))
    (u : (Δ[1] : SSet.{v+1}).obj (op n)) :
    tile M.realize x t (z,u) = M.eval x t z (stdSimplex.asOrderHom u) := by
  unfold Long.tile Long.panel Motion.realize
  rw [uncurry_curry,uncurry_curry]
  rfl

lemma Motion.end_eq (c : Fin 2) (e : M.Starts a c) :
    MotKan.endpoint _ c ≫ M.realize = a := by
  apply sameTiles
  intro n x t z
  rw [tilePre]
  change tile M.realize x t (z, stdSimplex.const 1 c _) = _
  rw [M.tile_realize]
  exact (Track.sample_end _ t (M.stable x t z) c).trans (e n x t z)

lemma Motion.side_eq (c : Fin 3) (e : M.Starts a 0) (h : M.FixedSide c) :
    M.realize ≫ edgeRestriction _ c = fst _ _ ≫ a ≫ edgeRestriction _ c := by
  rw [← Category.assoc]
  apply sameSide
  rintro n x t ⟨z,u⟩
  erw [M.tile_realize,tilePre,Motion.eval,Track.sample_fixed _ _ _ _ (h n x t z)]
  exact e n x _ z

lemma Motion.over_eq (f : U ⟶ T) (e : M.Starts a 0) (h : M.FixedOver f) :
    (f ▷ Δ[1]) ≫ M.realize = fst _ _ ≫ f ≫ a := by
  apply sameTiles
  intro n x t w
  rw [tilePre,tilePre,tilePre]
  obtain ⟨z,u⟩ := w
  change tile M.realize x t (f.app _ z,u) = tile a x t (f.app _ z)
  rw [M.tile_realize,Motion.eval,Track.sample_fixed _ _ _ _ (h n x t z)]
  exact e n x _ _

lemma Motion.firstSide : M.FixedSide 2 := by
  intro n x t z i j
  apply M.stable
  left
  change (SimplexCategory.δ (2 : Fin 3)).toOrderHom (t.toOrderHom j) < 2
  generalize t.toOrderHom j = k
  fin_cases k <;> decide

lemma connectRealize {f : U ⟶ T} (h : Connect a b f) :
    ∃ H : T ⊗ Δ[1] ⟶ Mapping Δ[2] Monoidal.Ambient.{v},
      ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧ (f ▷ Δ[1]) ≫ H = fst _ _ ≫ f ≫ a ∧
      H ≫ edgeRestriction _ 2 = fst _ _ ≫ a ≫ edgeRestriction _ 2 ∧
      H ≫ edgeRestriction _ 1 = fst _ _ ≫ a ≫ edgeRestriction _ 1 := by
  obtain ⟨X,l,r,s,t⟩ := h
  exact ⟨X.realize,X.end_eq 0 l,X.end_eq 1 r,X.over_eq f l t,
    X.side_eq 2 l X.firstSide,X.side_eq 1 l s⟩

open Mot.SmallCategories Core
variable {ob : Index n → {X : SSet.{v} // X.Quasicategory}}

/-- Decode the homotopy on each hom object, pulling back the flag and
the interval coordinate together in the naturality equation. -/
def Track.ofActions (f : Actions ob) (e : Unital f) (c : Composable f) : Track.{v} n where
  ob := ob
  act i j _ _ h u := readAction (f i j) h u
  inv i j m s h u := by
    have := (ob j).property
    unfold readAction
    exact (family_iff _).mp (Subtype.property _)
  natural i j m s h u l a g := by
    let y : (flags.{v} i j ⊗ Δ[1]).obj (op m) :=
      (ULift.up (⟨s,h⟩ : {s : Flag n m // Admissible i j s}),
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk u))
    change family ((f i j).app _ ((flags i j ⊗ Δ[1]).map a.op y)).val = _
    rw [NatTrans.naturality_apply]
    exact family_natural ((f i j).app _ y).val a
  unit := e
  comp := c

/-- Re-encode all times at once as a map into the core. -/
def Track.actions (X : Track.{v} n) : Actions X.ob := fun i j => {
  app m := ↾fun y => ⟨encode (X.act i j _ _ y.1.down.property (stdSimplex.asOrderHom y.2)), by
    have := (X.ob j).property
    rw [family_iff,family_encode]
    apply X.inv⟩
  naturality := by
    intro m l a
    apply ConcreteCategory.hom_ext
    intro y
    apply Subtype.ext
    apply Function.LeftInverse.injective (@encode_family (X.ob i).val (X.ob j).val l.unop)
    change family (encode _) = family ((Mapping _ _).map a (encode _))
    rw [family_encode]
    refine Eq.trans ?_ (family_natural (encode (X.act i j _ _ y.1.down.property
      (stdSimplex.asOrderHom y.2))) a.unop).symm
    rw [family_encode]
    exact X.natural i j _ _ y.1.down.property (stdSimplex.asOrderHom y.2) _ a.unop _ }

lemma Track.actions_ofActions (f : Actions ob) (e : Unital f) (c : Composable f) :
    (Track.ofActions f e c).actions = f := by
  funext i j
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro y
  apply Subtype.ext
  exact encode_family ((f i j).app _ y).val

lemma Track.actions_restrict (X : Track.{v} n) (α : l ⟶ n) :
    (X.restrict α).actions = X.actions.pull α := by
  funext i j
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro y
  rfl

lemma Track.actions_ofActions_restrict (f : Actions ob) (e : Unital f) (c : Composable f)
    (α : l ⟶ n) :
    ((Track.ofActions f e c).restrict α).actions = f.pull α :=
  (Track.actions_restrict _ α).trans
    (congrArg (fun g : Actions ob => g.pull α) (Track.actions_ofActions f e c))

lemma Track.recovers (X : Track.{v} n) : Recovers X X.actions :=
  ⟨rfl,fun _ _ _ _ _ => HEq.rfl⟩

theorem assemble (f : Actions ob) (e : Unital f) (c : Composable f) :
    ∃ X : Track.{v} n, Recovers X f ∧
      ∀ {l : SimplexCategory} (α : l ⟶ n), Recovers (X.restrict α) (f.pull α) := by
  let X := Track.ofActions f e c
  refine ⟨X,?_,?_⟩
  · exact (congrArg (Recovers X) (Track.actions_ofActions f e c)).mp X.recovers
  · intro l α
    exact (congrArg (Recovers (X.restrict α))
      (Track.actions_ofActions_restrict f e c α)).mp (X.restrict α).recovers

end GeoVolumeTwo.MotDay.Restriction.Relative.Interpolation
