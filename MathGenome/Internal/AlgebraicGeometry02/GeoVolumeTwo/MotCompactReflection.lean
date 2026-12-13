import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactReflection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMapping

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotCompact
open Mot SSet MotMappingCore MotMappingCore.Pointwise
namespace Tests
open MotMappingCopowers
variable {A B C T : SSet.{u}}

def homSetoid (A B : SSet.{u}) : Setoid (A ⟶ B) where
  r := Rel
  iseqv := ⟨fun a => .refl a, fun h => .symm _ _ h, fun h k => .trans _ _ _ h k⟩

abbrev Classes (A T : SSet.{u}) := Quotient (homSetoid A T)

def pull (f : A ⟶ B) (T : SSet.{u}) : Classes B T → Classes A T :=
  Quotient.map (fun g => f ≫ g) (fun _ _ => preRel f)

lemma pull_comp (f : A ⟶ B) (g : B ⟶ C) :
    pull (f ≫ g) T = pull f T ∘ pull g T := by
  funext x
  induction x using Quotient.inductionOn with
  | _ a => exact congrArg (Quotient.mk (homSetoid A T)) (Category.assoc f g a)

lemma pull_rel {f g : A ⟶ B} (h : Rel f g) : pull f T = pull g T := by
  funext x
  induction x using Quotient.inductionOn with
  | _ a => exact Quotient.sound (post h a)

def TestsKan (f : A ⟶ B) := ∀ (T : SSet.{u}) [T.KanComplex], Function.Bijective (pull f T)

lemma ofInverse (f : A ⟶ B) (g : B ⟶ A) (h : Rel (f ≫ g) (𝟙 A))
    (k : Rel (g ≫ f) (𝟙 B)) : TestsKan f := by
  intro T _
  have l (X : SSet.{u}) : pull (𝟙 X) T = id := by
    funext z
    induction z using Quotient.inductionOn with
    | _ a => exact congrArg (Quotient.mk (homSetoid X T)) (Category.id_comp a)
  exact Function.bijective_iff_has_inverse.mpr ⟨pull g T,
    fun z => congrFun ((pull_comp g f).symm.trans ((pull_rel k).trans (l B))) z,
    fun z => congrFun ((pull_comp f g).symm.trans ((pull_rel h).trans (l A))) z⟩

lemma anodyne (i : A ⟶ B) (hi : anodyneExtensions i) : TestsKan i := by
  intro T _
  choose e he using (fun a : A ⟶ T => extendKan i hi a)
  have move (a b : B ⟶ T) (h : Step (i ≫ a) (i ≫ b)) : Step a b := by
    obtain ⟨H,h,k⟩ := h
    obtain ⟨q,_,s,t⟩ := pathExtension i hi a b (curry ((β_ _ _).hom ≫ H))
      (by rw [uncurry_curry,← Category.assoc]; exact h)
      (by rw [uncurry_curry,← Category.assoc]; exact k)
    exact ⟨(β_ _ _).hom ≫ uncurry q,by rw [← Category.assoc]; exact s,
      by rw [← Category.assoc]; exact t⟩
  have back (a : B ⟶ T) : Rel a (e (i ≫ a)) :=
    .rel _ _ (move _ _ (by rw [he]; exact ⟨fst _ _ ≫ i ≫ a,rfl,rfl⟩))
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        intro h
        have w : Rel (i ≫ a) (i ≫ b) := Quotient.exact h
        have z := relMap e (fun a b hab => move _ _ (by rw [he,he]; exact hab)) w
        exact Quotient.sound (show Rel a b from
          .trans _ _ _ (back a) (.trans _ _ _ z (.symm _ _ (back b))))
  · intro x
    induction x using Quotient.inductionOn with
    | _ a => exact ⟨Quotient.mk _ (e a),congrArg (Quotient.mk (homSetoid A T)) (he a)⟩

lemma kan [A.KanComplex] [B.KanComplex] (f : A ⟶ B) :
    TestsKan f ↔ Mot.WeakEquivalence f := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (h A).surjective (Quotient.mk _ (𝟙 A))
    induction z using Quotient.inductionOn with
    | _ g =>
      have e : Rel (f ≫ g) (𝟙 A) := Quotient.exact hz
      apply isoOfInverse f g e
      apply Quotient.exact (s := homSetoid B B)
      apply (h B).injective
      apply Quotient.sound
      change Rel (f ≫ g ≫ f) (f ≫ 𝟙 B)
      rw [← Category.assoc,Category.comp_id]
      simpa only [Category.id_comp] using post e f
  · intro h
    obtain ⟨g,k,l⟩ := inverse f h
    exact ofInverse f g (.symm _ _ (.rel _ _ l)) (.symm _ _ (.rel _ _ k))

lemma cancelLeft (f : A ⟶ B) (g : B ⟶ C) (hf : TestsKan f) :
    TestsKan (f ≫ g) ↔ TestsKan g := by
  unfold TestsKan
  exact forall_congr' fun T => forall_congr' fun _ => by
    rw [pull_comp,Function.Bijective.of_comp_iff' (hf T)]

lemma cancelRight (f : A ⟶ B) (g : B ⟶ C) (hg : TestsKan g) :
    TestsKan (f ≫ g) ↔ TestsKan f := by
  unfold TestsKan
  exact forall_congr' fun T => forall_congr' fun _ => by
    rw [pull_comp,Function.Bijective.of_comp_iff _ (hg T)]

lemma weak (f : A ⟶ B) : TestsKan f ↔ Mot.WeakEquivalence f := by
  constructor
  · intro hf
    obtain ⟨R,i,h⟩ := MotKan.replacement.{u}
    have := (h A).2.1
    have := (h B).2.1
    have w : TestsKan (R.map f) := by
      rw [← cancelLeft _ _ (anodyne _ (h A).1),← i.naturality,
        cancelRight _ _ (anodyne _ (h B).1)]
      exact hf
    have k := (MotKan.weakIso _).mp ((kan _).mp w)
    exact ⟨⟨_,(h A).2.1⟩,⟨_,(h B).2.1⟩,i.app A,i.app B,R.map f,
      (h A).1,(h B).1,(i.naturality f).symm,k⟩
  · rintro ⟨X,Y,i,j,g,hi,hj,w,k⟩
    have := X.property
    have := Y.property
    rw [← cancelRight _ _ (anodyne _ hj),← w,cancelLeft _ _ (anodyne _ hi),kan]
    exact (MotKan.weakIso g).mpr k

end Tests
namespace Tests
open MotMappingCopowers MotKan Limits
variable {A B : SSet.{u}}

lemma trivial (p : A ⟶ B) (hp : Mot.Kan.Trivial p) : TestsKan p := by
  have : HasLiftingProperty (initial.to B) p :=
    hp _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (initial.to _) (initial.to B) p (𝟙 B) := ⟨by simp⟩
  have := rimMono A
  have : HasLiftingProperty (A ◁ ∂Δ[1].ι) p :=
    hp _ (MorphismProperty.monomorphisms.infer_property _)
  let w : CommSq (both (p ≫ sq.lift) (𝟙 A)) (A ◁ ∂Δ[1].ι) p (fst _ _ ≫ p) :=
    ⟨by
      apply both_ext
      · change (p ≫ sq.lift) ≫ p = p
        rw [Category.assoc,sq.fac_right,Category.comp_id]
      · rfl⟩
  apply ofInverse p sq.lift _ (by rw [sq.fac_right]; exact .refl _)
  exact .rel _ _ ⟨w.lift,congrArg (ins A 0 ≫ ·) w.fac_left,congrArg (ins A 1 ≫ ·) w.fac_left⟩
end Tests
namespace Forward
open Mot.MappingUniversal MotKan Comparison
variable {A B E J K T : SSet.{u}}

variable {i : Fin 2}

/-- Relative path lifting from a chosen end, over an arbitrary base. -/
def Lift (i : Fin 2) (p : E ⟶ J) : Prop :=
  ∀ {T : SSet.{u}} (U : T.Subcomplex) (a : T ⟶ E) (w : (U : SSet) ⊗ Δ[1] ⟶ E)
    (b : T ⊗ Δ[1] ⟶ J), a ≫ p = endpoint _ i ≫ b → endpoint _ i ≫ w = U.ι ≫ a →
    w ≫ p = (U.ι ▷ _) ≫ b →
    ∃ z : T ⊗ Δ[1] ⟶ E, endpoint _ i ≫ z = a ∧ (U.ι ▷ _) ≫ z = w ∧ z ≫ p = b

def Fib (p : E ⟶ J) : Prop :=
  ∀ (j : Vertex J) {T : SSet.{u}} (U : T.Subcomplex) (a : (U : SSet) ⟶ E),
    a ≫ p = SSet.const j → ∃ d : T ⟶ E, U.ι ≫ d = a ∧ d ≫ p = SSet.const j

lemma fib_iff (p : E ⟶ J) : Fib p ↔ Mot.Kan.Fibers p := by
  rw [fiberTest]
  refine ⟨fun h j n a => h j ∂Δ[n] a,?_⟩
  intro h j T U a e
  let F := fiberProduct p (SSet.const (X := 𝟙_ SSet) j)
  have hc : Contractible F := (fiberTest p).mpr h j
  have ht : Mot.Kan.Trivial (toUnit F) := by
    apply (MotKan.boundary _).mp
    intro n
    refine ⟨fun {a b} _ => ?_⟩
    obtain ⟨d,hd⟩ := hc n a
    exact ⟨⟨d,hd,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  have : HasLiftingProperty U.ι (toUnit F) :=
    ht _ (MorphismProperty.monomorphisms.infer_property _)
  let q : (U : SSet) ⟶ F := pairOver a (toUnit _) (by rw [e,comp_const])
  let sq : CommSq q U.ι (toUnit F) (toUnit _) :=
    ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  refine ⟨sq.lift ≫ first _ _,by rw [← Category.assoc,sq.fac_left]; rfl,?_⟩
  rw [Category.assoc,(fiberProductSquare _ _).w,comp_const,comp_const]

variable (p : E ⟶ J) (a b : K ⟶ E)
def Bridge := fiberProduct
  (lift (ends a b) (fst K Δ[1] ≫ a ≫ p |> fun t => curry ((β_ _ _).hom ≫ t)))
  (lift (ends (evalAt E 1 0) (evalAt E 1 1)) (act p))

abbrev proj : Bridge p a b ⟶ K := first _ _
abbrev path : Bridge p a b ⟶ Arr E := second _ _
def line (z : T ⟶ Bridge p a b) : T ⊗ Δ[1] ⟶ E := (β_ _ _).hom ≫ uncurry (z ≫ path p a b)

lemma preLine (z : T ⟶ Bridge p a b) (i : A ⟶ T) :
    line p a b (i ≫ z) = (i ▷ _) ≫ line p a b z := by
  rw [line,line,Category.assoc,uncurry_natural_left]; rfl

lemma sides (z : T ⟶ Bridge p a b) :
    ι₀ ≫ line p a b z = z ≫ proj p a b ≫ a ∧
    ι₁ ≫ line p a b z = z ≫ proj p a b ≫ b ∧
    line p a b z ≫ p = fst _ _ ≫ z ≫ proj p a b ≫ a ≫ p := by
  have h : (z ≫ path p a b) ≫ ends (evalAt E 1 0) (evalAt E 1 1) =
      (z ≫ proj p a b) ≫ ends a b := by
    ext m x
    · exact congrArg (fun v => v.1.1) (z.app _ x).property.symm
    · exact congrArg (fun v => v.1.2) (z.app _ x).property.symm
  have q := end_condition.mp h.symm
  refine ⟨q.1,q.2,?_⟩
  have k : (z ≫ path p a b) ≫ act p =
      (z ≫ proj p a b) ≫ curry ((β_ _ _).hom ≫ fst K Δ[1] ≫ a ≫ p) := by
    ext m x; exact congrArg Prod.snd (z.app _ x).property.symm
  have l := congrArg uncurry k
  rw [act,uncurry_natural_right,uncurry_natural_left (z ≫ proj p a b),uncurry_curry] at l
  rw [line,Category.assoc,l]; rfl

lemma make (g : T ⟶ K) (H : T ⊗ Δ[1] ⟶ E)
    (s : ι₀ ≫ H = g ≫ a) (t : ι₁ ≫ H = g ≫ b) (w : H ≫ p = fst _ _ ≫ g ≫ a ≫ p) :
    ∃ z : T ⟶ Bridge p a b, z ≫ proj p a b = g ∧ line p a b z = H := by
  let e := curry ((β_ _ _).hom ≫ H)
  have h : g ≫ lift (ends a b) (curry ((β_ _ _).hom ≫ fst K Δ[1] ≫ a ≫ p)) =
      e ≫ lift (ends (evalAt E 1 0) (evalAt E 1 1)) (act p) := by
    apply CartesianMonoidalCategory.hom_ext
    · change g ≫ ends a b = e ≫ ends _ _
      apply end_condition.mpr
      rw [show uncurry e = _ from uncurry_curry _]
      exact ⟨s,t⟩
    · change g ≫ curry _ = e ≫ act p
      apply uncurry_injective
      rw [act,uncurry_natural_right,uncurry_natural_left,uncurry_curry,
        show uncurry e = _ from uncurry_curry _,Category.assoc,w]; rfl
  refine ⟨pairOver g e h,rfl,?_⟩
  change (β_ _ _).hom ≫ uncurry e = H
  rw [show uncurry e = _ from uncurry_curry _,← Category.assoc,SymmetricCategory.braiding_swap_eq_inv_braiding]
  simp

lemma bridgeExt {z w : T ⟶ Bridge p a b}
    (h : z ≫ proj p a b = w ≫ proj p a b) (k : line p a b z = line p a b w) : z = w :=
  over_ext h (uncurry_injective ((cancel_epi (β_ _ _).hom).mp k))

open Subcomplex.unionProd in
lemma join (U : T.Subcomplex) (x y : T ⟶ A) (d : (U : SSet) ⊗ Δ[1] ⟶ A)
    (s : SSet.ι₀ ≫ d = U.ι ≫ x) (t : SSet.ι₁ ≫ d = U.ι ≫ y) :
    ∃ z : (U.unionProd ∂Δ[1] : SSet) ⟶ A, ι₁ U ∂Δ[1] ≫ z = both x y ∧
      ι₂ U ∂Δ[1] ≫ z = d := by
  have h : (U.ι ▷ _) ≫ both x y = (U : SSet) ◁ ∂Δ[1].ι ≫ d :=
    both_ext s.symm t.symm
  let q := isPushout U ∂Δ[1]
  exact ⟨q.desc _ _ h,q.inl_desc _ _ _,q.inr_desc _ _ _⟩

open Subcomplex.unionProd in
lemma bridgeFib (hp : Fib p) (hab : a ≫ p = b ≫ p) : Fib (proj p a b) := by
  intro k T U z hz
  obtain ⟨s,t,w⟩ := sides p a b z
  rw [← Category.assoc,hz,SSet.const_comp] at s t
  rw [← Category.assoc z,hz,SSet.const_comp,comp_const] at w
  obtain ⟨v,hv,kv⟩ := join U (SSet.const (a.app _ k)) (SSet.const (b.app _ k))
    (line p a b z) (by rw [comp_const,s]) (by rw [comp_const,t])
  have h : v ≫ p = SSet.const ((a ≫ p).app _ k) := by
    apply (isPushout U ∂Δ[1]).hom_ext
    · rw [← Category.assoc,hv,comp_const]
      apply both_ext
      · change SSet.const (X := T) (a.app _ k) ≫ p = _
        rw [SSet.const_comp,comp_const]; rfl
      · change SSet.const (X := T) (b.app _ k) ≫ p = _
        rw [SSet.const_comp,comp_const,hab]; rfl
    · rw [← Category.assoc,kv,w,comp_const]
  obtain ⟨H,hH,wH⟩ := hp _ _ _ h
  have l := (Category.assoc (Subcomplex.unionProd.ι₁ U ∂Δ[1]) (U.unionProd ∂Δ[1]).ι H).symm
  rw [ι₁_ι,hH,hv] at l
  obtain ⟨q,hq,kq⟩ := make p a b (SSet.const k) H
    (by rw [SSet.const_comp]; exact congrArg (ins T 0 ≫ ·) l.symm)
    (by rw [SSet.const_comp]; exact congrArg (ins T 1 ≫ ·) l.symm)
    (by rw [wH,SSet.const_comp,comp_const])
  refine ⟨q,bridgeExt p a b ?_ ?_,hq⟩
  · rw [Category.assoc,hq,hz,comp_const]
  · rw [preLine,kq,← ι₂_ι,Category.assoc,hH,kv]

def turn (g : T ⟶ Arr A) : T ⊗ Δ[1] ⟶ A := (β_ _ _).hom ≫ uncurry g
def back (H : T ⊗ Δ[1] ⟶ A) : T ⟶ Arr A := curry ((β_ _ _).hom ≫ H)
lemma turned (H : T ⊗ Δ[1] ⟶ A) : turn (back H) = H := by
  rw [turn,back,uncurry_curry,← Category.assoc,SymmetricCategory.braiding_swap_eq_inv_braiding]
  simp
lemma turnInj : Function.Injective (turn (T := T) (A := A)) :=
  fun _ _ h => uncurry_injective ((cancel_epi (β_ _ _).hom).mp h)
lemma turnPre (i : B ⟶ T) (g : T ⟶ Arr A) : turn (i ≫ g) = (i ▷ _) ≫ turn g := by
  rw [turn,turn,uncurry_natural_left]; rfl
lemma turnPost (g : T ⟶ Arr A) (r : A ⟶ B) : turn (g ≫ act r) = turn g ≫ r := by
  rw [turn,turn,act,uncurry_natural_right,Category.assoc]
lemma start (g : T ⟶ Arr A) : ι₀ ≫ turn g = g ≫ src A := end_uncurry g 0
lemma finish (g : T ⟶ Arr A) : ι₁ ≫ turn g = g ≫ tgt A := end_uncurry g 1

lemma turnEnd (g : T ⟶ Arr A) (i : Fin 2) :
    endpoint _ i ≫ turn g = g ≫ evalAt A 1 i := end_uncurry g i

lemma arrowLift (hp : Lift i p) (U : T.Subcomplex) (x : T ⟶ E)
    (w : (U : SSet) ⟶ Arr E) (d : T ⟶ Arr J)
    (hx : x ≫ p = d ≫ evalAt J 1 i) (hw : w ≫ evalAt E 1 i = U.ι ≫ x)
    (hd : w ≫ act p = U.ι ≫ d) :
    ∃ z : T ⟶ Arr E, z ≫ evalAt E 1 i = x ∧ U.ι ≫ z = w ∧ z ≫ act p = d := by
  obtain ⟨z,h,k,l⟩ := hp U x (turn w) (turn d) (by rw [turnEnd,hx]) (by rw [turnEnd,hw])
    (by rw [← turnPost,hd,turnPre])
  refine ⟨back z,by rw [← turnEnd,turned,h],turnInj ?_,turnInj ?_⟩
  · rw [turnPre,turned,k]
  · rw [turnPost,turned,l]

def swap (T : SSet.{u}) : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ (T ⊗ Δ[1]) ⊗ Δ[1] :=
  (α_ _ _ _).hom ≫ (T ◁ (β_ _ _).hom) ≫ (α_ _ _ _).inv

open Subcomplex.unionProd in
lemma bridgeLift (hp : Lift i p) (hab : a ≫ p = b ≫ p) : Lift i (proj p a b) := by
  intro T U z w d hz hw hd
  let A := d ≫ a
  let B := d ≫ b
  let F := swap (U : SSet) ≫ line p a b w
  have u : (SSet.ι₀ ▷ Δ[1]) ≫ F = (U.ι ▷ _) ≫ A := by
    have h := (sides p a b w).1
    rw [← Category.assoc,hd,Category.assoc] at h
    exact h
  have v : (SSet.ι₁ ▷ Δ[1]) ≫ F = (U.ι ▷ _) ≫ B := by
    have h := (sides p a b w).2.1
    rw [← Category.assoc,hd,Category.assoc] at h
    exact h
  obtain ⟨r,r₁,r₂⟩ := join U (back A) (back B) (back F)
    (turnInj (by rw [turnPre,turnPre,turned,turned]; exact u))
    (turnInj (by rw [turnPre,turnPre,turned,turned]; exact v))
  let G := back ((fst T Δ[1] ▷ Δ[1]) ≫ A ≫ p)
  have hG : line p a b z ≫ p = G ≫ evalAt J 1 i := by
    unfold G A
    rw [← turnEnd,turned,(sides p a b z).2.2,← Category.assoc z,hz]
    rfl
  have hr : r ≫ evalAt E 1 i = (U.unionProd ∂Δ[1]).ι ≫ line p a b z := by
    apply (isPushout U ∂Δ[1]).hom_ext
    · rw [← Category.assoc,r₁,ι₁_ι_assoc]
      apply both_ext
      · change back A ≫ evalAt E 1 i = SSet.ι₀ ≫ line p a b z
        rw [← turnEnd,turned,(sides p a b z).1,← Category.assoc z,hz]; rfl
      · change back B ≫ evalAt E 1 i = SSet.ι₁ ≫ line p a b z
        rw [← turnEnd,turned,(sides p a b z).2.1,← Category.assoc z,hz]; rfl
    · rw [← Category.assoc,r₂,ι₂_ι_assoc,← turnEnd,turned,← preLine,← hw,preLine]; rfl
  have hh : r ≫ act p = (U.unionProd ∂Δ[1]).ι ≫ G := by
    apply (isPushout U ∂Δ[1]).hom_ext
    · rw [← Category.assoc,r₁,ι₁_ι_assoc]
      apply both_ext
      · change back A ≫ act p = SSet.ι₀ ≫ G
        apply turnInj
        unfold G
        rw [turnPost,turned,turnPre,turned]; rfl
      · change back B ≫ act p = SSet.ι₁ ≫ G
        apply turnInj
        unfold G B A
        rw [turnPost,turned,turnPre,turned,Category.assoc d,← hab]; rfl
    · rw [← Category.assoc,r₂,ι₂_ι_assoc]
      apply turnInj
      unfold G F A
      rw [turnPost,turned,turnPre,turned,Category.assoc,(sides p a b w).2.2,← Category.assoc w,hd]
      rfl
  obtain ⟨q,hq,kq,wq⟩ := arrowLift p hp _ _ _ _ hG hr hh
  have l := congrArg (Subcomplex.unionProd.ι₁ U ∂Δ[1] ≫ ·) kq
  rw [ι₁_ι_assoc,r₁] at l
  have l₀ : SSet.ι₀ ≫ q = back A := congrArg (ins T 0 ≫ ·) l
  have l₁ : SSet.ι₁ ≫ q = back B := congrArg (ins T 1 ≫ ·) l
  have l₂ := congrArg (ι₂ U ∂Δ[1] ≫ ·) kq
  rw [ι₂_ι_assoc,r₂] at l₂
  obtain ⟨g,hg,kg⟩ := make p a b d (swap T ≫ turn q)
    (by change (SSet.ι₀ ▷ _) ≫ turn q = A; rw [← turnPre,l₀,turned])
    (by change (SSet.ι₁ ▷ _) ≫ turn q = B; rw [← turnPre,l₁,turned])
    (by rw [Category.assoc,← turnPost,wq]; unfold G; rw [turned]; rfl)
  refine ⟨g,bridgeExt p a b ?_ ?_,bridgeExt p a b ?_ ?_,hg⟩
  · rw [Category.assoc,hg,hz]
  · rw [preLine,kg,← hq,← turnEnd]; rfl
  · rw [Category.assoc,hg,hd]
  · rw [preLine,kg]
    change swap (U : SSet) ≫ ((U.ι ▷ Δ[1]) ▷ Δ[1]) ≫ turn q = _
    rw [← turnPre,l₂,turned]; rfl

lemma simplexLift (hp : Lift i p) (hf : Fib p) {n : ℕ} (g : Δ[n] ⟶ J) :
    ∃ d, d ≫ p = g := by
  obtain ⟨H,v,h,k⟩ : ∃ (H : Δ[n] ⟶ Arr J) (v : Vertex J),
      H ≫ evalAt J 1 i = SSet.const v ∧ H ≫ evalAt J 1 i.rev = g := by
    fin_cases i
    · exact contract' n g
    · obtain ⟨H,v,h,k⟩ := contract n g
      exact ⟨H,v,k,h⟩
  let U := (⊥ : (Δ[n] : SSet.{u}).Subcomplex)
  let o : (U : SSet) ⟶ E := { app := fun _ => ↾fun x => False.elim x.property, naturality := by intro m n f; ext x; exact False.elim x.property }
  obtain ⟨a,_,ha⟩ := hf v U o
    (by ext m x; exact False.elim x.property)
  obtain ⟨z,_,_,hz⟩ := hp U a (fst _ _ ≫ U.ι ≫ a) (turn H)
    (by rw [ha,turnEnd,h]) rfl (by ext m x; exact False.elim x.1.property)
  exact ⟨endpoint _ i.rev ≫ z,by rw [Category.assoc,hz,turnEnd,k]⟩

lemma connect (hp : Lift i p) {n : ℕ} (g : Δ[n] ⟶ J) (d : Δ[n] ⟶ E)
    (hd : d ≫ p = g) (a : (∂Δ[n] : SSet) ⟶ E)
    (H : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ E)
    (s : endpoint _ i ≫ H = ∂Δ[n].ι ≫ d) (t : endpoint _ i.rev ≫ H = a)
    (w : H ≫ p = fst _ _ ≫ ∂Δ[n].ι ≫ g) :
    ∃ z, ∂Δ[n].ι ≫ z = a ∧ z ≫ p = g := by
  obtain ⟨z,_,h₁,h₂⟩ := hp ∂Δ[n] d H (fst _ _ ≫ g) hd s w
  exact ⟨endpoint _ i.rev ≫ z,by rw [← t,← h₁]; rfl,by rw [Category.assoc,h₂]; rfl⟩

lemma boundaryForward (n : ℕ) : ∀ {E J : SSet.{u}} (p : E ⟶ J),
    Lift i p → Fib p → HasLiftingProperty ∂Δ[n].ι p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E J p hp hf
    refine ⟨fun {a g} sq => ?_⟩
    obtain ⟨d,hd⟩ := simplexLift p hp hf g
    let b := ∂Δ[n].ι ≫ d
    have h : b ≫ p = a ≫ p := by unfold b; rw [Category.assoc,hd,sq.w]
    have aux (x y : (∂Δ[n] : SSet) ⟶ E) (h : x ≫ p = y ≫ p) :
        ∃ H : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ E, ι₀ ≫ H = x ∧ ι₁ ≫ H = y ∧ H ≫ p = fst _ _ ≫ x ≫ p := by
      obtain ⟨r,hr⟩ : ∃ r, r ≫ proj p x y = 𝟙 _ := by
        apply skeletalLift
        intro k v e he
        have hk := (∂Δ[n] : SSet).dim_lt_of_nonDegenerate v n
        have := ih k hk (proj p x y) (bridgeLift p x y hp h) (bridgeFib p x y hf h)
        let w : CommSq e ∂Δ[k].ι (proj p x y) (SSet.yonedaEquiv.symm v.val ≫ 𝟙 _) := ⟨he⟩
        exact ⟨w.lift,w.fac_left,w.fac_right⟩
      obtain ⟨s,t,w⟩ := sides p x y r
      rw [← Category.assoc,hr,Category.id_comp] at s t
      rw [← Category.assoc r,hr,Category.id_comp] at w
      exact ⟨_,s,t,w⟩
    suffices ∃ z, ∂Δ[n].ι ≫ z = a ∧ z ≫ p = g by
      obtain ⟨z,r,t⟩ := this
      exact ⟨⟨z,r,t⟩⟩
    fin_cases i
    · obtain ⟨H,s,t,w⟩ := aux b a h
      exact connect p hp g d hd a H s t (by rw [w,h,sq.w])
    · obtain ⟨H,s,t,w⟩ := aux a b h.symm
      exact connect p hp g d hd a H t s (by rw [w,sq.w])

lemma trivialOfFib (hp : Lift i p) (hf : Fib p) : Mot.Kan.Trivial p :=
  (MotKan.boundary _).mp fun n => boundaryForward n p hp hf

lemma incomingLift [A.Quasicategory] (x : Vertex A) (f : J ⟶ A) :
    Lift 0 (base (SSet.const x) f) := by
  intro T U z w d hz hw hd
  let P := base (SSet.const x) f
  let Q := leg (SSet.const x) f
  let e := back d
  let v := back w
  have es : e ≫ evalAt _ 1 0 = z ≫ P := by unfold e; rw [← turnEnd,turned,hz]
  have vs : v ≫ evalAt _ 1 0 = U.ι ≫ z := by unfold v; rw [← turnEnd,turned,hw]
  have vp : v ≫ act P = U.ι ≫ e := by
    apply turnInj
    unfold v e
    rw [turnPost,turnPre,turned,turned,hd]
  obtain ⟨r,h,k,l,m⟩ := fillCol U.ι e x f (z ≫ Q) (v ≫ act Q)
    (by rw [src,ev,show e ≫ evalAt _ 1 0 = _ from es]; exact (endsOf z).1)
    (by rw [src,ev,show e ≫ evalAt _ 1 0 = _ from es]; exact (endsOf z).2)
    (by rw [src,ev,show v ≫ evalAt _ 1 0 = _ from vs,Category.assoc])
    (by rw [(arrSides v).1,vp,Category.assoc])
    (by rw [(arrSides v).2,vp,Category.assoc])
  obtain ⟨u,hu,ku⟩ := bundle e r h k
  refine ⟨turn u,?_,?_,?_⟩
  · rw [turnEnd]
    apply over_ext
    · exact (ev u P 0).symm.trans ((congrArg (· ≫ src J) hu).trans es)
    · exact (ev u Q 0).symm.trans ((congrArg (· ≫ src _) ku).trans l)
  · rw [← turnPre,show U.ι ≫ u = v from arrExt (by rw [Category.assoc,hu,vp])
      (by rw [Category.assoc,ku,m])]
    exact turned _
  · rw [← turnPost,hu]; exact turned _


lemma outgoingLift [A.Quasicategory] (x : Vertex A) (f : J ⟶ A) :
    Lift 1 (base f (SSet.const x)) := by
  intro T U z w d hz hw hd
  let P := base f (SSet.const x)
  let Q := leg f (SSet.const x)
  let e := back d
  let v := back w
  have es : e ≫ evalAt _ 1 1 = z ≫ P := by unfold e; rw [← turnEnd,turned,hz]
  have vs : v ≫ evalAt _ 1 1 = U.ι ≫ z := by unfold v; rw [← turnEnd,turned,hw]
  have vp : v ≫ act P = U.ι ≫ e := by
    apply turnInj
    unfold v e
    rw [turnPost,turnPre,turned,turned,hd]
  obtain ⟨r,h,k,l,m⟩ := fillLim U.ι e x f (z ≫ Q) (v ≫ act Q)
    (by rw [tgt,ev,show e ≫ evalAt _ 1 1 = _ from es]; exact (endsOf z).1)
    (by rw [tgt,ev,show e ≫ evalAt _ 1 1 = _ from es]; exact (endsOf z).2)
    (by rw [tgt,ev,show v ≫ evalAt _ 1 1 = _ from vs,Category.assoc])
    (by rw [(arrSides v).1,vp,Category.assoc])
    (by rw [(arrSides v).2,vp,Category.assoc])
  obtain ⟨u,hu,ku⟩ := bundle e r h k
  refine ⟨turn u,?_,?_,?_⟩
  · rw [turnEnd]
    apply over_ext
    · exact (ev u P 1).symm.trans ((congrArg (· ≫ tgt J) hu).trans es)
    · exact (ev u Q 1).symm.trans ((congrArg (· ≫ tgt _) ku).trans l)
  · rw [← turnPre,show U.ι ≫ u = v from arrExt (by rw [Category.assoc,hu,vp])
      (by rw [Category.assoc,ku,m])]
    exact turned _
  · rw [← turnPost,hu]; exact turned _

lemma comp {C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} (h : Lift i f) (k : Lift i g) : Lift i (f ≫ g) := by
  intro T U a w b ha hw hb
  obtain ⟨d,s,t,v⟩ := k U (a ≫ f) (w ≫ f) b (by rw [Category.assoc,ha])
    (by rw [← Category.assoc,hw,Category.assoc]) (by rw [Category.assoc,hb])
  obtain ⟨z,hz,kz,wz⟩ := h U a w d s.symm hw t.symm
  exact ⟨z,hz,kz,by rw [← Category.assoc,wz,v]⟩

lemma pull {f : A ⟶ J} (h : Lift i f) (g : B ⟶ J) : Lift i (second f g) := by
  intro T U a w b ha hw hb
  obtain ⟨z,s,t,v⟩ := h U (a ≫ first f g) (w ≫ first f g) (b ≫ g)
    (by rw [Category.assoc,(fiberProductSquare f g).w,← Category.assoc,ha,Category.assoc])
    (by rw [← Category.assoc,hw,Category.assoc])
    (by rw [Category.assoc,(fiberProductSquare f g).w,← Category.assoc,hb,Category.assoc])
  exact ⟨pairOver z b v,over_ext s ha.symm,over_ext t hb.symm,rfl⟩

section Resolution
variable {f : A ⟶ J} {g : B ⟶ J} (q : A ⟶ B)

abbrev left (f : A ⟶ J) (g : B ⟶ J) := first f g ≫ q
abbrev Res (f : A ⟶ J) (g : B ⟶ J) := Bridge g (left q f g) (second f g)
abbrev down (f : A ⟶ J) (g : B ⟶ J) : Res q f g ⟶ B :=
  proj g (left q f g) (second f g) ≫ second f g
abbrev up (f : A ⟶ J) (g : B ⟶ J) : Res q f g ⟶ A :=
  proj g (left q f g) (second f g) ≫ first f g
abbrev track {T : SSet.{u}} (z : T ⟶ Res q f g) :=
  line g (left q f g) (second f g) z

lemma relations (h : q ≫ g = f) (z : T ⟶ Res q f g) :
    (z ≫ up q f g) ≫ f = (z ≫ down q f g) ≫ g ∧
    ι₀ ≫ track q z = (z ≫ up q f g) ≫ q ∧ ι₁ ≫ track q z = z ≫ down q f g ∧
    track q z ≫ g = fst _ _ ≫ (z ≫ down q f g) ≫ g := by
  have w : left q f g ≫ g = second f g ≫ g := by
    rw [left,Category.assoc,h,(fiberProductSquare f g).w]
  obtain ⟨l,r,m⟩ := sides g (left q f g) (second f g) z
  rw [w] at m
  refine ⟨?_,?_,r,?_⟩
  · rw [up,down,Category.assoc,Category.assoc,Category.assoc,Category.assoc,
      (fiberProductSquare f g).w]
  · rw [up,Category.assoc,Category.assoc]; exact l
  · rw [down,Category.assoc z,Category.assoc]; exact m

lemma resolve (h : q ≫ g = f) (a : T ⟶ A) (b : T ⟶ B) (H : T ⊗ Δ[1] ⟶ B)
    (s : ι₀ ≫ H = a ≫ q) (t : ι₁ ≫ H = b) (w : H ≫ g = fst _ _ ≫ b ≫ g) :
    ∃ z : T ⟶ Res q f g, z ≫ up q f g = a ∧ z ≫ down q f g = b ∧ track q z = H := by
  have e : a ≫ f = b ≫ g := by
    rw [← h,← Category.assoc,← s,Category.assoc,w]; rfl
  let l := pairOver a b e
  have v : l ≫ left q f g ≫ g = b ≫ g := by
    rw [left,Category.assoc,h,← Category.assoc]; exact e
  obtain ⟨z,hz,kz⟩ := make g (left q f g) (second f g) l H s t (by rw [v,w])
  exact ⟨z,by rw [up,← Category.assoc,hz]; rfl,by rw [down,← Category.assoc,hz]; rfl,kz⟩

lemma resExt {z w : T ⟶ Res q f g}
    (s : z ≫ up q f g = w ≫ up q f g) (t : z ≫ down q f g = w ≫ down q f g)
    (l : track q z = track q w) : z = w :=
  bridgeExt _ _ _ (over_ext s t) l

def RelativeTest (f : A ⟶ J) (g : B ⟶ J) : Prop :=
  ∀ (b : Vertex B) (n : ℕ) (a : (∂Δ[n] : SSet) ⟶ A) (H : (∂Δ[n] : SSet) ⊗ Δ[1] ⟶ B),
    a ≫ f = SSet.const (g.app _ b) → ι₀ ≫ H = a ≫ q → ι₁ ≫ H = SSet.const b →
    H ≫ g = SSet.const (g.app _ b) →
      ∃ (d : Δ[n] ⟶ A) (K : Δ[n] ⊗ Δ[1] ⟶ B),
        ∂Δ[n].ι ≫ d = a ∧ ι₀ ≫ K = d ≫ q ∧ ι₁ ≫ K = SSet.const b ∧
        K ≫ g = SSet.const (g.app _ b) ∧ (∂Δ[n].ι ▷ _) ≫ K = H

lemma downTrivial (h : q ≫ g = f) (hf : Lift i f) (hg : Lift i g) (ht : RelativeTest q f g) :
    Mot.Kan.Trivial (down q f g) := by
  apply trivialOfFib
  · refine comp (f := proj g (left q f g) (second f g)) ?_ (pull hf g)
    refine bridgeLift _ _ _ hg ?_
    rw [left,Category.assoc,h,(fiberProductSquare f g).w]
  rw [fib_iff,fiberTest]
  intro b n z hz
  obtain ⟨r,s,t,w⟩ := relations q h z
  rw [hz,SSet.const_comp] at r
  rw [hz] at t
  rw [hz,SSet.const_comp,comp_const] at w
  obtain ⟨d,K,u,v,k,l,m⟩ := ht b n _ _ r s t w
  obtain ⟨y,hy,ky,wy⟩ := resolve q h d _ K v k (by rw [l,SSet.const_comp,comp_const])
  refine ⟨y,resExt q ?_ ?_ ?_,ky⟩
  · rw [Category.assoc,hy,u]
  · rw [Category.assoc,ky,hz,comp_const]
  · unfold track at wy ⊢
    rw [preLine,wy,m]

lemma weakOfTest (h : q ≫ g = f) (hf : Lift i f) (hg : Lift i g) (ht : RelativeTest q f g) :
    Mot.WeakEquivalence q := by
  have hd := downTrivial q h hf hg ht
  have : HasLiftingProperty (Limits.initial.to B) (down q f g) :=
    hd _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (Limits.initial.to _) (Limits.initial.to B) (down q f g) (𝟙 B) := ⟨by simp⟩
  let r := sq.lift ≫ up q f g
  obtain ⟨_,s,t,_⟩ := relations q h sq.lift
  rw [sq.fac_right] at t
  apply (Tests.weak _).mp
  apply Tests.ofInverse q r _ (.rel _ _ ⟨_,s,t⟩)
  obtain ⟨i,hi,ki,_⟩ := resolve q h (𝟙 A) q (fst _ _ ≫ q) rfl rfl rfl
  have := MotMappingCopowers.rimMono A
  have : HasLiftingProperty (A ◁ ∂Δ[1].ι) (down q f g) :=
    hd _ (MorphismProperty.monomorphisms.infer_property _)
  let u : CommSq (both (q ≫ sq.lift) i) (A ◁ ∂Δ[1].ι) (down q f g) (fst _ _ ≫ q) :=
    ⟨by
      apply both_ext
      · change (q ≫ sq.lift) ≫ down q f g = q
        rw [Category.assoc,sq.fac_right,Category.comp_id]
      · exact ki⟩
  refine .rel _ _ ⟨u.lift ≫ up q f g,?_,?_⟩
  · have e : ι₀ ≫ u.lift = q ≫ sq.lift := congrArg (ins A 0 ≫ ·) u.fac_left
    rw [← Category.assoc,e,Category.assoc]
  · have e : ι₁ ≫ u.lift = i := congrArg (ins A 1 ≫ ·) u.fac_left
    rw [← Category.assoc,e,hi]

end Resolution
end Forward

namespace Sections
open Mot.MappingUniversal Comparison MotMappingPointwise.Border
variable {J T U : SSet.{u}}
abbrev Out {C J : SSet.{u}} (x : Vertex C) (f : J ⟶ C) := paths f (SSet.const x)
variable {C D : SSet.{u}} (x : Vertex C) (f : J ⟶ C) (j : Vertex J)

abbrev over : Out x f ⟶ J := base f (SSet.const x)
abbrev arrow : Out x f ⟶ Arr C := leg f (SSet.const x)
def incl : mappingSpace (f.app _ j) x ⟶ Out x f :=
  pack (SSet.const j) (forgetEndpoints _ _)
    (by rw [SSet.const_comp]; exact (Mot.MappingUniversal.mem (𝟙 _)).1)
    (by rw [comp_const]; exact (Mot.MappingUniversal.mem (𝟙 _)).2)

lemma inclOver : incl x f j ≫ over x f = SSet.const j := rfl
lemma inclArrow : incl x f j ≫ arrow x f = forgetEndpoints _ _ := rfl

lemma inclInj {a b : T ⟶ mappingSpace (f.app _ j) x}
    (e : a ≫ incl x f j = b ≫ incl x f j) : a = b :=
  mapExt (congrArg (· ≫ arrow x f) e)

lemma liftFiber (a : T ⟶ Out x f) (ha : a ≫ over x f = SSet.const j) :
    ∃ d, d ≫ incl x f j = a := by
  obtain ⟨s,t⟩ := endsOf a
  rw [comp_const] at t
  change (a ≫ arrow x f) ≫ src C = (a ≫ over x f) ≫ f at s
  rw [ha,SSet.const_comp] at s
  refine ⟨restrictTo _ s t,over_ext ?_ rfl⟩
  change restrictTo _ s t ≫ SSet.const j = a ≫ over x f
  rw [ha,comp_const]

variable (y : Vertex D) (g : J ⟶ D)

lemma fiberTestOfWeak [C.Quasicategory] [D.Quasicategory]
    (q : Out x f ⟶ Out y g)
    (h : ∀ j : Vertex J, ∃ e : mappingSpace (f.app _ j) x ⟶ mappingSpace (g.app _ j) y,
      incl x f j ≫ q = e ≫ incl y g j ∧ Mot.WeakEquivalence e) :
    Forward.RelativeTest q (over x f) (over y g) := by
  intro b n a H ha hs ht hw
  let j := (over y g).app (Opposite.op ⦋0⦌) b
  obtain ⟨e,he,we⟩ := h j
  obtain ⟨u,hu⟩ := liftFiber x f j a ha
  obtain ⟨v,hv⟩ := liftFiber y g j H hw
  obtain ⟨d,hd⟩ := liftFiber y g j (SSet.const (X := Δ[n]) b) (SSet.const_comp _ _)
  have := mappingKan (f.app _ j) x
  have := mappingKan (g.app _ j) y
  obtain ⟨z,K,k,l,r,t⟩ := (MotKan.homotopyTest e).mpr we n u d v
    (inclInj y g j (by rw [Category.assoc,hv,hs,Category.assoc,← he,← Category.assoc,hu]))
    (inclInj y g j (by rw [Category.assoc,hv,ht,Category.assoc,hd,comp_const]))
  refine ⟨z ≫ incl x f j,K ≫ incl y g j,?_,?_,?_,?_,?_⟩
  · rw [← Category.assoc,k,hu]
  · rw [← Category.assoc,l,Category.assoc,← he,Category.assoc]
  · rw [← Category.assoc,r,hd]
  · rw [Category.assoc,inclOver,comp_const]
  · rw [← Category.assoc,t,hv]

abbrev Maps {C J : SSet.{u}} (x : Vertex C) (f : J ⟶ C) :=
  mappingSpace (Named f) ((diagonal J C).app _ x)

lemma namedEq (T : SSet.{u}) :
    uncurry (SSet.const (X := T) (Named f)) = fst J T ≫ f := by
  rw [constName,name,uncurry_natural_left,uncurry_curry]; rfl

def unroll (a : T ⟶ Maps x f) : J ⊗ T ⟶ Out x f :=
  pack (fst J T) (MotMappingPointwise.Border.swap (a ≫ forgetEndpoints _ _))
    (by rw [src,swapEnd,(Mot.MappingUniversal.mem a).1,namedEq])
    (by rw [tgt,swapEnd,(Mot.MappingUniversal.mem a).2,comp_const]; exact frozenEq J T x)

lemma unrollOver (a : T ⟶ Maps x f) : unroll x f a ≫ over x f = fst _ _ := rfl

lemma unrollArrow (a : T ⟶ Maps x f) :
    unroll x f a ≫ arrow x f = MotMappingPointwise.Border.swap (a ≫ forgetEndpoints _ _) := rfl

lemma unrollPre (a : T ⟶ Maps x f) (p : U ⟶ T) :
    unroll x f (p ≫ a) = (J ◁ p) ≫ unroll x f a := by
  refine over_ext rfl ?_
  change _ ≫ arrow x f = _ ≫ arrow x f
  rw [unrollArrow,Category.assoc,swapLeft,Category.assoc,unrollArrow]

lemma unrollInj {a b : T ⟶ Maps x f} (h : unroll x f a = unroll x f b) : a = b :=
  mapExt (swapInj (congrArg (· ≫ arrow x f) h))

lemma roll (a : J ⊗ T ⟶ Out x f) (ha : a ≫ over x f = fst _ _) :
    ∃ d, unroll x f d = a := by
  obtain ⟨e,he⟩ := swapSurj (a ≫ arrow x f)
  obtain ⟨s,t⟩ := endsOf a
  change (a ≫ arrow x f) ≫ src C = (a ≫ over x f) ≫ f at s
  rw [ha] at s
  rw [comp_const] at t
  have u : e ≫ src _ = SSet.const (Named f) := by
    apply uncurry_injective
    rw [src,← swapEnd,he,namedEq]; exact s
  have v : e ≫ tgt _ = SSet.const ((diagonal J C).app _ x) := by
    apply uncurry_injective
    rw [tgt,← swapEnd,he,show uncurry (SSet.const (X := T) ((diagonal J C).app _ x)) =
      SSet.const x from frozenEq J T x]; exact t
  exact ⟨restrictTo _ u v,over_ext ha.symm he⟩

/- Lift the entire parameterized homotopy against the resolution over J.
The boundary inclusion here is the product with J, so the resulting
sections retain every coherence of the original transformations. -/
lemma sectionWeak [C.Quasicategory] [D.Quasicategory]
    (q : Out x f ⟶ Out y g) (h : q ≫ over y g = over x f)
    (ht : Forward.RelativeTest q (over x f) (over y g))
    (e : Maps x f ⟶ Maps y g)
    (he : ∀ {T : SSet.{u}} (a : T ⟶ Maps x f),
      unroll y g (a ≫ e) = unroll x f a ≫ q) : Mot.WeakEquivalence e := by
  have := (MotMapping.exponentials.2 J C)
  have := (MotMapping.exponentials.2 J D)
  have : (Maps x f).KanComplex := mappingKan _ _
  have : (Maps y g).KanComplex := mappingKan _ _
  apply (MotKan.homotopyTest e).mp
  intro n a b H s t
  let i := J ◁ ∂Δ[n].ι
  have : Mono i := by
    constructor; intro Z a b e
    apply NatTrans.ext; funext m; ext u
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app e m) u
    have hl := congrArg Prod.fst k
    have hr := congrArg Prod.snd k
    exact Prod.ext hl (Subtype.ext hr)
  let K := (α_ J _ _).hom ≫ unroll y g H
  have l : ι₀ ≫ K = unroll x f a ≫ q := by rw [← he,← s,unrollPre]; rfl
  have r : ι₁ ≫ K = i ≫ unroll y g b := by rw [← unrollPre y g b,← t,unrollPre]; rfl
  obtain ⟨z,u,v,w⟩ := Forward.resolve q h (unroll x f a) (i ≫ unroll y g b) K l r
    (by rw [Category.assoc i,unrollOver]; unfold K; rw [Category.assoc,unrollOver]; rfl)
  have hd := Forward.downTrivial q h (Forward.outgoingLift x f) (Forward.outgoingLift y g) ht
  have : HasLiftingProperty i (Forward.down q (over x f) (over y g)) :=
    hd _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq z i (Forward.down q (over x f) (over y g)) (unroll y g b) := ⟨v⟩
  obtain ⟨p,m,o,k⟩ := Forward.relations q h sq.lift
  rw [sq.fac_right,unrollOver] at p k
  rw [sq.fac_right] at o
  obtain ⟨d,hd⟩ := roll x f _ p
  obtain ⟨L,hL⟩ := roll y g ((α_ _ _ _).inv ≫ Forward.track q sq.lift)
    (by rw [Category.assoc,k]; rfl)
  refine ⟨d,L,unrollInj x f ?_,unrollInj y g ?_,unrollInj y g ?_,unrollInj y g ?_⟩
  · rw [unrollPre,hd,← Category.assoc,sq.fac_left,u]
  · rw [unrollPre,hL,he,hd,← m]; rfl
  · rw [unrollPre,hL]; exact o
  · rw [unrollPre,hL]
    have hK : Forward.track q (i ≫ sq.lift) = K := by rw [sq.fac_left,w]
    unfold Forward.track at hK
    rw [Forward.preLine] at hK
    have hk' := congrArg ((α_ J _ _).inv ≫ ·) hK
    unfold K at hk'
    rw [Iso.inv_hom_id_assoc] at hk'
    exact hk'

open MotMappingPointwise
def FF (R : C ⟶ D) : Prop :=
  ∀ a b : Vertex C, ∃ e : mappingSpace a b ⟶ mappingSpace (R.app _ a) (R.app _ b),
    e ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act R ∧ Mot.WeakEquivalence e

lemma fully [C.Quasicategory] [D.Quasicategory] (R : C ⟶ D) (hR : FF R) :
    ∃ e : Maps x f ⟶ Maps (R.app _ x) (f ≫ R),
      e ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act ((ihom J).map R) ∧
      Mot.WeakEquivalence e := by
  let q : Out x f ⟶ Out (R.app _ x) (f ≫ R) :=
    mapPaths (𝟙 J) R (by rw [Category.id_comp]) (by rw [comp_const,SSet.const_comp])
  have ho : q ≫ over _ _ = over x f := rfl
  have ha : q ≫ arrow _ _ = arrow x f ≫ act R := rfl
  have ht : Forward.RelativeTest q (over x f) (over _ _) := by
    apply fiberTestOfWeak
    intro j
    obtain ⟨e,k,w⟩ := hR (f.app _ j) x
    refine ⟨e,over_ext ?_ ?_,w⟩
    · change _ ≫ over _ _ = _ ≫ over _ _
      rw [Category.assoc,ho,inclOver,Category.assoc,inclOver,comp_const]
    · change _ ≫ arrow _ _ = _ ≫ arrow _ _
      rw [Category.assoc,ha,← Category.assoc,inclArrow,Category.assoc,inclArrow]; exact k.symm
  let e : Maps x f ⟶ Maps (R.app _ x) (f ≫ R) :=
    mapPaths (𝟙 _) ((ihom J).map R)
      (by rw [Category.id_comp]; apply uncurry_injective; rw [uncurry_natural_right,namedEq,namedEq,Category.assoc])
      (by rw [comp_const,← SSet.const_comp x,Category.assoc,← diagNat,← Category.assoc,
            SSet.const_comp,SSet.const_comp])
  refine ⟨e,rfl,sectionWeak _ _ _ _ q ho ht e ?_⟩
  intro T a
  refine over_ext ?_ ?_
  · change _ ≫ over _ _ = _ ≫ over _ _
    rw [unrollOver,Category.assoc,ho,unrollOver]
  · change _ ≫ arrow _ _ = _ ≫ arrow _ _
    rw [unrollArrow,Category.assoc,show e ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act ((ihom J).map R) from
      (rfl : e ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act ((ihom J).map R)),
      ← Category.assoc,swapRight,Category.assoc,ha,← Category.assoc,unrollArrow]

end Sections
namespace Sections
open Mot.MappingUniversal Comparison MotMappingPointwise.Border
variable {C J T : SSet.{u}} {x : Vertex C} {f g : J ⟶ C}

def PreEquiv (a b z : Vertex C) (s : Vertex (Arr C)) : Prop :=
  ∃ (e : mappingSpace b z ⟶ mappingSpace a z) (h : mappingSpace b z ⟶ Tri C),
    Mot.WeakEquivalence e ∧ h ≫ edgeRestriction _ 2 = SSet.const s ∧
    h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ∧
    h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _

def swapTri (e : T ⟶ Tri (Mapping J C)) : J ⊗ T ⟶ Tri C :=
  curry ((α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫ uncurry (uncurry e))

lemma swapTriSurj (d : J ⊗ T ⟶ Tri C) : ∃ e, swapTri e = d := by
  refine ⟨curry (curry ((α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫ uncurry d)),?_⟩
  rw [swapTri,uncurry_curry,uncurry_curry]
  change curry ((𝟙 _) ≫ uncurry d) = _
  rw [Category.id_comp,curry_uncurry]

lemma swapFace (e : T ⟶ Tri (Mapping J C)) (i : Fin 3) :
    MotMappingPointwise.Border.swap (e ≫ edgeRestriction _ i) = swapTri e ≫ edgeRestriction _ i := by
  apply uncurry_injective
  rw [MotMappingPointwise.Border.swap,uncurry_curry,edgeRestriction,uncurry_pre_app,
    uncurry_natural_left,edgeRestriction,uncurry_pre_app,swapTri,uncurry_curry]
  rfl

lemma pre [C.Quasicategory] (s : J ⟶ Arr C)
    (hs : s ≫ src C = f) (ht : s ≫ tgt C = g)
    (hw : ∀ j : Vertex J, PreEquiv (f.app _ j) (g.app _ j) x (s.app _ j))
    (v : Vertex (Arr (Mapping J C)))
    (hv : ∀ T : SSet.{u}, MotMappingPointwise.Border.swap (SSet.const (X := T) v) = fst _ _ ≫ s) :
    PreEquiv (Named f) (Named g) ((diagonal J C).app _ x) v := by
  have h := endsOf (𝟙 (Out x g))
  simp only [Category.id_comp,comp_const] at h
  obtain ⟨u,l,r⟩ := Comparison.compose (over x g ≫ s) (arrow x g)
    (by rw [Category.assoc,ht]; exact h.1.symm)
  let q : Out x g ⟶ Out x f := pack (over x g) (u ≫ edgeRestriction _ 1)
    (by rw [(faceEnds u).1,l,Category.assoc,hs])
    (by rw [(faceEnds u).2.1,r,comp_const]; exact h.2)
  have ho : q ≫ over x f = over x g := rfl
  have ha : u ≫ edgeRestriction _ 1 = q ≫ arrow x f := rfl
  have ht' : Forward.RelativeTest q (over x g) (over x f) := by
    apply fiberTestOfWeak
    intro j
    obtain ⟨e,b,we,b₂,b₀,b₁⟩ := hw j
    let i := incl x g j
    obtain ⟨d,hd⟩ := liftFiber x f j (i ≫ q) (by rw [Category.assoc,ho]; rfl)
    refine ⟨d,hd.symm,?_⟩
    have a₂ : (i ≫ u) ≫ edgeRestriction _ 2 = SSet.const (s.app _ j) := by
      rw [Category.assoc,l,← Category.assoc,show i ≫ over x g = SSet.const j from rfl,SSet.const_comp]
    have hrel : MotMappingCopowers.Rel d e := by
      apply MotMappingCopowers.compareTriangles (i ≫ u) b _ b₁ _
        (fst _ _ ≫ SSet.const (s.app _ j))
      · rw [a₂]; rfl
      · rw [b₂]; rfl
      · rw [Category.assoc,← SSet.const_comp j s,Category.assoc,hs,SSet.const_comp,comp_const]
      · rw [← Category.assoc (i ≫ u),← (faceEnds (i ≫ u)).2.2,a₂,Category.assoc]
      · rw [Category.assoc,ha,← Category.assoc,← hd]; rfl
      · rw [Category.assoc,r,b₀]; rfl
    apply (Tests.weak d).mp
    intro V hV
    rw [Tests.pull_rel hrel]
    exact (Tests.weak e).mpr we V
  let z := unroll x g (𝟙 _)
  obtain ⟨e,ke⟩ := roll x f (z ≫ q) (by rw [Category.assoc,ho]; rfl)
  obtain ⟨b,kb⟩ := swapTriSurj (z ≫ u)
  refine ⟨e,b,sectionWeak _ _ _ _ q ho ht' e ?_,swapInj ?_,swapInj ?_,swapInj ?_⟩
  · intro T a
    rw [unrollPre,ke,← Category.assoc]
    unfold z
    rw [← unrollPre,Category.comp_id]
  · rw [swapFace,kb,Category.assoc,l,← Category.assoc,hv]; rfl
  · rw [swapFace,kb,Category.assoc,r]
    unfold z
    rw [unrollArrow,Category.id_comp]
  · rw [swapFace,kb,Category.assoc,ha,← Category.assoc,← ke,unrollArrow]
end Sections
namespace Reflect
open Mot.MappingUniversal Comparison MotMappingPointwise Tests
variable {C D J T : SSet.{u}}

lemma paste [C.Quasicategory] (a b d : T ⟶ Tri C)
    (s : a ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 0)
    (k : a ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 0)
    (l : b ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 2) :
    ∃ z : T ⟶ Tri C, z ≫ edgeRestriction C 0 = a ≫ edgeRestriction C 0 ∧
      z ≫ edgeRestriction C 1 = b ≫ edgeRestriction C 1 ∧
      z ≫ edgeRestriction C 2 = d ≫ edgeRestriction C 1 := by
  let X := Mapping T C
  have : InnerFibration (toUnit X) := (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  let e := (Pointwise.flip T C 2).symm
  obtain ⟨v,h₀,h₂,h₃,_⟩ := lift31 (toUnit X) PUnit.unit (e a) (e b) (e d)
    (by unfold e; rw [face_flip,face_flip,s])
    (by unfold e; rw [face_flip,face_flip,k])
    (by unfold e; rw [face_flip,face_flip,l]) rfl rfl rfl
  refine ⟨Pointwise.flip T C 2 (X.δ 1 v),?_,?_,?_⟩
  all_goals
    apply (Pointwise.flip T C 1).symm.injective
    rw [← face_flip,← face_flip,Equiv.symm_apply_apply]
  · exact (δ_comp_δ_apply (i := 0) (j := 0) (by decide) v).trans (congrArg (X.δ 0) h₀)
  · exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) v).symm.trans (congrArg (X.δ 1) h₂)
  · exact (δ_comp_δ_apply (i := 1) (j := 2) (by decide) v).symm.trans (congrArg (X.δ 1) h₃)

lemma facePost (a : T ⟶ Tri C) (F : C ⟶ D) (i : Fin 3) :
    (a ≫ (ihom Δ[2]).map F) ≫ edgeRestriction D i =
      (a ≫ edgeRestriction C i) ≫ act F := by
  rw [Category.assoc,Category.assoc,edgeRestriction,edgeRestriction,act]
  exact congrArg (a ≫ ·) ((MonoidalClosed.pre (stdSimplex.map (SimplexCategory.δ i))).naturality F)
open Sections
abbrev ConeArrow (J C : SSet.{u}) := Arr (Mapping J C)

def Best (f : J ⟶ C) (x y : Vertex C) (a : Vertex (ConeArrow J C)) : Prop :=
  ∃ (e : mappingSpace x y ⟶ Maps y f) (b : mappingSpace x y ⟶ Tri (Mapping J C)),
    Mot.WeakEquivalence e ∧ b ≫ edgeRestriction _ 2 = SSet.const a ∧
    b ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act (diagonal J C) ∧
    b ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _

lemma bestIff [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cocones f)) :
    IsColimit f c ↔ ∀ y, Best f (apex f c) y c.val.2 :=
  MotMappingExistence.isColimit_iff f c

lemma barS (f : J ⟶ C) (c : Vertex (cocones f)) (T : SSet.{u}) :
    SSet.const (X := T) c.val.2 ≫ src _ = SSet.const (Named f) := by
  have h := (barEnds c T).1
  refine h.trans ?_
  change SSet.const (X := T) (apex f c) ≫ fixedDiagram f = _
  rw [show fixedDiagram f = SSet.const (Named f) from (constName _ f).symm,comp_const]

lemma barT (f : J ⟶ C) (c : Vertex (cocones f)) (T : SSet.{u}) :
    SSet.const (X := T) c.val.2 ≫ tgt _ = SSet.const ((diagonal J C).app _ (apex f c)) := by
  have h := (barEnds c T).2
  rw [SSet.const_comp (g := diagonal J C)] at h
  exact h

lemma solve [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cocones f)) (y : Vertex C) :
    ∃ (e : mappingSpace (apex f c) y ⟶ Maps y f)
      (b : mappingSpace (apex f c) y ⟶ Tri (Mapping J C)),
      b ≫ edgeRestriction _ 2 = SSet.const c.val.2 ∧
      b ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act (diagonal J C) ∧
      b ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _ := by
  let a := forgetEndpoints (apex f c) y
  have h := Mot.MappingUniversal.mem (𝟙 (mappingSpace (apex f c) y))
  simp only [Category.id_comp] at h
  obtain ⟨b,s,t⟩ := Comparison.compose (SSet.const c.val.2) (a ≫ act (diagonal J C))
    (by rw [barT,src,ev,show a ≫ evalAt _ 1 0 = _ from h.1,SSet.const_comp])
  refine ⟨restrictTo (b ≫ edgeRestriction _ 1) ?_ ?_,b,s,t,rfl⟩
  · rw [(faceEnds b).1,s,barS]
  · rw [(faceEnds b).2.1,t,tgt,ev,show a ≫ evalAt _ 1 1 = _ from h.2,SSet.const_comp]

lemma weakRelated {A B : SSet.{u}} {a b : A ⟶ B}
    (h : MotMappingCopowers.Rel a b) (w : Mot.WeakEquivalence b) : Mot.WeakEquivalence a := by
  apply (Tests.weak _).mp
  intro T hT
  rw [pull_rel h]
  exact (Tests.weak _).mpr w T

lemma same [C.Quasicategory] {x y : Vertex C} {a b : T ⟶ mappingSpace x y}
    (u v : T ⟶ Tri C) (d : u ≫ edgeRestriction C 1 = a ≫ forgetEndpoints _ _)
    (e : v ≫ edgeRestriction C 1 = b ≫ forgetEndpoints _ _)
    (r : u ≫ edgeRestriction C 0 = v ≫ edgeRestriction C 0)
    (l : u ≫ edgeRestriction C 2 = v ≫ edgeRestriction C 2) :
    MotMappingCopowers.Rel a b := by
  apply MotMappingCopowers.compareTriangles u v d e r (fst _ _ ≫ u ≫ edgeRestriction C 2)
    rfl l
  · rw [Category.assoc,← (faceEnds u).1,d,(Mot.MappingUniversal.mem a).1,comp_const]
  · rw [Category.assoc,(faceEnds u).2.2,Category.assoc]

lemma descend [C.Quasicategory] [D.Quasicategory] (R : C ⟶ D) (hr : FF R)
    (f : J ⟶ C) (c : Vertex (cocones f)) (y : Vertex C)
    (h : Best (f ≫ R) (R.app _ (apex f c)) (R.app _ y)
      ((act ((ihom J).map R)).app _ c.val.2)) :
    Best f (apex f c) y c.val.2 := by
  obtain ⟨e,b,l,r,k⟩ := solve f c y
  obtain ⟨p,hp,wp⟩ := hr (apex f c) y
  obtain ⟨q,hq,wq⟩ := fully y f R hr
  obtain ⟨d,t,wd,s,u,v⟩ := h
  refine ⟨e,b,?_,l,r,k⟩
  rw [← weak,← cancelRight e q ((weak _).mpr wq),weak]
  apply weakRelated (b := p ≫ d) _ ((weak _).mp ((cancelLeft _ _ ((weak _).mpr wp)).mpr
    ((weak _).mpr wd)))
  apply same (b ≫ (ihom Δ[2]).map ((ihom J).map R)) (p ≫ t)
  · rw [facePost,k,Category.assoc,Category.assoc,hq]
  · rw [Category.assoc,v,Category.assoc]
  · rw [facePost,r,Category.assoc p,u,← Category.assoc p,hp,Category.assoc,Category.assoc,
      act,act,act,act,← Functor.map_comp,← Functor.map_comp,diagNat]
  · rw [facePost,l,SSet.const_comp,Category.assoc,s,comp_const]
end Reflect
namespace Reflect
open Mot.MappingUniversal Comparison MotMappingPointwise Tests Sections
variable {C D J T : SSet.{u}}

lemma constPt {A : SSet.{u}} (a : pt ⟶ A) :
    a = SSet.const (a.app (Opposite.op ⦋0⦌) PUnit.unit) := by
  rw [← SSet.const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]

lemma push [C.Quasicategory] {f : J ⟶ C} {x y z : Vertex C}
    {a b : Vertex (ConeArrow J C)} {s : Vertex (Arr C)}
    (ha : Best f x z a) (hw : PreEquiv x y z s)
    (d : pt ⟶ Tri (Mapping J C))
    (d₂ : d ≫ edgeRestriction _ 2 = SSet.const a)
    (d₀ : d ≫ edgeRestriction _ 0 = SSet.const s ≫ act (diagonal J C))
    (d₁ : d ≫ edgeRestriction _ 1 = SSet.const b) : Best f y z b := by
  obtain ⟨p,u,wp,l,r,k⟩ := ha
  obtain ⟨q,v,wq,i,j,m⟩ := hw
  obtain ⟨t,t₀,t₁,t₂⟩ := paste (v ≫ (ihom Δ[2]).map (diagonal J C)) (q ≫ u)
    (toUnit _ ≫ d)
    (by rw [facePost,m,Category.assoc,Category.assoc q,r])
    (by rw [facePost,i,Category.assoc,d₀,← Category.assoc,comp_const])
    (by rw [Category.assoc,l,comp_const,Category.assoc,d₂,comp_const])
  refine ⟨q ≫ p,t,?_,?_,?_,?_⟩
  · rw [← weak,cancelLeft _ _ ((weak _).mpr wq),weak]; exact wp
  · rw [t₂,Category.assoc,d₁,comp_const]
  · rw [t₀,facePost,j]
  · rw [t₁,Category.assoc,k,Category.assoc]

lemma pullBest [C.Quasicategory] {f g : J ⟶ C} (c : Vertex (cocones g))
    {z : Vertex C} {b s : Vertex (ConeArrow J C)}
    (hb : Best f (apex g c) z b)
    (hw : PreEquiv (Named f) (Named g) ((diagonal J C).app _ z) s)
    (d : pt ⟶ Tri (Mapping J C))
    (d₂ : d ≫ edgeRestriction _ 2 = SSet.const s)
    (d₀ : d ≫ edgeRestriction _ 0 = SSet.const c.val.2)
    (d₁ : d ≫ edgeRestriction _ 1 = SSet.const b) : Best g (apex g c) z c.val.2 := by
  obtain ⟨p,u,wp,l,r,k⟩ := hb
  obtain ⟨q,v,wq,i,j,m⟩ := hw
  obtain ⟨e,a,a₂,a₀,a₁⟩ := solve g c z
  obtain ⟨t,t₀,t₁,t₂⟩ := paste a (e ≫ v) (toUnit _ ≫ d)
    (by rw [a₁,Category.assoc,j])
    (by rw [a₂,Category.assoc,d₀,comp_const])
    (by rw [Category.assoc,i,comp_const,Category.assoc,d₂,comp_const])
  refine ⟨e,a,?_,a₂,a₀,a₁⟩
  rw [← weak,← cancelRight e q ((weak _).mpr wq),weak]
  apply weakRelated _ wp
  apply same t u _ k
  · rw [t₀,a₀,r]
  · rw [t₂,Category.assoc,d₁,comp_const,l]
  · rw [t₁,Category.assoc,m,Category.assoc]

open MotMappingPointwise.Border in
lemma extendUnit {L : C ⟶ C} (η : C ⟶ Arr C) (hs : η ≫ src C = 𝟙 _) (ht : η ≫ tgt C = L)
    (f : J ⟶ C) :
    ∃ E : Mapping J C ⟶ ConeArrow J C,
      E ≫ src _ = 𝟙 _ ∧ E ≫ tgt _ = (ihom J).map L ∧
      diagonal J C ≫ E = η ≫ act (diagonal J C) ∧
      ∀ T : SSet.{u}, Border.swap (SSet.const (X := T) (E.app _ (Named f))) = fst _ _ ≫ f ≫ η := by
  obtain ⟨E,h⟩ := swapSurj (uncurry (𝟙 (Mapping J C)) ≫ η)
  refine ⟨E,uncurry_injective ?_,uncurry_injective ?_,swapInj ?_,?_⟩
  · rw [src,← swapEnd,h,Category.assoc,hs,Category.comp_id]
  · rw [tgt,← swapEnd,h,Category.assoc,ht]
    simpa only [Category.id_comp] using
      (uncurry_natural_right (𝟙 (Mapping J C)) L).symm
  · rw [swapLeft,h,← Category.assoc,← uncurry_natural_left,Category.comp_id,diagonal,uncurry_curry]
    apply uncurry_injective
    rw [Border.swap,uncurry_curry,act,uncurry_natural_right,uncurry_natural_left,
      uncurry_natural_left,uncurry_curry]
    rfl
  · intro T
    rw [← SSet.const_comp,swapLeft,h,← Category.assoc,← uncurry_natural_left,Category.comp_id,
      namedEq,Category.assoc]
end Reflect
namespace Reflect
open Mot.MappingUniversal Comparison MotMappingPointwise Tests Sections
variable {C D J : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  (L : C ⟶ D) (R : D ⟶ C) (hr : FF R) (η : C ⟶ Arr C)
  (hs : η ≫ src C = 𝟙 _) (ht : η ≫ tgt C = L ≫ R)
  (hw : ∀ (x : Vertex C) (y : Vertex D), PreEquiv x ((L ≫ R).app _ x) (R.app _ y) (η.app _ x))

include hr hs ht hw in
/- The two triangles of the naturality square have the same diagonal.
Use the apex comparison on one and the section comparison on the other. -/
lemma leftColimit (f : J ⟶ C) (c : Vertex (cocones f)) (hc : IsColimit f c) :
    IsColimit (f ≫ L) ((mapCocone f L).app _ c) := by
  obtain ⟨E,es,et,ed,ev'⟩ := extendUnit η hs ht f
  let a := SSet.const (X := pt) c.val.2
  let w := a ≫ act E
  let b := Square.tri w 1 ≫ edgeRestriction _ 1
  let d := (mapCocone f L).app (Opposite.op ⦋0⦌) c
  let e := (mapCocone (f ≫ L) R).app (Opposite.op ⦋0⦌) d
  apply (bestIff _ _).mpr
  intro y
  apply descend R hr (f ≫ L) d y
  change Best ((f ≫ L) ≫ R) (apex _ e) (R.app _ y) e.val.2
  have hpre := Sections.pre (x := R.app _ y) (f := f) (g := (f ≫ L) ≫ R)
    (f ≫ η) (by rw [Category.assoc,hs,Category.comp_id])
    (by rw [Category.assoc,ht,Category.assoc]) (fun j => hw (f.app _ j) y) _ ev'
  apply pullBest e (b := b.app _ PUnit.unit) _ hpre (Square.tri w 0)
  · rw [Square.bottom]
    unfold w a
    rw [src,ev,show SSet.const (X := pt) c.val.2 ≫ evalAt _ 1 0 = _ from barS f c pt,
      SSet.const_comp]
  · rw [Square.right]
    unfold w a
    rw [Category.assoc,act,act,← Functor.map_comp,et,Functor.map_comp,Functor.map_comp,
      ← Category.assoc,SSet.const_comp,SSet.const_comp]
    rfl
  · rw [Square.seam]; exact constPt b
  · apply push ((bestIff f c).mp hc (R.app _ y)) (hw (apex f c) y) (Square.tri w 1)
    · rw [Square.left]
      unfold w a
      rw [Category.assoc,act,act,← Functor.map_comp,es,CategoryTheory.Functor.map_id,Category.comp_id]
    · rw [Square.top]
      unfold w a
      rw [tgt,ev,show SSet.const (X := pt) c.val.2 ≫ evalAt _ 1 1 = _ from barT f c pt,
        ← SSet.const_comp (apex f c),Category.assoc,ed,← Category.assoc,SSet.const_comp]
    · exact constPt b
end Reflect
namespace Reflect
section Edges
variable {C J : SSet.{u}} {x y : Vertex C}
open SSet.HomotopyCategory
def simplex {n : ℕ} (a : Vertex (Mapping Δ[n] C)) : C _⦋n⦌ :=
  SSet.yonedaEquiv ((ρ_ _).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) a))

lemma simplexEnd (a : Vertex (Mapping Δ[1] C)) (i : Fin 2) :
    C.δ i (simplex a) = (evalAt C 1 i.rev).app _ a := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm,simplex,Equiv.symm_apply_apply]
  have h : ∀ z : Vertex C, SSet.yonedaEquiv.symm z = SSet.const z := by
    intro z
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change z = C.map _ z
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ by exact Subsingleton.elim _ _, C.map_id]
    rfl
  rw [h,← SSet.const_comp,← end_uncurry]
  rw [show (SSet.const (X := Δ[0]) a) = toUnit _ ≫ SSet.const (X := 𝟙_ SSet) a by
    rw [comp_const],uncurry_natural_left,← Category.assoc,← Category.assoc]
  congr 1
  ext m z
  · apply stdSimplex.ext
    intro k
    change i.succAbove (stdSimplex.asOrderHom z k) = i.rev
    rw [show stdSimplex.asOrderHom z k = 0 from Subsingleton.elim (α := Fin 1) _ _]
    fin_cases i <;> decide
  · rfl
lemma simplexNamed {n : ℕ} (p : Δ[n] ⟶ C) : simplex (Named p) = SSet.yonedaEquiv p := by
  unfold simplex
  rw [constName, show toUnit (𝟙_ SSet.{u}) = 𝟙 _ from SemiCartesianMonoidalCategory.toUnit_unique _ _,
    Category.id_comp,name,uncurry_curry,Iso.inv_hom_id_assoc]
end Edges
section Transport
open Mot.MappingUniversal MotMappingPointwise Comparison SSet.HomotopyCategory
variable {A C J : SSet.{u}} [A.Quasicategory] [C.Quasicategory]

lemma transportInitial (x : Vertex C) (g : A ⟶ C)
    (c : Vertex (paths (SSet.const x) g)) (hc : Universal 0 c)
    (y : Vertex A) (e : mk (foot c) ≅ mk y) :
    ∃ d : Vertex (paths (SSet.const x) g), Universal 0 d ∧ foot d = y := by
  obtain ⟨l,hl⟩ := representative e.hom
  let a : pt ⟶ Arr A := SSet.const (Named (SSet.yonedaEquiv.symm l.edge))
  have read : readSimplex a = l.edge := (simplexNamed _).trans (Equiv.apply_symm_apply _ _)
  have good : Good (readSimplex a) := by
    rw [read,good_iff l,hl]
    exact ⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩
  have ends (j : Fin 2) : a ≫ evalAt A 1 j = SSet.const (A.δ j.rev l.edge) := by
    unfold a
    rw [const_comp,← read]
    change _ = SSet.const (A.δ j.rev (simplex _))
    rw [simplexEnd,Fin.rev_rev,read]
  have s : a ≫ src A = SSet.const (foot c) := (ends 0).trans (congrArg SSet.const l.src_eq)
  have t : a ≫ tgt A = SSet.const y := (ends 1).trans (congrArg SSet.const l.tgt_eq)
  let i := Limits.initial.to pt.{u}
  have bs := barEnds c pt
  obtain ⟨w,u,v,k,_⟩ := fillCol i a x g (SSet.const (bar c)) (Limits.initial.to _)
    (by rw [src,ev]; exact bs.1.trans (congrArg (· ≫ SSet.const x) s.symm))
    (by rw [tgt,src,ev]; exact bs.2.trans (congrArg (· ≫ g) s.symm))
    (Limits.initial.hom_ext _ _) (Limits.initial.hom_ext _ _) (Limits.initial.hom_ext _ _)
  obtain ⟨b,hb,hb'⟩ := bundle a w u v
  have ss : b ≫ src _ = SSet.const c := by
    apply over_ext
    · change (b ≫ evalAt _ 1 0) ≫ base (SSet.const x) g = SSet.const c ≫ base _ _
      rw [← ev,hb,const_comp c]; exact s
    · change (b ≫ evalAt _ 1 0) ≫ leg (SSet.const x) g = SSet.const c ≫ leg _ _
      rw [← ev,hb',const_comp]; exact k
  let d : Vertex (paths (SSet.const x) g) := (b ≫ tgt _).app (Opposite.op ⦋0⦌) PUnit.unit
  have tt : b ≫ tgt _ = SSet.const d := by
    unfold d
    rw [← SSet.const_comp,show SSet.const (X := pt) (Y := pt) PUnit.unit = 𝟙 _ from
      SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]
  have hq := pathsQuasi (SSet.const x) g
  refine ⟨d,moveInitial b ss tt (pathsGood _ ?_) hc,?_⟩
  · have he := readAct b (base (SSet.const x) g)
    rw [hb] at he
    exact (congrArg Good he).mp good
  · have he : (b ≫ tgt _) ≫ base (SSet.const x) g = SSet.const y := by
      rw [tgt,← ev,hb]; exact t
    change ((b ≫ tgt _) ≫ base (SSet.const x) g).app (Opposite.op ⦋0⦌) PUnit.unit = y
    rw [he]; simp

lemma moveColimit (f : J ⟶ C) (c : Vertex (cocones f)) (hc : IsColimit f c)
    (y : Vertex C) (e : mk (apex f c) ≅ mk y) :
    ∃ d, IsColimit f d ∧ apex f d = y := by
  have : Mapping J C |>.Quasicategory := inferInstance
  have h : fixedDiagram f = SSet.const (Named f) := (constName _ f).symm
  suffices aux : ∀ b : C ⟶ Mapping J C, b = SSet.const (Named f) →
      ∀ z : Vertex (paths b (diagonal J C)), Universal 0 z →
      (mk (foot z) ≅ mk y) → ∃ d : Vertex (paths b (diagonal J C)), Universal 0 d ∧ foot d = y from
    aux _ h c hc e
  rintro _ rfl z hz ez
  exact transportInitial _ _ z hz y ez
end Transport
end Reflect
namespace Reflect
open Mot.MappingUniversal Comparison MotMappingPointwise Tests Sections
variable {C D J : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

lemma moveBest (f : J ⟶ C) (c : Vertex (cocones f)) (z : Vertex C)
    (a : Vertex (ConeArrow J C)) (h : Best f (apex f c) z a)
    (H : pt ⊗ Δ[1] ⟶ Maps (apex f c) f)
    (s : ι₀ ≫ H ≫ forgetEndpoints _ _ = SSet.const a)
    (t : ι₁ ≫ H ≫ forgetEndpoints _ _ = SSet.const c.val.2) :
    Best f (apex f c) z c.val.2 := by
  obtain ⟨e,u,we,l,r,k⟩ := h
  obtain ⟨d,v,i,j,m⟩ := solve f c z
  let T := mappingSpace (apex f c) z
  let W := (toUnit T ▷ Δ[1]) ≫ H ≫ forgetEndpoints _ _
  refine ⟨d,v,weakRelated (.symm _ _ ?_) we,i,j,m⟩
  apply MotMappingCopowers.compareTriangles u v k m (r.trans j.symm) W
  · unfold W; rw [ι₀_comp_assoc,s,comp_const,l]
  · unfold W; rw [ι₁_comp_assoc,t,comp_const,i]
  · unfold W; rw [Category.assoc,(Mot.MappingUniversal.mem H).1,comp_const]
  · unfold W
    rw [Category.assoc,(Mot.MappingUniversal.mem H).2,comp_const,
      ← Category.assoc u,← (faceEnds u).2.2,l,
      show SSet.const (X := T) a = toUnit T ≫ ι₀ ≫ H ≫ forgetEndpoints _ _ by rw [s,comp_const],
      Category.assoc,Category.assoc,(Mot.MappingUniversal.mem H).2,comp_const,comp_const,comp_const]

/- Full faithfulness lifts the legs up to a path in the space of
transformations. The mapping criterion transfers along this path. -/
lemma liftCone (R : D ⟶ C) (hr : FF R) (f : J ⟶ D) (y : Vertex D)
    (a : Vertex (ConeArrow J C))
    (s : SSet.const (X := pt) a ≫ src _ = SSet.const (Named (f ≫ R)))
    (t : SSet.const (X := pt) a ≫ tgt _ = SSet.const ((diagonal J C).app _ (R.app _ y))) :
    ∃ d : Vertex (cocones f), ∀ z : Vertex C,
      Best (f ≫ R) (R.app _ y) z a →
      Best (f ≫ R) (R.app _ (apex f d)) z ((act ((ihom J).map R)).app _ d.val.2) := by
  obtain ⟨e,k,w⟩ := fully y f R hr
  have : (Maps y f).KanComplex := mappingKan _ _
  have : (Maps (R.app _ y) (f ≫ R)).KanComplex := mappingKan _ _
  obtain ⟨b,H,l,r⟩ := MotMappingCopowers.onto e w (restrictTo _ s t)
  let p : pt ⟶ cocones f := pack (SSet.const y) (b ≫ forgetEndpoints _ _)
    (by rw [(Mot.MappingUniversal.mem b).1,show fixedDiagram f = SSet.const (Named f)
      from (constName _ f).symm,comp_const])
    (by rw [(Mot.MappingUniversal.mem b).2,SSet.const_comp])
  let d : Vertex (cocones f) := p.app _ PUnit.unit
  have hd : apex f d = y := constVertex (A := pt) y PUnit.unit
  let c : Vertex (cocones (f ≫ R)) := (mapCocone f R).app _ d
  have hc : apex _ c = R.app _ y := congrArg (R.app (Opposite.op ⦋0⦌)) hd
  refine ⟨d,?_⟩
  change ∀ z, Best (f ≫ R) (R.app _ y) z a → Best (f ≫ R) (apex _ c) z c.val.2
  have u : ι₀ ≫ H ≫ forgetEndpoints _ _ = SSet.const a := by rw [← Category.assoc,l]; rfl
  have v : ι₁ ≫ H ≫ forgetEndpoints _ _ = SSet.const c.val.2 := by
    rw [← Category.assoc,r,Category.assoc,k,← Category.assoc]
    exact constPt _
  clear l r
  generalize R.app (Opposite.op ⦋0⦌) y = x at hc H u v ⊢
  subst x
  exact fun z h => moveBest _ c z a h H u v
end Reflect
namespace Reflect
open Mot.MappingUniversal Comparison MotMappingPointwise Tests Sections
variable {C D J : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  (L : C ⟶ D) (R : D ⟶ C) (hr : FF R) (η : C ⟶ Arr C)
  (hs : η ≫ src C = 𝟙 _) (ht : η ≫ tgt C = L ≫ R)
  (hw : ∀ (x : Vertex C) (y : Vertex D), PreEquiv x ((L ≫ R).app _ x) (R.app _ y) (η.app _ x))

include hr hs ht hw in
lemma existsColimit (f : J ⟶ D) (c : Vertex (cocones (f ≫ R))) (hc : IsColimit _ c) :
    ∃ d, IsColimit f d := by
  let x := apex (f ≫ R) c
  let y := L.app (Opposite.op ⦋0⦌) x
  let s := η.app (Opposite.op ⦋0⦌) x
  have us : (src C).app _ s = x := by
    change (η ≫ src C).app _ x = _
    rw [hs]; rfl
  have ut : (tgt C).app _ s = R.app _ y := by
    change (η ≫ tgt C).app _ x = _
    rw [ht]; rfl
  obtain ⟨b,l,r⟩ := Comparison.compose (SSet.const (X := pt) c.val.2)
    (SSet.const s ≫ act (diagonal J C))
    (by rw [barT,src,ev,SSet.const_comp,show (evalAt C 1 0).app _ s = x from us,SSet.const_comp])
  let a := (b ≫ edgeRestriction _ 1).app (Opposite.op ⦋0⦌) PUnit.unit
  have k : b ≫ edgeRestriction _ 1 = SSet.const a := constPt _
  obtain ⟨d,hd⟩ := liftCone R hr f y a
    (by rw [← k,(faceEnds b).1,l,barS])
    (by rw [← k,(faceEnds b).2.1,r,tgt,ev,SSet.const_comp,
      show (evalAt C 1 1).app _ s = R.app _ y from ut,SSet.const_comp])
  refine ⟨d,(bestIff _ _).mpr fun z => descend R hr f d z (hd _ ?_)⟩
  exact push ((bestIff _ _).mp hc _) (hw x z) b l r k

include hr in
/- A colimit already landing in the image needs no unit at its apex. -/
lemma imageInitial (f : J ⟶ D) (c : Vertex (cocones (f ≫ R))) (hc : IsColimit _ c)
    (y : Vertex D) (hy : apex _ c = R.app _ y) :
    ∃ d, IsColimit f d ∧ IsColimit (f ≫ R) ((mapCocone f R).app _ d) := by
  obtain ⟨d,hd⟩ := liftCone R hr f y c.val.2 (barS _ c _)
    (by rw [← hy]; exact barT _ c _)
  have h (z : Vertex C) : Best (f ≫ R) (R.app _ (apex f d)) z
      ((act ((ihom J).map R)).app _ d.val.2) := by
    apply hd
    rw [← hy]
    exact (bestIff _ _).mp hc z
  exact ⟨d,(bestIff _ _).mpr fun z => descend _ hr f d z (h _),(bestIff _ _).mpr h⟩

lemma allInitial {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (p : A ⟶ B) (a b : Vertex A) (ha : Universal 0 a) (hb : Universal 0 b)
    (h : Universal 0 (p.app _ a)) : Universal 0 (p.app _ b) := by
  obtain ⟨d,_⟩ := obtainArrow (ha b)
  obtain ⟨s,t⟩ := endPair 0 a b d
  let e := d ≫ Mot.MappingUniversal.incl 0 a b
  apply moveUniversal 0 (e ≫ act p) _ _ _ h
  · unfold e; rw [atI,ev,s,SSet.const_comp]
  · unfold e; rw [atI,ev,t,SSet.const_comp]
  · rw [readAct]
    exact good_map _ (goodBetween 0 ha hb e s t)

include hr in
lemma preserve (f : J ⟶ D) (c : Vertex (cocones (f ≫ R))) (hc : IsColimit _ c)
    (y : Vertex D) (hy : SSet.HomotopyCategory.mk (apex _ c) ≅ SSet.HomotopyCategory.mk (R.app _ y))
    (d : Vertex (cocones f)) (hd : IsColimit f d) :
    IsColimit (f ≫ R) ((mapCocone f R).app _ d) := by
  obtain ⟨b,hb,e⟩ := moveColimit _ c hc _ hy
  obtain ⟨a,ha,k⟩ := imageInitial R hr f b hb y e
  have : (cocones f).Quasicategory := pathsQuasi _ _
  have : (cocones (f ≫ R)).Quasicategory := pathsQuasi _ _
  exact allInitial (mapCocone f R) a d ha hd k
end Reflect
end GeoVolumeTwo.MotCompact

namespace GeoVolumeTwo.MotCompactReflection
open Mot MotCompact.Reflect MotMappingPointwise

theorem reflection : Mot.CompactReflection.Expected.{u} := by
  intro C D hC hD hc L R hr η hs ht hw
  refine ⟨?_,?_,?_⟩
  · intro J hJ f
    obtain ⟨c,k⟩ := hc J hJ (f ≫ R)
    exact existsColimit L R hr η hs ht hw f c k
  · intro J hJ f c k
    exact (imageCocone_iff _ _ _).mpr (leftColimit L R hr η hs ht hw f c k)
  · intro h J hJ hf f d hd
    obtain ⟨c,k⟩ := hc J hJ (f ≫ R)
    obtain ⟨y,⟨e⟩⟩ := h J hJ hf f c k
    exact (imageCocone_iff _ _ _).mpr (preserve R hr f c k y e d hd)
end GeoVolumeTwo.MotCompactReflection
