import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.EffectiveEpis
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Giraud
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.EffectiveEpi.Comp

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe w v u
namespace JointFoundations.FND08
variable {E : Type u} [Category.{v} E] {A X Y T : E}

-- Pull back the entire cofork diagram. Its leg at one determines both legs.
private theorem stableQuotient [HasPullbacks E] {a b : A ⟶ X} {c : Cofork a b}
    (hc : IsUniversalColimit c) {P : E} (p : P ⟶ T) (q : P ⟶ X) (g : T ⟶ c.pt)
    (hp : IsPullback p q g c.π) : Epi p := by
  let F := parallelPair a b
  let d (i : WalkingParallelPair) := c.ι.app i
  let D : WalkingParallelPair ⥤ E := {
    obj := fun i => pullback g (d i)
    map := fun {i j} f => pullback.lift (pullback.fst g (d i))
      (pullback.snd g (d i) ≫ F.map f) (by
        rw [pullback.condition, Category.assoc, show F.map f ≫ d j = d i from c.w f])
    map_id := by intro i; apply pullback.hom_ext <;> simp [F]
    map_comp := by intro i j k f h; apply pullback.hom_ext <;> simp }
  let C : Cocone D := { pt := T
                        ι := {app := fun i => pullback.fst g (d i)
                              naturality := by intros; simp [D]} }
  let α : D ⟶ F := {app := fun i => pullback.snd g (d i)
                    naturality := by intros; simp [D]}
  have H : IsColimit C := (hc C α g (by
    ext i
    exact (pullback.condition (f := g) (g := d i)).symm) (by
      intro i j f
      apply IsPullback.of_right _ (α.naturality f) (IsPullback.of_hasPullback g (d j))
      rw [show D.map f ≫ pullback.fst g (d j) = pullback.fst g (d i) by simp [D],
        show F.map f ≫ d j = d i from c.w f]
      exact IsPullback.of_hasPullback _ _) (fun i => IsPullback.of_hasPullback _ _)).some
  constructor
  intro Z u v h
  have h1 : C.ι.app .one ≫ u = C.ι.app .one ≫ v := by
    let k := hp.lift (pullback.fst g c.π) (pullback.snd g c.π) pullback.condition
    change pullback.fst g c.π ≫ u = pullback.fst g c.π ≫ v
    simpa [k] using congrArg (fun z => k ≫ z) h
  apply H.hom_ext
  intro i
  cases i
  · rw [← C.w WalkingParallelPairHom.left, Category.assoc, Category.assoc, h1]
  · exact h1

-- Lift both test arrows through the quotient on successive epic pullbacks.
private theorem monoDesc [HasPullbacks E] {I : E} {a b : A ⟶ X} {e : X ⟶ I}
    {m : I ⟶ Y} (hk : IsKernelPair (e ≫ m) a b) (he : a ≫ e = b ≫ e)
    (hs : ∀ {T : E} (g : T ⟶ I), Epi (pullback.fst g e)) : Mono m := by
  constructor
  intro Z u v h
  let p := pullback.fst u e
  let q := pullback.fst (p ≫ v) e
  let x := q ≫ pullback.snd u e
  let y := pullback.snd (p ≫ v) e
  have hx : x ≫ e = q ≫ p ≫ u := by simp [x,p,pullback.condition]
  have hy : y ≫ e = q ≫ p ≫ v := by simp [y,q,pullback.condition]
  have eq : x ≫ e ≫ m = y ≫ e ≫ m := by
    rw [← Category.assoc, ← Category.assoc y, hx, hy]
    simp only [Category.assoc,h]
  have t := congrArg (fun z => hk.lift x y eq ≫ z) he
  have := hs u
  have := hs (p ≫ v)
  apply (cancel_epi p).mp
  apply (cancel_epi q).mp
  change hk.lift x y eq ≫ a ≫ e = hk.lift x y eq ≫ b ≫ e at t
  rw [← Category.assoc, ← Category.assoc (hk.lift x y eq) b, hk.lift_fst, hk.lift_snd, hx, hy] at t
  exact t

theorem imageQuotient (E : Type u) [Category.{v} E] (H : GiraudIntrinsic.{w} E)
    {X Y : E} (f : X ⟶ Y) : ∃ (R I : E) (a b : R ⟶ X) (e : X ⟶ I) (m : I ⟶ Y)
      (h : a ≫ e = b ≫ e), IsKernelPair f a b ∧ IsKernelPair e a b ∧
      IsUniversalColimit (Cofork.ofπ e h) ∧ EffectiveEpi e ∧ Mono m ∧ e ≫ m = f ∧
      ∀ {T P : E} (p : P ⟶ T) (q : P ⟶ X) (g : T ⟶ I), IsPullback p q g e → Epi p := by
  have := H.1
  have k := IsKernelPair.of_hasPullback f
  have r := k.equivalenceRelation f _ _ (pullback.isLimit _ _)
  obtain ⟨c,hk,hc⟩ := H.2.2.2.1 _ _ _ _ r.isEquivalenceRelation
  let m := hc.isColimit.desc (Cofork.ofπ f k.w)
  have hm : c.π ≫ m = f := Cofork.IsColimit.π_desc hc.isColimit
  refine ⟨_,_,_,_,c.π,m,c.condition,k,hk,?_,(Cofork.IsColimit.regularEpi hc.isColimit).effectiveEpi,
    monoDesc (by rw [hm]; exact k) c.condition (fun g =>
      stableQuotient hc _ _ _ (IsPullback.of_hasPullback g c.π)),hm,fun p q g => stableQuotient hc p q g⟩
  apply hc.of_iso
  refine Cocone.ext (Iso.refl _) ?_
  intro i
  cases i
  · simp only [Iso.refl_hom, Category.comp_id]
    rw [← c.w WalkingParallelPairHom.left]
    rfl
  · simp

namespace Blocks
variable [HasFiniteLimits E] [HasCoproducts.{w} E]
variable (H : GiraudIntrinsic.{w} E)

include H in
private theorem splitColimit {I : Type w} (D : I → E) (z : T ⟶ ∐ D) :
    Nonempty (IsColimit (Cofan.mk T (fun i => pullback.fst z (Sigma.ι D i)))) := by
  let α : Discrete.functor (fun i => pullback z (Sigma.ι D i)) ⟶ Discrete.functor D :=
    Discrete.natTrans fun i => pullback.snd z (Sigma.ι D i.as)
  exact (H.2.2.1 I D).2 _ (coproductIsCoproduct D) _ α z
    (by ext i; exact pullback.condition.symm) (.of_discrete _) (fun i => IsPullback.of_hasPullback _ _)

include H in
private theorem splitEq {I : Type w} (D : I → E) (z : T ⟶ ∐ D) {a b : T ⟶ X}
    (h : ∀ {U : E} (p : U ⟶ T) (i : I) (x : U ⟶ D i),
      p ≫ z = x ≫ Sigma.ι D i → p ≫ a = p ≫ b) : a = b := by
  apply Cofan.IsColimit.hom_ext (splitColimit H D z).some
  exact fun i => h _ i _ pullback.condition

include H in
private theorem splitLift {I : Type w} (D : I → E) (z : T ⟶ ∐ D)
    {R : E} {l : R ⟶ X} {r : R ⟶ Y} {a : T ⟶ X} {b : T ⟶ Y}
    (h : ∀ {U : E} (p : U ⟶ T) (i : I) (x : U ⟶ D i),
      p ≫ z = x ≫ Sigma.ι D i → ∃ k : U ⟶ R, k ≫ l = p ≫ a ∧ k ≫ r = p ≫ b) :
    ∃ k : T ⟶ R, k ≫ l = a ∧ k ≫ r = b := by
  have hc := (splitColimit H D z).some
  choose k hk using fun i => h (pullback.fst z (Sigma.ι D i)) i _ pullback.condition
  refine ⟨hc.desc (Cofan.mk R k), ?_, ?_⟩
  all_goals
    apply Cofan.IsColimit.hom_ext hc
    intro i
    rw [← Category.assoc, Cofan.IsColimit.inj_desc]
  · exact (hk i).1
  · exact (hk i).2

variable {I : Type w}

include H in
-- Stability of the empty coproduct makes every object over an initial object initial.
private theorem matchIndex {i k : I} {a b : T ⟶ X}
    (e : a ≫ Sigma.ι (fun _ : I => X) i = b ≫ Sigma.ι (fun _ : I => X) k) :
    Nonempty (IsInitial T) ∨ (i = k ∧ a = b) := by
  have := (H.2.2.1 I (fun _ => X)).1
  by_cases h : i = k
  · subst k
    exact .inr ⟨rfl, (cancel_mono _).mp e⟩
  left
  let D : PEmpty.{w+1} → E := fun _ => X
  let y := IsInitial.ofCoproductDisjoint (X := fun _ : I => X) h
  let z := pullback.lift a b e ≫ y.to (∐ D)
  have hc := (splitColimit H D z).some
  let uniqT : ∀ B : E, Unique (T ⟶ B) := fun B =>
    { default := hc.desc (Cofan.mk B (fun i => nomatch i))
      uniq := fun _ => Cofan.IsColimit.hom_ext hc _ _ (fun i => nomatch i) }
  exact ⟨IsInitial.ofUnique _⟩

variable [DecidableEq I] (j : A ⟶ X)

-- Use the identity on diagonal blocks and the given mono off the diagonal.
private def entry (d : I × I) : Over X := if d.1 = d.2 then Over.mk (𝟙 X) else Over.mk j
private abbrev block (d : I × I) := (entry j d).left
private abbrev leg (d : I × I) := (entry j d).hom

omit [HasFiniteLimits E] [HasCoproducts.{w} E] in
private theorem legMono [Mono j] (d : I × I) : Mono (leg j d) := by
  unfold leg entry
  by_cases h : d.1 = d.2
  · rw [ite_eq_left h]
    exact inferInstanceAs (Mono (𝟙 X))
  · rw [ite_eq_right h]
    exact inferInstanceAs (Mono j)

omit [HasFiniteLimits E] [HasCoproducts.{w} E] in
private theorem off {i k : I} (h : i ≠ k) (x : T ⟶ block j (i,k)) :
    ∃ t : T ⟶ A, t ≫ j = x ≫ leg j (i,k) := by
  revert x
  unfold block leg entry
  rw [ite_eq_right h]
  exact fun x => ⟨x,rfl⟩

private abbrev V (I : Type w) (X : E) := ∐ (fun _ : I => X)
private abbrev R (I : Type w) [DecidableEq I] (j : A ⟶ X) :=
  ∐ (block j : I × I → E)
private abbrev inc (X : E) (i : I) := Sigma.ι (fun _ : I => X) i
private def side (s : I × I → I) : R I j ⟶ V I X :=
  Sigma.desc fun d => leg j d ≫ inc X (s d)

omit [HasFiniteLimits E] in
private theorem step (i k : I) (a : T ⟶ X) (h : i ≠ k → ∃ t : T ⟶ A, t ≫ j = a) :
    ∃ t : T ⟶ R I j, t ≫ side j Prod.fst = a ≫ inc X i ∧
      t ≫ side j Prod.snd = a ≫ inc X k := by
  have aux : ∃ x : T ⟶ block j (i,k), x ≫ leg j (i,k) = a := by
    unfold leg block entry
    by_cases h0 : i = k
    · rw [ite_eq_left h0]
      exact ⟨a, Category.comp_id _⟩
    · rw [ite_eq_right h0]
      exact h ‹_›
  obtain ⟨x,hx⟩ := aux
  refine ⟨x ≫ Sigma.ι (block j) (i,k), ?_, ?_⟩ <;>
    simp [side, reassoc_of% hx]

include H in
private theorem joint [Mono j] {a b : T ⟶ R I j}
    (e : a ≫ side j Prod.fst = b ≫ side j Prod.fst)
    (f : a ≫ side j Prod.snd = b ≫ side j Prod.snd) : a = b := by
  apply splitEq H _ a
  rintro U p ⟨i,k⟩ x hx
  apply splitEq H _ (p ≫ b)
  rintro W q ⟨l,m⟩ y hy
  have E1 := congrArg (fun z => q ≫ p ≫ z) e
  have E2 := congrArg (fun z => q ≫ p ≫ z) f
  simp only [← Category.assoc p, hx, ← Category.assoc q (p ≫ b), hy] at E1 E2
  simp only [side, Category.assoc, Sigma.ι_comp_desc] at E1 E2
  rw [← Category.assoc q x, ← Category.assoc, ← Category.assoc y] at E1 E2
  rcases matchIndex H E1 with ⟨⟨t⟩⟩ | ⟨rfl,ex⟩
  · exact t.hom_ext _ _
  rcases matchIndex H E2 with ⟨⟨t⟩⟩ | ⟨rfl,_⟩
  · exact t.hom_ext _ _
  have := legMono j (i,k)
  rw [hx,hy,← Category.assoc]
  exact congrArg (fun z => z ≫ _) ((cancel_mono (leg j (i,k))).mp ex)

include H in
private theorem trans {a b : T ⟶ R I j}
    (e : a ≫ side j Prod.snd = b ≫ side j Prod.fst) :
    ∃ t : T ⟶ R I j, t ≫ side j Prod.fst = a ≫ side j Prod.fst ∧
      t ≫ side j Prod.snd = b ≫ side j Prod.snd := by
  apply splitLift H _ a
  rintro U p ⟨i,k⟩ x hx
  apply splitLift H _ (p ≫ b)
  rintro W q ⟨l,m⟩ y hy
  have E1 := congrArg (fun z => q ≫ p ≫ z) e
  simp only [← Category.assoc p, hx, ← Category.assoc q (p ≫ b), hy] at E1 ⊢
  simp only [side, Category.assoc, Sigma.ι_comp_desc] at E1 ⊢
  rw [← Category.assoc q x, ← Category.assoc, ← Category.assoc y] at E1
  rcases matchIndex H E1 with ⟨⟨t⟩⟩ | ⟨rfl,ex⟩
  · exact ⟨t.to _, t.hom_ext _ _, t.hom_ext _ _⟩
  rw [← Category.assoc q x, ← Category.assoc (q ≫ x), ex, ← Category.assoc y]
  apply step j i m
  intro him
  by_cases h : k = m
  · subst m
    rw [← ex]
    exact off j him _
  · exact off j h _

include H in
private theorem relation [Mono j] :
    IsEquivalenceRelation (side j (@Prod.fst I I)) (side j Prod.snd) := by
  let L := side j (@Prod.fst I I)
  let B := side j (@Prod.snd I I)
  have hr : ∃ t : V I X ⟶ R I j, t ≫ L = 𝟙 _ ∧ t ≫ B = 𝟙 _ := by
    apply splitLift H _ (𝟙 (V I X))
    intro U p i x hx
    rw [hx]
    exact step j i i x (fun h => (h rfl).elim)
  have hs : ∃ t : R I j ⟶ R I j, t ≫ L = B ∧ t ≫ B = L := by
    apply splitLift H _ (𝟙 (R I j))
    rintro U p ⟨i,k⟩ x hx
    rw [Category.comp_id] at hx
    rw [hx]
    simp only [L,B,side,Category.assoc,Sigma.ι_comp_desc]
    rw [← Category.assoc x, ← Category.assoc x]
    exact step j k i _ (fun h => off j (Ne.symm h) x)
  obtain ⟨r,r1,r2⟩ := hr
  obtain ⟨s,s1,s2⟩ := hs
  obtain ⟨t,t1,t2⟩ := trans H j (a := pullback.fst B L) (b := pullback.snd B L) pullback.condition
  exact ⟨⟨{ right_cancellation := fun _ _ _ => joint H j
            r := r, reflexivity₁ := r1, reflexivity₂ := r2
            s := s, symmetry₁ := s1, symmetry₂ := s2
            c := pullback.cone B L, isLimit := pullback.isLimit B L
            t := t, transitivity₁ := t1, transitivity₂ := t2 }⟩⟩

include H in
-- Restrict the kernel pair to a pair of distinct summands.
private theorem extract {i k : I} (hne : i ≠ k) {z : T ⟶ R I j} (a : T ⟶ X)
    (e : z ≫ side j Prod.fst = a ≫ inc X i)
    (f : z ≫ side j Prod.snd = a ≫ inc X k) :
    ∃ b : T ⟶ A, b ≫ j = a ∧ b ≫ j = a := by
  apply splitLift H _ z
  rintro U p ⟨l,m⟩ x hx
  have E1 := congrArg (fun w => p ≫ w) e
  have E2 := congrArg (fun w => p ≫ w) f
  simp only [← Category.assoc p, hx] at E1 E2
  simp only [side, Category.assoc, Sigma.ι_comp_desc] at E1 E2
  rw [← Category.assoc x, ← Category.assoc p] at E1 E2
  rcases matchIndex H E1 with ⟨⟨t⟩⟩ | ⟨rfl,ex⟩
  · exact ⟨t.to _,t.hom_ext _ _,t.hom_ext _ _⟩
  rcases matchIndex H E2 with ⟨⟨t⟩⟩ | ⟨rfl,_⟩
  · exact ⟨t.to _,t.hom_ext _ _,t.hom_ext _ _⟩
  obtain ⟨b,hb⟩ := off j hne x
  exact ⟨b,hb.trans ex,hb.trans ex⟩

include H in
private theorem iso [Mono j] [Epi j] {i k : I} (hne : i ≠ k) : IsIso j := by
  obtain ⟨c,hc,_⟩ := H.2.2.2.1 _ _ _ _ (relation H j (I := I))
  obtain ⟨t,h1,h2⟩ := step j i k j (fun _ => ⟨𝟙 _,Category.id_comp _⟩)
  have e : inc X i ≫ c.π = inc X k ≫ c.π := by
    apply (cancel_epi j).mp
    rw [← Category.assoc, ← Category.assoc j, ← h1, ← h2, Category.assoc, c.condition,
      Category.assoc]
  let z := hc.lift (inc X i) (inc X k) e
  obtain ⟨b,hb,_⟩ := extract H j hne (z := z) (𝟙 X)
    (by simp [z]) (by simp [z])
  exact ⟨b,(cancel_mono j).mp (by simp [hb]),hb⟩
end Blocks

theorem epicMonoIso (E : Type u) [Category.{v} E] (H : GiraudIntrinsic.{w} E)
    {X Y : E} (f : X ⟶ Y) [Mono f] [Epi f] : IsIso f := by
  have := H.1
  have := H.2.1
  exact Blocks.iso H f (show (ULift.up true : ULift.{w} Bool) ≠ ULift.up false by decide)

private theorem effective (H : GiraudIntrinsic.{w} E) (f : X ⟶ Y) [Epi f] : EffectiveEpi f := by
  obtain ⟨_,_,_,_,e,m,_,_,_,_,he,hm,h,_⟩ := imageQuotient E H f
  have := epi_of_epi_fac h
  have := epicMonoIso E H m
  rw [← h]
  exact (effectiveEpi_iff_effectiveEpiFamily _).mpr
    (inferInstanceAs (EffectiveEpiFamily (fun _ : Unit => X) (fun _ => e ≫ m)))

theorem stableEffectiveEpi (E : Type u) [Category.{v} E] (H : GiraudIntrinsic.{w} E)
    {X Y : E} (f : X ⟶ Y) [Epi f] : EffectiveEpi f ∧
      ∀ {T P : E} (p : P ⟶ T) (q : P ⟶ X) (g : T ⟶ Y), IsPullback p q g f → EffectiveEpi p := by
  refine ⟨effective H f, ?_⟩
  intro T P p q g hp
  obtain ⟨_,_,_,_,e,m,_,_,_,_,_,hm,h,hs⟩ := imageQuotient E H f
  have := epi_of_epi_fac h
  have := epicMonoIso E H m
  have sq : IsPullback f (𝟙 X) (inv m) e :=
    IsPullback.of_vert_isIso ⟨by rw [← h]; simp⟩
  have := hs p (q ≫ 𝟙 X) (g ≫ inv m) (hp.paste_vert sq)
  exact effective H p

end JointFoundations.FND08
