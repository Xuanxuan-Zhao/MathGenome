import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise

/-!
For an inner fibration we count lifts with a common boundary and common
image. The induction uses labels whose equality implies the existence of
a single relative homotopy. In positive dimension above one, lift paths
on the horn missing face 1. Their exposed faces are lifts for the relative
arrow object. After normalizing those faces, paths with equal labels agree
on the full boundary, so relative triangle filling cancels their common start.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotRelationsRank.Tracks
open Mot SSet
def Bounded (D : SSet.{u}) : Prop :=
  Small.{v} (π₀ D) ∧ ∀ (n : ℕ) (x : Vertex D), Small.{v} (homotopyGroup (n+1) x)
end GeoVolumeTwo.MotRelationsRank.Tracks
namespace GeoVolumeTwo.MotRelationsRank.Fillers
open Mot MotMappingCore MotKan SSet Tracks Mot.Kan MonoidalClosed
open scoped SSet.modelCategoryQuillen
variable {A B X Y : SSet.{u}} {i : A ⟶ B} {a : A ⟶ X}

def Ext (i : A ⟶ B) (a : A ⟶ X) := {f : B ⟶ X // i ≫ f = a}

def Rel (f g : Ext i a) : Prop :=
  ∃ H : B ⊗ Δ[1] ⟶ X, ι₀ ≫ H = f.val ∧ ι₁ ≫ H = g.val ∧
    (i ▷ _) ≫ H = fst _ _ ≫ a

abbrev Classes (i : A ⟶ B) (a : A ⟶ X) := Quot (@Rel _ _ _ i a)

def post (p : X ⟶ Y) (f : Ext i a) : Ext i (a ≫ p) :=
  ⟨f.val ≫ p, by rw [← Category.assoc,f.property]⟩

def induced (p : X ⟶ Y) : Classes i a → Classes i (a ≫ p) :=
  Quot.map (post p) (by
    rintro f g ⟨H,l,r,h⟩
    exact ⟨H ≫ p,by rw [← Category.assoc,l]; rfl,by rw [← Category.assoc,r]; rfl,
      by rw [← Category.assoc,h,Category.assoc]⟩)

lemma trivial_classes [Mono i] (p : X ⟶ Y) (hp : Trivial p) :
    Function.Bijective (induced (i := i) (a := a) p) := by
  have lift (f : Ext i (a ≫ p)) : ∃ g : Ext i a, post p g = f := by
    have : HasLiftingProperty i p := hp i (show Mono i from inferInstance)
    let sq : CommSq a i p f.val := ⟨f.property.symm⟩
    exact ⟨⟨sq.lift,sq.fac_left⟩,Subtype.ext sq.fac_right⟩
  constructor
  · intro x y
    induction x using Quot.inductionOn with | _ x =>
      induction y using Quot.inductionOn with | _ y =>
        intro h
        have eq := Quot.eq.mp (show Quot.mk Rel (post p x) = Quot.mk Rel (post p y) from h)
        suffices ∀ f g : Ext i (a ≫ p), Relation.EqvGen Rel f g →
            ∀ r t : Ext i a, post p r = f → post p t = g → Quot.mk Rel r = Quot.mk Rel t by
          exact this _ _ eq x y rfl rfl
        let q := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i ∂Δ[1].ι
        have : HomotopicalAlgebra.Fibration p := trivialFib p hp
        let z := Functor.PullbackObjObj.ofHasPullback internalHom i p
        have : HasLiftingProperty q.ι p := by
          rw [internalHomAdjunction₂.hasLiftingProperty_iff _ z]
          exact (MotKan.boundary _).mpr ((MotKan.restriction i p z).2 (.inr hp)) 1
        have step (r t : Ext i a) (h : Rel (post p r) (post p t)) : Quot.mk Rel r = Quot.mk Rel t := by
          obtain ⟨H,h₀,h₁,hc⟩ := h
          obtain ⟨K,l,m,k,_⟩ := relativePath i p q r.val t.val a H r.property t.property h₀ h₁ hc
          exact Quot.sound ⟨K,l,m,k⟩
        intro f g w
        induction w with
        | rel f g h =>
          rintro r t rfl rfl
          exact step r t h
        | refl f =>
          rintro r t rfl ht
          apply step
          rw [ht]
          exact ⟨fst _ _ ≫ (post p r).val,by simp,by simp,by
            rw [← Category.assoc,whiskerRight_fst,Category.assoc,(post p r).property]⟩
        | symm _ _ _ ih => exact fun r t hr ht => (ih t r ht hr).symm
        | trans _ g _ _ _ ih ik =>
          obtain ⟨s,hs⟩ := lift g
          exact fun r t hr ht => (ih r s hr hs).trans (ik s t hs ht)
  · intro z
    induction z using Quot.inductionOn with
    | _ f =>
      obtain ⟨g,rfl⟩ := lift f
      exact ⟨Quot.mk _ g,rfl⟩

lemma small_transport [X.KanComplex] [Mono i] {b : A ⟶ X}
    (H : A ⊗ Δ[1] ⟶ X) (l : ι₀ ≫ H = a) (r : ι₁ ≫ H = b)
    (s : Small.{v} (Classes i a)) : Small.{v} (Classes i b) := by
  let d := curry ((β_ _ _).hom ≫ H)
  have u : d ≫ evalAt X 1 0 = a := by unfold d; rw [← end_uncurry,uncurry_curry]; exact l
  have w : d ≫ evalAt X 1 1 = b := by unfold d; rw [← end_uncurry,uncurry_curry]; exact r
  rw [← u] at s
  rw [← w]
  have : Small.{v} (Classes i d) :=
    small_of_injective (trivial_classes (i := i) (a := d) _ (endTrivial X 0)).1
  exact small_of_surjective (trivial_classes (i := i) (a := d) _ (endTrivial X 1)).2

lemma small_group [X.KanComplex] (h : Bounded.{u,v} X) (x : Vertex X) (n : ℕ) :
    Small.{v} (homotopyGroup n x) := by
  cases n with
  | succ n => exact h.2 n x
  | zero =>
    have := h.1
    choose r hr using fun z : π₀ X => π₀.mk_surjective z
    apply small_of_surjective (f := fun z => pointClass x (r z))
    intro z
    induction z using Quot.inductionOn with
    | _ f =>
      refine ⟨π₀.mk (SSet.yonedaEquiv f.val),((point_eq _ _ _).mpr (hr _)).trans ?_⟩
      unfold pointClass
      apply congrArg (Quot.mk relHomotopic)
      exact Subtype.ext (zeroSimplex f.val).symm

lemma small_constant [X.KanComplex] (h : Bounded.{u,v} X) (x : Vertex X) (n : ℕ) :
    Small.{v} (Classes ∂Δ[n].ι (SSet.const x)) := by
  have := small_group h x n
  let p : homotopyGroup n x → Classes ∂Δ[n].ι (SSet.const x) :=
    Quot.map (fun f => ⟨f.val,f.property⟩) (by
      rintro f g ⟨H,l,r,t⟩
      exact ⟨H,l,r,by rw [comp_const,t]⟩)
  apply small_of_surjective (f := p)
  intro z
  induction z using Quot.inductionOn with
  | _ f => exact ⟨Quot.mk _ ⟨f.val,f.property⟩,rfl⟩

/-- For a fixed boundary admitting a filler, contract that filler to
its first vertex to compare the relative classes with pointed spheres. -/
lemma small_boundary [X.KanComplex] (h : Bounded.{u,v} X) {n : ℕ}
    (a : (∂Δ[n] : SSet) ⟶ X) : Small.{v} (Classes ∂Δ[n].ι a) := by
  by_cases e : Nonempty (Ext ∂Δ[n].ι a)
  · obtain ⟨f⟩ := e
    apply small_transport ((∂Δ[n].ι ▷ _) ≫ shrink n ≫ f.val) _ _ (small_constant h
      (f.val.app _ (stdSimplex.obj₀Equiv.symm 0)) n)
    · rw [ι₀_comp_assoc,← Category.assoc ι₀,shrink_zero,const_comp,comp_const]
    · rw [ι₁_comp_assoc,← Category.assoc ι₁,shrink_one,Category.id_comp,f.property]
  · have : IsEmpty (Ext ∂Δ[n].ι a) := not_nonempty_iff.mp e
    exact small_of_surjective (Quot.mk_surjective (r := Rel))

end GeoVolumeTwo.MotRelationsRank.Fillers

namespace GeoVolumeTwo.MotRelationsRank.Fillers
open Mot MotMappingCore MotKan SSet Tracks Mot.Kan MonoidalClosed
open scoped SSet.modelCategoryQuillen
variable {B X : SSet.{u}} {D : B.Subcomplex} {a : (D : SSet) ⟶ X}

lemma Rel.refl (f : Ext D.ι a) : Rel f f := by
  refine ⟨fst _ _ ≫ f.val,by simp,by simp,?_⟩
  rw [← Category.assoc,whiskerRight_fst,Category.assoc,f.property]

lemma Rel.diff [X.KanComplex] {f g h : Ext D.ι a} (p : Rel f g) (q : Rel f h) : Rel g h := by
  obtain ⟨L,l,r,w⟩ := p
  obtain ⟨K,j,k,t⟩ := q
  obtain ⟨R,r₀,r₁,v⟩ := moveStart D K L (l.trans j.symm)
    (by rw [j,f.property,w])
  exact ⟨R,r₀.trans r,r₁.trans k,v.trans t⟩

lemma rel_of_eq [X.KanComplex] {f g : Ext D.ι a} (h : Quot.mk Rel f = Quot.mk Rel g) : Rel f g := by
  have e := Quot.eq.mp h
  clear h
  induction e with
  | rel _ _ h => exact h
  | refl _ => exact Rel.refl _
  | symm _ _ _ ih => exact ih.diff (Rel.refl _)
  | trans _ _ _ _ _ ih ik => exact (ih.diff (Rel.refl _)).diff ik

lemma bounded_of_classes (h : ∀ n (a : (∂Δ[n] : SSet) ⟶ X),
    Small.{v} (Classes ∂Δ[n].ι a)) : Bounded.{u,v} X := by
  have groups (n : ℕ) (x : Vertex X) : Small.{v} (homotopyGroup n x) := by
    have := h n (SSet.const x)
    let p : Classes ∂Δ[n].ι (SSet.const x) → homotopyGroup n x :=
      Quot.map (fun f => ⟨f.val,f.property⟩) (by
        rintro f g ⟨H,l,r,t⟩
        exact ⟨H,l,r,by rw [t,comp_const]⟩)
    apply small_of_surjective (f := p)
    intro z
    induction z using Quot.inductionOn with
    | _ f => exact ⟨Quot.mk _ ⟨f.val,f.property⟩,rfl⟩
  refine ⟨?_,fun n => groups (n+1)⟩
  cases isEmpty_or_nonempty (Vertex X) with
  | inl e => exact small_of_surjective (π₀.mk_surjective (X := X))
  | inr e =>
    obtain ⟨x⟩ := e
    have := groups 0 x
    choose r hr using fun z : π₀ X => π₀.mk_surjective z
    apply small_of_injective (f := fun z => pointClass x (r z))
    intro y z eq
    exact (hr y).symm.trans (((point_eq _ _ _).mp eq).trans (hr z))

lemma bounded_product {I : Type u} [Small.{v} I] {Y : I → SSet.{u}}
    [∀ i, (Y i).KanComplex] (p : ∀ i, X ⟶ Y i)
    (det : ∀ {T : SSet.{u}} (f g : T ⟶ X), (∀ i, f ≫ p i = g ≫ p i) → f = g)
    (glue : ∀ {T : SSet.{u}} (f : ∀ i, T ⟶ Y i), ∃ g : T ⟶ X, ∀ i, g ≫ p i = f i)
    (sm : ∀ i, Bounded.{u,v} (Y i)) : Bounded.{u,v} X := by
  apply bounded_of_classes
  intro n a
  have : ∀ i, Small.{v} (Classes ∂Δ[n].ι (a ≫ p i)) := fun i => small_boundary (sm i) _
  apply small_of_injective (f := fun z : Classes ∂Δ[n].ι a => fun i => induced (p i) z)
  intro x y
  induction x using Quot.inductionOn with | _ f =>
    induction y using Quot.inductionOn with | _ g =>
      intro h
      choose H l r t using fun i => rel_of_eq (f := post (p i) f) (g := post (p i) g) (congrFun h i)
      obtain ⟨K,hK⟩ := glue H
      apply Quot.sound
      refine ⟨K,det _ _ (fun i => ?_),det _ _ (fun i => ?_),det _ _ (fun i => ?_)⟩
      · rw [Category.assoc,hK]; exact l i
      · rw [Category.assoc,hK]; exact r i
      · rw [Category.assoc,hK,t,Category.assoc]

end GeoVolumeTwo.MotRelationsRank.Fillers
namespace GeoVolumeTwo.MotRelationsRank.Fillers
open Mot MotKan SSet Tracks Limits
open scoped SSet.modelCategoryQuillen
variable {A B E X : SSet.{u}} [X.KanComplex]

lemma rel_mono (i : A ⟶ B) [Mono i] {a : A ⟶ X} {f g : Ext i a}
    (h : Quot.mk Rel f = Quot.mk Rel g) : Rel f g := by
  let e := asIso (Subcomplex.toRange i)
  let q := (Subcomplex.range i).ι
  have ei : e.inv ≫ i = q := by
    rw [← cancel_epi e.hom,e.hom_inv_id_assoc]; rfl
  let m : Ext i a → Ext q (e.inv ≫ a) :=
    fun z => ⟨z.val,by rw [← ei,Category.assoc,z.property]⟩
  let t : Classes i a → Classes q (e.inv ≫ a) := Quot.map m (by
    rintro x y ⟨H,l,r,k⟩
    exact ⟨H,l,r,by rw [← ei,comp_whiskerRight,Category.assoc,k,← Category.assoc,
      whiskerRight_fst,Category.assoc]⟩)
  obtain ⟨H,l,r,k⟩ := rel_of_eq (f := m f) (g := m g) (congrArg t h)
  refine ⟨H,l,r,?_⟩
  change ((e.hom ≫ q) ▷ _) ≫ H = _
  rw [comp_whiskerRight,Category.assoc,k,← Category.assoc,whiskerRight_fst,
    Category.assoc,e.hom_inv_id_assoc]

lemma small_comp (i : A ⟶ B) [Mono i] (j : B ⟶ E) [Mono j] (a : A ⟶ X)
    (hi : Small.{v} (Classes i a)) (hj : ∀ b : B ⟶ X, Small.{v} (Classes j b)) :
    Small.{v} (Classes (i ≫ j) a) := by
  choose rep hr using fun z : Classes i a => Quot.mk_surjective z
  let forget (z : Classes i a) (g : Ext j (rep z).val) : Ext (i ≫ j) a :=
    ⟨g.val,by rw [Category.assoc,g.property,(rep z).property]⟩
  let p (z : Classes i a) : Classes j (rep z).val → Classes (i ≫ j) a :=
    Quot.map (forget z) (by
      rintro f g ⟨H,l,r,w⟩
      exact ⟨H,l,r,by rw [comp_whiskerRight,Category.assoc,w,← Category.assoc,
        whiskerRight_fst,Category.assoc,(rep z).property]⟩)
  have : ∀ z, Small.{v} (Classes j (rep z).val) := fun z => hj _
  apply small_of_surjective (f := fun z : Σ z, Classes j (rep z).val => p z.1 z.2)
  intro w
  induction w using Quot.inductionOn with
  | _ f =>
    let g : Ext i a := ⟨j ≫ f.val,by rw [← Category.assoc,f.property]⟩
    let z := Quot.mk Rel g
    obtain ⟨H,l,r,k⟩ := rel_mono i (g := g) (hr z)
    obtain ⟨K,e,t⟩ := extendHomotopy j f.val H r
    let d : Ext j (rep z).val := ⟨ι₀ ≫ K,by rw [← ι₀_comp_assoc,t,l]⟩
    refine ⟨⟨z,Quot.mk _ d⟩,?_⟩
    change Quot.mk Rel (forget z d) = _
    exact Quot.sound ⟨K,rfl,e,by rw [comp_whiskerRight,Category.assoc,t,k]⟩

lemma small_push {U : SSet.{u}} {t : A ⟶ B} {l : A ⟶ U} {r : B ⟶ E} {b : U ⟶ E}
    (s : IsPushout t l r b) [Mono l] (a : B ⟶ X)
    (h : Small.{v} (Classes l (t ≫ a))) : Small.{v} (Classes r a) := by
  let m (f : Ext r a) : Ext l (t ≫ a) :=
    ⟨b ≫ f.val,by rw [← Category.assoc,← s.w,Category.assoc,f.property]⟩
  choose rep hr using fun z : Classes r a => Quot.mk_surjective z
  apply small_of_injective (f := fun z => Quot.mk Rel (m (rep z)))
  intro z w e
  obtain ⟨H,p,q,k⟩ := rel_mono l e
  let u := s.map (tensorRight Δ[1])
  have c : (t ▷ Δ[1]) ≫ fst _ _ ≫ a = (l ▷ _) ≫ H := by
    rw [k,← Category.assoc,whiskerRight_fst,Category.assoc]
  let K := u.desc _ _ c
  have x : (r ▷ _) ≫ K = fst _ _ ≫ a := u.inl_desc _ _ _
  have y : (b ▷ _) ≫ K = H := u.inr_desc _ _ _
  rw [← hr z,← hr w]
  apply Quot.sound
  refine ⟨K,s.hom_ext ?_ ?_,s.hom_ext ?_ ?_,x⟩
  · rw [← ι₀_comp_assoc,x,(rep z).property]; rfl
  · rw [← ι₀_comp_assoc,y]; exact p
  · rw [← ι₁_comp_assoc,x,(rep w).property]; rfl
  · rw [← ι₁_comp_assoc,y]; exact q

open SSet.relativeCellComplexOfMono

lemma small_cells (i : A ⟶ B) (n : ℕ) [Small.{v} (Cell i n)]
    (h : Bounded.{u,v} X) (a : sigmaBoundary i n ⟶ X) :
    Small.{v} (Classes (l i n) a) := by
  let m (c : Cell i n) (f : Ext (l i n) a) : Ext ∂Δ[n].ι (c.ιSigmaBoundary ≫ a) :=
    ⟨c.ιSigmaStdSimplex ≫ f.val,by rw [← Category.assoc,← c.ι_l,Category.assoc,f.property]⟩
  have : ∀ c : Cell i n, Small.{v} (Classes ∂Δ[n].ι (c.ιSigmaBoundary ≫ a)) :=
    fun c => small_boundary h _
  choose rep hr using fun z : Classes (l i n) a => Quot.mk_surjective z
  apply small_of_injective (f := fun z c => Quot.mk Rel (m c (rep z)))
  intro z w e
  choose H p q k using fun c => rel_of_eq (f := m c (rep z)) (g := m c (rep w)) (congrFun e c)
  let co := isColimitCofanMkObjOfIsColimit (tensorRight Δ[1]) _ _ (coproductIsCoproduct
    (fun _ : Cell i n => (Δ[n] : SSet.{u})))
  let K := Cofan.IsColimit.desc co H
  have t (c : Cell i n) : (c.ιSigmaStdSimplex ▷ Δ[1]) ≫ K = H c := Cofan.IsColimit.fac co H c
  rw [← hr z,← hr w]
  apply Quot.sound
  refine ⟨K,?_,?_,?_⟩
  · apply Sigma.hom_ext
    intro c
    change c.ιSigmaStdSimplex ≫ _ = _
    rw [← ι₀_comp_assoc,t]; exact p c
  · apply Sigma.hom_ext
    intro c
    change c.ιSigmaStdSimplex ≫ _ = _
    rw [← ι₁_comp_assoc,t]; exact q c
  · apply Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit (tensorRight Δ[1])
      _ _ (coproductIsCoproduct (fun _ : Cell i n => (∂Δ[n] : SSet.{u}))))
    intro c
    change (c.ιSigmaBoundary ▷ _) ≫ _ = (c.ιSigmaBoundary ▷ _) ≫ _
    rw [← Category.assoc,← comp_whiskerRight,c.ι_l,comp_whiskerRight,Category.assoc,t,k,
      ← Category.assoc (c.ιSigmaBoundary ▷ _),whiskerRight_fst,Category.assoc]

omit [X.KanComplex] in
lemma small_iso (i : A ⟶ B) [IsIso i] (a : A ⟶ X) : Small.{v} (Classes i a) := by
  have : Subsingleton (Ext i a) :=
    ⟨fun f g => Subtype.ext ((cancel_epi i).mp (f.property.trans g.property.symm))⟩
  exact small_of_surjective (Quot.mk_surjective (r := Rel))

lemma small_finite [B.Finite] (D : B.Subcomplex) (h : Bounded.{u,v} X) (a : (D : SSet) ⟶ X) :
    Small.{v} (Classes D.ι a) := by
  let i := D.ι
  let K := skeletonOfMono i
  have le (n : ℕ) : D ≤ K n := by
    change D ≤ Subcomplex.range D.ι ⊔ _
    exact le_sup_of_le_left (fun _ z hz => ⟨⟨z,hz⟩,rfl⟩)
  have step (n : ℕ) : Small.{v} (Classes (Subcomplex.homOfLE (le n)) a) := by
    induction n with
    | zero =>
      have eq : D = K 0 := by simp [K,i]
      have : IsIso (Subcomplex.homOfLE (le 0)) := by
        change IsIso (Subcomplex.eqToIso eq).hom
        infer_instance
      exact small_iso _ _
    | succ n ih =>
      have : Finite (Cell i n) := Finite.of_injective (fun c : Cell i n =>
        (⟨c.simplex,c.nonDegenerate⟩ : B.nonDegenerate n))
        (fun x y h => Cell.ext (congrArg Subtype.val h))
      have : Mono (l i n) := by unfold l; infer_instance
      exact small_comp _ (r i n) a ih (fun b => small_push (isPushout i n) b (small_cells i n h _))
  obtain ⟨n,hn⟩ := B.hasDimensionLT_of_finite
  have eq : K n = ⊤ := by
    rw [Subcomplex.eq_top_iff_of_hasDimensionLT _ n]
    intro m hm x _
    exact skeleton_le_skeletonOfMono i _ _ (B.mem_skeleton x hm)
  let e := Subcomplex.eqToIso eq ≪≫ Subcomplex.topIso B
  exact small_comp _ e.hom a (step n) (fun b => small_iso _ b)

end GeoVolumeTwo.MotRelationsRank.Fillers

namespace GeoVolumeTwo.MotRelationsRankSimplices
open Mot Mot.MappingCore Mot.MappingUniversal MotMappingCore Pointwise Comparison
open MotMappingPointwise Border MonoidalClosed SSet MotRelationsRank
open scoped SSet.modelCategoryQuillen
variable {C D J T A B : SSet.{u}} {I : Type u}
set_option maxHeartbeats 600000

def Labels (R : I → I → Prop) : Prop :=
  ∃ L : Type u, Small.{v} L ∧ ∃ c : I → L, ∀ i j, c i = c j → R i j

/-- Count arrow families with constant endpoints, fixed on a subcomplex
and with prescribed projection. The parameter simplicial set is finite. -/
def Limited (p : C ⟶ D) (x y : Vertex C) : Prop :=
  ∀ {T : SSet.{u}} [T.Finite] (U : T.Subcomplex) {I : Type u} (o : I) (d : I → (T ⟶ Arr C)),
    (∀ i, d i ≫ src C = SSet.const x) → (∀ i, d i ≫ tgt C = SSet.const y) →
    (∀ i, U.ι ≫ d i = U.ι ≫ d o) → (∀ i, d i ≫ act p = d o ≫ act p) →
    Labels.{u,v} fun i j => ∃ H : T ⊗ Δ[1] ⟶ Arr C,
      ι₀ ≫ H = d i ∧ ι₁ ≫ H = d j ∧ H ≫ src C = SSet.const x ∧ H ≫ tgt C = SSet.const y ∧
      (U.ι ▷ _) ≫ H = fst _ _ ≫ U.ι ≫ d i ∧ H ≫ act p = fst _ _ ≫ d i ≫ act p

lemma terminalLimited [C.Quasicategory] {x y : Vertex C} (h : SmallMapping.{u,v} x y) :
    Limited.{u,v} (toUnit C) x y := by
  intro T _ U I o d l r k _
  have : (mappingSpace x y).KanComplex := mappingKan x y
  let m : I → (T ⟶ mappingSpace x y) := fun i =>
    pairOver (toUnit T) (d i) (end_condition.mpr (by
      rw [end_uncurry,end_uncurry,comp_const,comp_const]; exact ⟨l i,r i⟩))
  let a := U.ι ≫ m o
  let f : I → Fillers.Ext U.ι a := fun i => ⟨m i,over_ext rfl (k i)⟩
  refine ⟨_,Fillers.small_finite U h a,fun i => Quot.mk Fillers.Rel (f i),?_⟩
  intro i j e
  obtain ⟨H,s,t,w⟩ := Fillers.rel_of_eq (f := f i) (g := f j) e
  have b := condition H
  rw [end_uncurry,end_uncurry,comp_const,comp_const] at b
  let proj : mappingSpace x y ⟶ Arr C := second _ _
  refine ⟨H ≫ proj,by rw [← Category.assoc,s]; rfl,by rw [← Category.assoc,t]; rfl,
    b.1,b.2,?_,?_⟩
  · rw [← Category.assoc,w,Category.assoc,k]
    rfl
  · apply uncurry_injective
    exact SemiCartesianMonoidalCategory.toUnit_unique _ _

/-- Swapping the two parameters trades the new relative constraint for
a fixed restriction on the union product. -/
lemma limitedRel {p : C ⟶ D} {x y : Vertex C} (h : Limited.{u,v} p x y)
    [J.Finite] (K : J.Subcomplex) (q : Rel K.ι p) :
    Limited.{u,v} q.π (frozen J x) (frozen J y) := by
  let π : Mapping J C ⟶ q.pt := q.π
  change Limited π _ _
  intro T _ U I o d s t l r
  let g : q.pt ⟶ Mapping K C := q.fst
  let f : q.pt ⟶ Mapping J D := q.snd
  have eg : π ≫ g = (pre K.ι).app C := q.π_fst
  have ef : π ≫ f = (ihom J).map p := q.π_snd
  have same (i) : (K.ι ▷ T) ≫ swap (d i) = (K.ι ▷ T) ≫ swap (d o) := by
    rw [← swapPre,← swapPre,← eg,← actComp,← actComp,r]
  have fixed (i) : (K.unionProd U).ι ≫ swap (d i) = (K.unionProd U).ι ≫ swap (d o) := by
    apply (Subcomplex.unionProd.isPushout K U).hom_ext
    · rw [Subcomplex.unionProd.ι₁_ι_assoc,Subcomplex.unionProd.ι₁_ι_assoc,← swapLeft,← swapLeft,l]
    · rw [Subcomplex.unionProd.ι₂_ι_assoc,Subcomplex.unionProd.ι₂_ι_assoc,same]
  obtain ⟨L,sm,c,hc⟩ := h (K.unionProd U) o (fun i => swap (d i))
    (fun i => (swappedEnd _ _ _).mpr (s i)) (fun i => (swappedEnd _ _ _).mpr (t i)) fixed
    (fun i => by rw [← swapRight,← swapRight,← ef,← actComp,← actComp,r])
  refine ⟨L,sm,c,?_⟩
  intro i j e
  obtain ⟨H,a,b,u,v,w,z⟩ := hc i j e
  obtain ⟨E,hE⟩ := swapSurj ((α_ J T Δ[1]).inv ≫ H)
  refine ⟨E,swapInj ?_,swapInj ?_,(swappedEnd _ _ _).mp ?_,(swappedEnd _ _ _).mp ?_,swapInj ?_,?_⟩
  · rw [swapLeft,hE]; exact a
  · rw [swapLeft,hE]; exact b
  · rw [hE,Category.assoc,u,comp_const]
  · rw [hE,Category.assoc,v,comp_const]
  · rw [swapLeft,hE,swapLeft,swapLeft]
    have h₁ := congrArg ((Subcomplex.unionProd.ι₁ K U ▷ Δ[1]) ≫ ·) w
    rw [← comp_whiskerRight_assoc,Subcomplex.unionProd.ι₁_ι,← Category.assoc,
      whiskerRight_fst,Category.assoc,Subcomplex.unionProd.ι₁_ι_assoc] at h₁
    exact congrArg ((α_ J U.toSSet Δ[1]).inv ≫ ·) h₁
  · apply uncurry_injective
    apply q.hom_ext
    · change uncurry _ ≫ g = uncurry _ ≫ g
      rw [← uncurry_natural_right,← uncurry_natural_right]
      apply congrArg uncurry
      apply swapInj
      rw [actComp,eg,swapPre,hE,Category.assoc,actComp,eg,swapLeft,swapPre]
      have h₂ := congrArg ((Subcomplex.unionProd.ι₂ K U ▷ Δ[1]) ≫ ·) w
      rw [← comp_whiskerRight_assoc,Subcomplex.unionProd.ι₂_ι,← Category.assoc,
        whiskerRight_fst,Category.assoc,Subcomplex.unionProd.ι₂_ι_assoc] at h₂
      exact congrArg ((α_ K.toSSet T Δ[1]).inv ≫ ·) h₂
    · change uncurry _ ≫ f = uncurry _ ≫ f
      rw [← uncurry_natural_right,← uncurry_natural_right]
      apply congrArg uncurry
      apply swapInj
      rw [actComp,ef,swapRight,hE,Category.assoc,z,Category.assoc,actComp,ef,swapLeft,swapRight]
      rfl

def Moves (p : C ⟶ D) (i : A ⟶ B) (a b : B ⟶ C) : Prop :=
  ∃ H : B ⟶ Arr C, i ≫ H = i ≫ still a ∧ H ≫ src C = a ∧ H ≫ tgt C = b ∧
    H ≫ act p = still (a ≫ p)

def Count (n : ℕ) : Prop :=
  ∀ {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    {I : Type u} (o : I) (d : I → (Δ[n+1] ⟶ C)),
    (∀ i, ∂Δ[n+1].ι ≫ d i = ∂Δ[n+1].ι ≫ d o) → (∀ i, d i ≫ p = d o ≫ p) →
    Limited.{u,v} p ((∂Δ[n+1].ι ≫ d o).app _ (point 0))
      ((∂Δ[n+1].ι ≫ d o).app _ (point (Fin.last _))) →
    Labels.{u,v} fun i j => Moves p ∂Δ[n+1].ι (d i) (d j)

lemma countOne : Count.{u,v} 0 := by
  intro C D _ _ p _ I o d k l h
  let t (i : I) := curry ((ρ_ _).hom ≫ d i)
  have en (i : I) (j : Fin 2) : t i ≫ evalAt C 1 j =
      SSet.const ((∂Δ[1].ι ≫ d o).app _ (point j)) := by
    rw [← k i,← end_uncurry]
    unfold t
    rw [uncurry_curry,← Category.assoc,NatTrans.comp_app,ConcreteCategory.comp_apply,← const_comp]
    rfl
  obtain ⟨L,sm,c,hc⟩ := h ⊥ o t (fun i => en i 0) (fun i => en i 1)
    (fun _ => Subcomplex.isInitialBot.hom_ext _ _) (fun i => by
      apply uncurry_injective
      unfold t act
      rw [uncurry_natural_right,uncurry_natural_right,uncurry_curry,uncurry_curry,
        Category.assoc,l,Category.assoc])
  refine ⟨L,sm,c,?_⟩
  intro i j e
  obtain ⟨H,s,r,u,v,_,w⟩ := hc i j e
  let E := (λ_ Δ[1]).inv ≫ H
  let G := curry ((β_ _ _).hom ≫ uncurry E)
  refine ⟨G,?_,?_,?_,?_⟩
  · apply boundary.hom_ext
    intro m
    rw [boundary.ι_ι_assoc,boundary.ι_ι_assoc,stillPre]
    have aux (z : Fin 2) (eq : stdSimplex.δ m = SSet.const (stdSimplex.obj₀Equiv.symm z))
        (b : H ≫ evalAt C 1 z = SSet.const ((∂Δ[1].ι ≫ d o).app _ (point z))) :
        stdSimplex.δ m ≫ G = still (stdSimplex.δ m ≫ d i) := by
      rw [← k i] at b
      apply uncurry_injective
      unfold G still
      rw [uncurry_natural_left,uncurry_curry,uncurry_curry,eq]
      have q : atEnd z Δ[1] ≫ uncurry E =
          SSet.const ((∂Δ[1].ι ≫ d i).app _ (point z)) := by
        rw [end_uncurry,show E = (λ_ Δ[1]).inv ≫ H from rfl,Category.assoc,b,comp_const]
      rw [NatTrans.comp_app,ConcreteCategory.comp_apply,← const_comp] at q
      exact congrArg (fst Δ[1] Δ[0] ≫ ·) q
    fin_cases m
    · exact aux 1 stdSimplex.δ_zero_eq_const v
    · exact aux 0 stdSimplex.δ_one_eq_const u
  · rw [src,← end_uncurry]
    unfold G
    rw [uncurry_curry]
    have q := congrArg (fun f => (ρ_ Δ[1]).inv ≫ uncurry f) s
    dsimp only [t] at q
    rw [uncurry_natural_left,uncurry_curry,Iso.inv_hom_id_assoc] at q
    unfold E; rw [uncurry_natural_left]; exact q
  · rw [tgt,← end_uncurry]
    unfold G
    rw [uncurry_curry]
    have q := congrArg (fun f => (ρ_ Δ[1]).inv ≫ uncurry f) r
    dsimp only [t] at q
    rw [uncurry_natural_left,uncurry_curry,Iso.inv_hom_id_assoc] at q
    unfold E; rw [uncurry_natural_left]; exact q
  · apply uncurry_injective
    unfold G still act E
    rw [uncurry_natural_right,uncurry_curry,uncurry_curry,Category.assoc,
      ← uncurry_natural_right,Category.assoc,w]
    unfold t act
    rw [uncurry_natural_left,uncurry_natural_left,uncurry_natural_right,uncurry_curry]
    rfl

local notation "revEdge" => Pointwise.flip

/-- Lift the degenerate triangle on the common projection to the
relative internal hom. Its third side is constant on both constraints. -/
lemma cancelPaths [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (k : A ⟶ B) [Mono k] (a b : B ⟶ Arr C)
    (ha : Good ((revEdge B C 1).symm a)) (s : a ≫ src C = b ≫ src C)
    (l : k ≫ a = k ≫ b) (r : a ≫ act p = b ≫ act p) :
    Moves p k (a ≫ tgt C) (b ≫ tgt C) := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom k p
  let π : Mapping B C ⟶ q.pt := q.π
  have : InnerFibration π := SSet.innerFibration_pullbackObjObjπ q
  have : q.pt.Quasicategory := relInner _ p q
  let e := (revEdge B C 1).symm a
  let g := (revEdge B C 1).symm b
  have eq : π.app _ e = π.app _ g := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp,← SSet.yonedaEquiv_symm_comp]
    have p1 : π ≫ q.fst = (pre k).app C := q.π_fst
    have p2 : π ≫ q.snd = (ihom B).map p := q.π_snd
    apply q.hom_ext
    · rw [Category.assoc,Category.assoc,p1]
      apply SSet.yonedaEquiv.injective
      erw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      unfold e g
      exact (pre_flip k a).trans ((congrArg (revEdge A C 1).symm l).trans (pre_flip k b).symm)
    · rw [Category.assoc,Category.assoc,p2]
      apply SSet.yonedaEquiv.injective
      erw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      unfold e g
      erw [← flip_map,← flip_map]; exact congrArg _ r
  obtain ⟨t,u,v,w⟩ := relativeTwo π e g ha ((endpoint_iff b a 1 1).mpr s.symm)
    (q.pt.σ 1 (π.app _ e)) (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans eq)
  let z := revEdge B C 2 t
  have z2 : z ≫ edgeRestriction C 2 = a := by
    apply (revEdge _ _ 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply]; exact u
  have z1 : z ≫ edgeRestriction C 1 = b := by
    apply (revEdge _ _ 1).symm.injective
    rw [← face_flip,Equiv.symm_apply_apply]; exact v
  have w' : π.app _ t = π.app _ ((revEdge B C 2).symm (deg 1 a)) := by
    rw [w,flipDeg,σ_naturality_apply]
  have wl : k ≫ z = k ≫ deg 1 a := by
    apply (revEdge A C 2).symm.injective
    rw [← pre_flip,← pre_flip,Equiv.symm_apply_apply]
    have m := congrArg (q.fst.app _ ·) w'
    change (q.π ≫ q.fst).app _ _ = (q.π ≫ q.fst).app _ _ at m
    rw [q.π_fst] at m
    exact m
  have wr : z ≫ (ihom Δ[2]).map p = deg 1 a ≫ (ihom Δ[2]).map p := by
    apply (revEdge B D 2).symm.injective
    rw [flip_map,flip_map,Equiv.symm_apply_apply]
    have m := congrArg (q.snd.app _ ·) w'
    change (q.π ≫ q.snd).app _ _ = (q.π ≫ q.snd).app _ _ at m
    rw [q.π_snd] at m
    exact m
  have side : deg 1 a ≫ edgeRestriction C 0 = still (a ≫ tgt C)  := by
    apply uncurry_injective
    have eqd : stdSimplex.δ 0 ≫ stdSimplex.σ.{u} 1 =
        SSet.const (stdSimplex.const 1 1 _) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.objEquiv.injective
      decide
    rw [degFace,eqd,still,uncurry_curry,tgt,← end_uncurry,← Category.assoc]; rfl
  refine ⟨z ≫ edgeRestriction C 0,by rw [← Category.assoc,wl,Category.assoc,side],
    (faceEnds z).2.2.symm.trans (by rw [z2]),(faceEnds z).2.1.symm.trans (by rw [z1]),?_⟩
  rw [← stillPost,← side]
  unfold edgeRestriction act
  rw [Category.assoc,Category.assoc,pre_comm_ihom_map,← Category.assoc,← Category.assoc,wr]

lemma goodHorn {n : ℕ} [C.Quasicategory] (i : Fin (n+3))
    (H : Δ[n+2] ⟶ Arr C) (d : Δ[n+2] ⟶ C)
    (e : ∀ j, j ≠ i → stdSimplex.δ j ≫ H = stdSimplex.δ j ≫ still d) :
    Good ((revEdge _ C 1).symm H) := by
  have eq : Λ[n+2,i].ι ≫ H = Λ[n+2,i].ι ≫ still d := by
    apply SSet.horn.hom_ext
    intro j hj
    rw [← SSet.horn.yonedaEquiv_ι,← SSet.yonedaEquiv_comp,← SSet.yonedaEquiv_comp,SSet.horn.ι_ι_assoc,SSet.horn.ι_ι_assoc,e j hj]
  apply detect
  intro z
  let y : Vertex (Λ[n+2,i] : SSet) := ⟨z,by rw [horn_obj_zero]; trivial⟩
  have k : H.app _ z = (still d).app _ z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app eq _) y
  rw [eval_flip,k,stillVertex,frozenEq,comp_const]
  have w (x : Vertex C) : SSet.yonedaEquiv (SSet.const (X := Δ[1]) x) = C.σ 0 x := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply,← stdSimplex.σ_comp_yonedaEquiv_symm,yonedaEquiv_symm_zero,comp_const]
  rw [w]; exact goodConstant _ _

variable {n : ℕ}

lemma sameProjection {p : C ⟶ D} (q : Rel ∂Δ[1].ι p) (a b : A ⟶ Arr C)
    (l : a ≫ src C = b ≫ src C) (r : a ≫ tgt C = b ≫ tgt C) (w : a ≫ act p = b ≫ act p) :
    a ≫ (q.π : Arr C ⟶ q.pt) = b ≫ q.π := by
  let π : Arr C ⟶ q.pt := q.π
  let f : q.pt ⟶ Mapping bd C := q.fst
  let g : q.pt ⟶ Arr D := q.snd
  have u : π ≫ f = (pre ∂Δ[1].ι).app C := q.π_fst
  have v : π ≫ g = act p := q.π_snd
  apply q.hom_ext
  · change (a ≫ π) ≫ f = (b ≫ π) ≫ f
    rw [Category.assoc,Category.assoc,u]
    exact ((pairIff _ _ a).mpr ⟨l,r⟩).trans ((pairIff _ _ b).mpr ⟨rfl,rfl⟩).symm
  · change (a ≫ π) ≫ g = (b ≫ π) ≫ g
    rw [Category.assoc,Category.assoc,v,w]

lemma readProjection {p : C ⟶ D} (q : Rel ∂Δ[1].ι p) (a b : A ⟶ Arr C)
    (w : a ≫ (q.π : Arr C ⟶ q.pt) = b ≫ q.π) :
    a ≫ src C = b ≫ src C ∧ a ≫ tgt C = b ≫ tgt C ∧ a ≫ act p = b ≫ act p := by
  let π : Arr C ⟶ q.pt := q.π
  let f : q.pt ⟶ Mapping bd C := q.fst
  let g : q.pt ⟶ Arr D := q.snd
  have u : π ≫ f = (pre ∂Δ[1].ι).app C := q.π_fst
  have v : π ≫ g = act p := q.π_snd
  change a ≫ π = b ≫ π at w
  have k : a ≫ (pre ∂Δ[1].ι).app C = pairEnds (b ≫ src C) (b ≫ tgt C) := by
    rw [← u,← Category.assoc,w,Category.assoc,u]
    exact (pairIff _ _ b).mpr ⟨rfl,rfl⟩
  exact ⟨((pairIff _ _ a).mp k).1,((pairIff _ _ a).mp k).2,
    by rw [← v,← Category.assoc,w,Category.assoc]⟩

lemma hornPath [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (i : Fin (n+3)) (lo : 0 < i) (hi : i < Fin.last _)
    (a b : Δ[n+2] ⟶ C) (w : a ≫ p = b ≫ p)
    (e : ∂Δ[n+2].ι ≫ a = ∂Δ[n+2].ι ≫ b) :
    ∃ H : Δ[n+2] ⟶ Arr C, (∀ j, j ≠ i → stdSimplex.δ j ≫ H = stdSimplex.δ j ≫ still a) ∧
      H ≫ src C = a ∧ H ≫ tgt C = b ∧ H ≫ act p = still (a ≫ p) := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom ∂Δ[1].ι p
  let π : Arr C ⟶ q.pt := q.π
  let f : q.pt ⟶ Mapping bd C := q.fst
  let g : q.pt ⟶ Arr D := q.snd
  have : InnerFibration π := SSet.innerFibration_pullbackObjObjπ q
  have l : π ≫ f = (pre ∂Δ[1].ι).app C := q.π_fst
  have r : π ≫ g = act p := q.π_snd
  have u : pairEnds a b ≫ (ihom bd).map p = still (a ≫ p) ≫ (pre ∂Δ[1].ι).app D := by
    rw [pairPost,w]
    exact ((pairIff _ _ _).mpr ⟨stillEnd _ _,stillEnd _ _⟩).symm
  let z := q.isPullback.lift _ _ u
  have z₁ : z ≫ f = pairEnds a b := q.isPullback.lift_fst _ _ _
  have z₂ : z ≫ g = still (a ≫ p) := q.isPullback.lift_snd _ _ _
  have s : (∂Δ[n+2].ι ≫ still a) ≫ π = ∂Δ[n+2].ι ≫ z := by
    apply q.hom_ext
    · change _ ≫ f = _ ≫ f
      rw [Category.assoc,l,Category.assoc _ z,z₁,pairPre,← e,stillPre]
      exact (pairIff _ _ _).mpr ⟨stillEnd _ _,stillEnd _ _⟩
    · change _ ≫ g = _ ≫ g
      rw [Category.assoc,r,Category.assoc _ z,z₂,Category.assoc,stillPost]
  have le : (Λ[n+2,i] : Δ[n+2].Subcomplex) ≤ ∂Δ[n+2] := by
    intro m x hx surj
    apply hx
    rw [Set.range_eq_univ.mpr surj,Set.univ_union]
  let j := Subcomplex.homOfLE le
  have : HasLiftingProperty Λ[n+2,i].ι π := mem_innerFibrations π _ ⟨i,lo,hi⟩
  have sq : CommSq (Λ[n+2,i].ι ≫ still a) Λ[n+2,i].ι π z := by
    constructor
    exact (Category.assoc _ _ _).trans (congrArg (j ≫ ·) ((Category.assoc _ _ _).symm.trans s))
  have k : sq.lift ≫ (pre ∂Δ[1].ι).app C = pairEnds a b := by
    rw [← l,← Category.assoc,sq.fac_right,z₁]
  refine ⟨sq.lift,?_,((pairIff _ _ _).mp k).1,((pairIff _ _ _).mp k).2,
    by rw [← r,← Category.assoc,sq.fac_right,z₂]⟩
  intro m hm
  rw [← SSet.horn.ι_ι i m hm,Category.assoc,sq.fac_left,Category.assoc]

lemma normalizeFace [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (i : Fin (n+3)) (hi : i < Fin.last _) (a : Δ[n+2] ⟶ C)
    (H : Δ[n+2] ⟶ Arr C) (e : ∀ j, j ≠ i → stdSimplex.δ j ≫ H = stdSimplex.δ j ≫ still a)
    (q : Rel ∂Δ[1].ι p) (F : Δ[n+1] ⟶ Arr C)
    (k : ∂Δ[n+1].ι ≫ F = ∂Δ[n+1].ι ≫ stdSimplex.δ i ≫ still a)
    (m : Moves q.π ∂Δ[n+1].ι (stdSimplex.δ i ≫ H) F) :
    ∃ Z : Δ[n+2] ⟶ Arr C, (∀ j, j ≠ i → stdSimplex.δ j ≫ Z = stdSimplex.δ j ≫ still a) ∧
      stdSimplex.δ i ≫ Z = F ∧ Z ≫ src C = H ≫ src C ∧ Z ≫ tgt C = H ≫ tgt C ∧
      Z ≫ act p = H ≫ act p := by
  let π : Arr C ⟶ q.pt := q.π
  have : InnerFibration π := SSet.innerFibration_pullbackObjObjπ q
  have : q.pt.Quasicategory := relInner _ p q
  obtain ⟨b,l,r⟩ := splice i (still a) F k
  obtain ⟨t,h,s,u,w⟩ := m
  obtain ⟨Z,zz,zk⟩ := replaceFace π i hi.ne H b (fun j hj => (e j hj).trans (r j hj).symm)
    t h s (u.trans l.symm) (by rw [← Category.assoc]; exact w)
  have z (j) : stdSimplex.δ j ≫ Z = boundary.ι j ≫ b := by
    rw [← zz,boundary.ι_ι_assoc]
  exact ⟨Z,fun j hj => (z j).trans (r j hj),(z i).trans l,readProjection q Z H zk⟩

theorem count (n : ℕ) : Count.{u,v} n := by
  induction n with
  | zero => exact countOne
  | succ n ih =>
    intro C D _ _ p _ I o d k l h
    let i : Fin (n+3) := 1
    have hi : i < Fin.last _ := by simp [i,Fin.lt_def]
    choose H e s t w using fun j => hornPath p i (by simp [i]) hi (d o) (d j)
      (l j).symm (k j).symm
    let q := Functor.PullbackObjObj.ofHasPullback internalHom ∂Δ[1].ι p
    let π : Arr C ⟶ q.pt := q.π
    have : InnerFibration π := SSet.innerFibration_pullbackObjObjπ q
    have : q.pt.Quasicategory := relInner _ p q
    let F (j : I) := stdSimplex.δ i ≫ H j
    have fixed (j) : ∂Δ[n+1].ι ≫ F j = ∂Δ[n+1].ι ≫ stdSimplex.δ i ≫ still (d o) := by
      have z := endVertex i (H j) (∂Δ[n+2].ι ≫ still (d o)) (fun m hm => by
        rw [boundary.ι_ι_assoc,e j m hm])
      rw [boundary.ι_ι_assoc] at z
      exact z
    have proj (j) : F j ≫ π = F o ≫ π := by
      apply sameProjection q
      · unfold F; rw [Category.assoc,Category.assoc,s,s]
      · unfold F; rw [Category.assoc,Category.assoc,t,t,← boundary.ι_ι i,Category.assoc,Category.assoc,k]
      · unfold F; rw [Category.assoc,Category.assoc,w,w]
    have lim : Limited.{u,v} π ((∂Δ[n+1].ι ≫ F o).app _ (point 0))
        ((∂Δ[n+1].ι ≫ F o).app _ (point (Fin.last _))) := by
      rw [fixed,← boundary.ι_ι i,Category.assoc (boundary.ι i),← Category.assoc,
        NatTrans.comp_app,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,
        pointByFace,pointByFace,Fin.succAbove_ne_last_last hi.ne,stillPre,stillVertex,stillVertex]
      exact limitedRel h _ q
    obtain ⟨L,sm,c,hc⟩ := ih π o F (fun j => (fixed j).trans (fixed o).symm) proj lim
    refine ⟨L,sm,c,?_⟩
    intro j m eq
    obtain ⟨Z,ez,fz,sz,tz,wz⟩ := normalizeFace p i hi (d o) (H j) (e j) q (F m)
      (fixed m) (hc j m eq)
    have same : ∂Δ[n+2].ι ≫ Z = ∂Δ[n+2].ι ≫ H m := by
      apply SSet.boundary.hom_ext
      intro b
      rw [boundary.ι_ι_assoc,boundary.ι_ι_assoc]
      by_cases hb : b = i
      · subst b; exact fz
      rw [ez b hb,e m b hb]
    have move := cancelPaths p ∂Δ[n+2].ι Z (H m) (goodHorn i Z (d o) ez)
      (by rw [sz,s,s]) same (by rw [wz,w,w])
    rw [tz,t,t] at move
    exact move

/-- Small representatives for extensions of a fixed boundary. The homotopy
is directed from each given extension to its representative. -/
theorem representatives (C : SSet.{u}) [C.Quasicategory] (n : ℕ)
    (a : (∂Δ[n+1] : SSet) ⟶ C)
    (h : SmallMapping.{u,v} (a.app _ (point 0)) (a.app _ (point (Fin.last _)))) :
    ∃ S : Set (Δ[n+1] ⟶ C), Small.{v} S ∧
      (∀ g ∈ S, ∂Δ[n+1].ι ≫ g = a) ∧
      ∀ f : Δ[n+1] ⟶ C, ∂Δ[n+1].ι ≫ f = a →
        ∃ g ∈ S, ∃ H : Δ[n+1] ⊗ Δ[1] ⟶ C,
          ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ (∂Δ[n+1].ι ▷ _) ≫ H = fst _ _ ≫ a := by
  classical
  let I := Fillers.Ext ∂Δ[n+1].ι a
  by_cases ex : Nonempty I
  · let o := ex.some
    have : InnerFibration (toUnit C) :=
      (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
    have : (𝟙_ SSet.{u}).KanComplex := Pointwise.unitKan
    obtain ⟨L,sm,c,hc⟩ := count.{u,v} n (toUnit C) o (fun j => j.val)
      (fun j => j.property.trans o.property.symm)
      (fun _ => SemiCartesianMonoidalCategory.toUnit_unique _ _)
      (by rw [o.property]; exact terminalLimited h)
    let r (z : Set.range c) : I := z.property.choose
    let g (z : Set.range c) := (r z).val
    refine ⟨Set.range g,inferInstance,?_,?_⟩
    · rintro _ ⟨z,rfl⟩
      exact (r z).property
    intro f hf
    let j : I := ⟨f,hf⟩
    let z : Set.range c := ⟨c j,j,rfl⟩
    obtain ⟨H,k,s,t,_⟩ := hc j (r z) z.property.choose_spec.symm
    refine ⟨g z,⟨z,rfl⟩,(β_ _ _).hom ≫ uncurry H,?_,?_,?_⟩
    · rw [src,← end_uncurry] at s; exact s
    · rw [tgt,← end_uncurry] at t; exact t
    · have l := congrArg uncurry k
      rw [uncurry_natural_left,stillPre,j.property,still,uncurry_curry] at l
      exact congrArg ((β_ Δ[1] (∂Δ[n+1] : SSet)).inv ≫ ·) l
  · refine ⟨∅,inferInstance,by simp,fun f hf => ?_⟩
    exact (ex ⟨⟨f,hf⟩⟩).elim

end GeoVolumeTwo.MotRelationsRankSimplices
