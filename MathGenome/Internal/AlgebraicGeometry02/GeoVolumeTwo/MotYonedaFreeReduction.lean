import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreeReduction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMapping
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u v w
namespace GeoVolumeTwo.MotYonedaFree
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion

open MonoidalClosed GeoVolumeTwo.MotMappingCore
variable {A C J : SSet.{u}}
open GeoVolumeTwo.MotMappingExistence SSet
open GeoVolumeTwo.MotKan GeoVolumeTwo.MotMappingEnriched
open scoped SSet.modelCategoryQuillen
open Diagram
section Restriction
open Limits HomotopicalAlgebra Pointwise Pointwise.Comparison
open GeoVolumeTwo.MotMappingPointwise
open SSet.HomotopyCategory

lemma contractibleIso (h : Contractible A) (x y : Vertex A) :
    Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) := by
  have ht : Kan.Trivial (terminal.from A) := by
    apply (MotKan.boundary _).mp
    intro n
    refine ⟨fun {a _} _ => ?_⟩
    obtain ⟨b,hb⟩ := h n a
    exact ⟨⟨b,hb,by subsingleton⟩⟩
  have : A.KanComplex := (isFibrant_iff _).mpr (trivialFib _ ht)
  obtain ⟨a,s,t⟩ := connect h (SSet.const x) (SSet.const y)
  let e := edgeOf a s t
  have := (good_iff e).mp (kanGood A _)
  exact ⟨asIso (homMk e)⟩

lemma trivialExponential (p : A ⟶ C) (hp : Kan.Trivial p) (J : SSet.{u}) :
    Kan.Trivial ((ihom J).map p) := by
  intro T U i hi
  have : Mono i := hi
  have : Mono (J ◁ i) := by
    constructor
    intro V f g e
    apply CartesianMonoidalCategory.hom_ext
    · exact congrArg (· ≫ CartesianMonoidalCategory.fst J U) e
    · apply (cancel_mono i).mp
      exact congrArg (· ≫ CartesianMonoidalCategory.snd J U) e
  have : HasLiftingProperty (J ◁ i) p := hp _ (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨fun {a b} w => ?_⟩
  have sq : CommSq (uncurry a) (J ◁ i) p (uncurry b) := by
    constructor
    rw [← uncurry_natural_right, ← uncurry_natural_left, w.w]
  exact ⟨⟨curry sq.lift, by rw [← curry_natural_left, sq.fac_left, curry_uncurry],
    by rw [← curry_natural_right, sq.fac_right, curry_uncurry]⟩⟩

lemma equivalentOver (p : A ⟶ C) (hp : Kan.Trivial p) (a b : J ⟶ A)
    (h : a ≫ p = b ≫ p) : NaturallyEquivalent a b := by
  let q := (ihom J).map p
  have ht := trivialExponential p hp J
  have := trivialFib q ht
  let x := Named (b ≫ p)
  have hc := ((MotKan.fibers q).2.mp ((MotKan.boundary _).mpr ht)) x
  have lift (d : J ⟶ A) (hd : d ≫ p = b ≫ p) :
      q.app _ (Named d) = (SSet.const (X := 𝟙_ SSet) x).app _ PUnit.unit := by
    rw [MappingUniversal.constVertex]
    have e : name d ≫ q = name (b ≫ p) := by
      unfold q name
      rw [← curry_natural_right, Category.assoc, hd]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) PUnit.unit
  obtain ⟨i⟩ := contractibleIso hc ⟨(Named a, PUnit.unit),lift a h⟩
    ⟨(Named b,PUnit.unit),lift b rfl⟩
  exact ⟨(mapHomotopyCategory (first q (SSet.const x))).mapIso i⟩

theorem categoricalOfTrivial (p : A ⟶ C) (hp : Kan.Trivial p) : CategoricalEquivalence p := by
  have : HasLiftingProperty (initial.to C) p :=
    hp _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (initial.to A) (initial.to C) p (𝟙 C) := ⟨by simp⟩
  refine ⟨sq.lift,equivalentOver p hp _ _ ?_, ?_⟩
  · rw [Category.assoc,sq.fac_right,Category.comp_id,Category.id_comp]
  · rw [sq.fac_right]
    exact ⟨Iso.refl _⟩
end Restriction

/-- A sufficient extension criterion for free cocompletion. For a model
where j is an inclusion, these are the relative extension problems for
left Kan extensions, including all higher transformation simplices. -/
def ExtendsAlong (j : A ⟶ C) (E : SSet.{u}) : Prop :=
      ∀ (n : ℕ) (a : C ⊗ (∂Δ[n] : SSet) ⟶ E) (b : A ⊗ Δ[n] ⟶ E),
      (∀ t : Vertex (∂Δ[n] : SSet), preserves.{v,u} ((curry a).app _ t)) →
      (j ▷ (∂Δ[n] : SSet)) ≫ a = (A ◁ ∂Δ[n].ι) ≫ b →
      ∃ d : C ⊗ Δ[n] ⟶ E, (C ◁ ∂Δ[n].ι) ≫ d = a ∧ (j ▷ Δ[n]) ≫ d = b ∧
        ∀ t : Vertex (Δ[n] : SSet), preserves.{v,u} ((curry d).app _ t)

theorem freeOfExtensions (j : A ⟶ C)
    (extendFamilies : ∀ (E : SSet.{u}) [E.Quasicategory], HasSmallColimits.{u,v} E →
      ExtendsAlong.{u,v} j E) :
    free.{v,u} j := by
  intro E _ h
  let L := colimitFunctors.{v,u} C E
  apply categoricalOfTrivial
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a b} w => ?_⟩
  have hv (t : Vertex (∂Δ[n] : SSet)) :
      preserves.{v,u} ((curry (uncurry (a ≫ L.ι))).app _ t) := by
    rw [curry_uncurry]
    have h' := (a.app _ t).property (𝟙 _)
    rw [CategoryTheory.Functor.map_id] at h'
    exact h'
  have eq : (j ▷ (∂Δ[n] : SSet)) ≫ uncurry (a ≫ L.ι) =
      (A ◁ ∂Δ[n].ι) ≫ uncurry b := by
    rw [← uncurry_pre_app, ← uncurry_natural_left, Category.assoc, w.w]
  obtain ⟨d,hd,hj,hv'⟩ := extendFamilies E h n _ _ hv eq
  let l : Δ[n] ⟶ (L : SSet) := {
    app m := ↾fun x => ⟨(curry d).app m x, by
      intro i
      rw [← NatTrans.naturality_apply]
      exact hv' _⟩
    naturality := by
      intro k m i
      ext x
      apply Subtype.ext
      exact NatTrans.naturality_apply (curry d) i x }
  have hl : l ≫ L.ι = curry d := rfl
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply (cancel_mono L.ι).mp
    rw [Category.assoc, hl, ← curry_natural_left, hd, curry_uncurry]
  · change l ≫ L.ι ≫ _ = _
    apply uncurry_injective
    rw [← Category.assoc, hl, uncurry_pre_app, uncurry_curry, hj]

section Comparison
open GeoVolumeTwo.MotMappingPointwise.Family
variable {D E : SSet.{u}}

lemma namedPost (f : A ⟶ C) (g : C ⟶ D) :
    ((ihom A).map g).app _ (Named f) = Named (f ≫ g) := by
  have h : name f ≫ (ihom A).map g = name (f ≫ g) := by
    rw [name, ← curry_natural_right, Category.assoc]; rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

lemma namedPre (f : A ⟶ C) (g : C ⟶ D) :
    ((MonoidalClosed.pre f).app D).app _ (Named g) = Named (f ≫ g) := by
  have h : name g ≫ (MonoidalClosed.pre f).app D = name (f ≫ g) := by
    apply uncurry_injective
    rw [uncurry_pre_app,name,name,uncurry_curry,uncurry_curry]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

lemma transportIso (p : A ⟶ C) {x y : Vertex A} (h : Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)) :
    Nonempty (SSet.HomotopyCategory.mk (p.app _ x) ≅ SSet.HomotopyCategory.mk (p.app _ y)) :=
  ⟨(mapHomotopyCategory p).mapIso h.some⟩

lemma whisker {f g : A ⟶ C} (h : NaturallyEquivalent f g) (a : J ⟶ A) (b : C ⟶ D) :
    NaturallyEquivalent (a ≫ f ≫ b) (a ≫ g ≫ b) := by
  unfold NaturallyEquivalent
  rw [← namedPre, ← namedPre a (g ≫ b), ← namedPost, ← namedPost g b]
  exact transportIso ((MonoidalClosed.pre a).app D) (transportIso ((ihom A).map b) h)

lemma catComp {f : A ⟶ C} {g : C ⟶ D} (hf : CategoricalEquivalence f)
    (hg : CategoricalEquivalence g) : CategoricalEquivalence (f ≫ g) := by
  obtain ⟨i,l,r⟩ := hf
  obtain ⟨k,s,t⟩ := hg
  refine ⟨k ≫ i, ?_, ?_⟩
  · have h := whisker s f i
    rw [Category.id_comp,Category.assoc] at h
    rw [Category.assoc]
    exact ⟨h.some ≪≫ l.some⟩
  · have h := whisker r k g
    rw [Category.id_comp,Category.assoc] at h
    rw [Category.assoc]
    exact ⟨h.some ≪≫ t.some⟩

def preFamily (A C E : SSet.{u}) :
    Mapping A C ⟶ Mapping (Mapping C E) (Mapping A E) :=
  curry (cross ((ihom A).map (turn (𝟙 (Mapping C E)))))

lemma preFamily_named (f : A ⟶ C) (E : SSet.{u}) :
    (preFamily A C E).app _ (Named f) = Named ((MonoidalClosed.pre f).app E) := by
  have h : name f ≫ preFamily A C E = name ((MonoidalClosed.pre f).app E) := by
    apply uncurry_injective
    rw [preFamily,uncurry_natural_left,uncurry_curry,← crossPre]
    apply uncurry_injective
    rw [cross,uncurry_curry,uncurry_natural_right,name,uncurry_curry,
      uncurry_natural_left,turn,uncurry_curry,name,uncurry_curry,uncurry_natural_left]
    conv_rhs => rw [← Category.id_comp ((MonoidalClosed.pre f).app E), uncurry_pre_app]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

lemma preEquiv {f g : A ⟶ C} (h : NaturallyEquivalent f g) (E : SSet.{u}) :
    NaturallyEquivalent ((MonoidalClosed.pre f).app E) ((MonoidalClosed.pre g).app E) := by
  unfold NaturallyEquivalent
  rw [← preFamily_named, ← preFamily_named g]
  exact transportIso (preFamily A C E) h

lemma catPre {f : A ⟶ C} (h : CategoricalEquivalence f) (E : SSet.{u}) :
    CategoricalEquivalence ((MonoidalClosed.pre f).app E) := by
  obtain ⟨g,l,r⟩ := h
  refine ⟨(MonoidalClosed.pre g).app E, ?_, ?_⟩
  · simpa only [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app] using preEquiv r E
  · simpa only [pre_map,pre_id,NatTrans.comp_app,NatTrans.id_app] using preEquiv l E

theorem freeComp {q : A ⟶ C} {i : C ⟶ D} (hq : CategoricalEquivalence q)
    (hi : free.{v,u} i) : free.{v,u} (q ≫ i) := by
  intro E _ h
  rw [pre_map,NatTrans.comp_app,← Category.assoc]
  exact catComp (hi E h) (catPre hq E)

end Comparison

section Image
open GeoVolumeTwo.MotMappingPointwise Border MappingUniversal Pointwise
open Pointwise.Comparison SSet.HomotopyCategory CartesianMonoidalCategory

lemma onPart {P : Vertex A → Prop} (x : Vertex (fullPart A P : SSet)) : P x.val := by
  have h := x.property (𝟙 _)
  rwa [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at h

def intoPart {P : Vertex A → Prop} (f : J ⟶ A) (h : ∀ x : Vertex J, P (f.app _ x)) :
    J ⟶ (fullPart A P : SSet) where
  app m := ↾fun x => ⟨f.app m x, by
    intro i
    rw [← NatTrans.naturality_apply]
    exact h _⟩
  naturality := by
    intro m n a
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply f a x

lemma localTrivial [A.Quasicategory] [C.Quasicategory] (p : A ⟶ C) [InnerFibration p]
    (P : Vertex A → Prop) (v : Vertex C → Vertex A)
    (hv : ∀ x, p.app _ (v x) = x) (hp : ∀ x, P (v x))
    (hl : ∀ x y, P x → P y → Local p x y) :
    Kan.Trivial ((fullPart A P).ι ≫ p) := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a b} w => ?_⟩
  classical
  let S : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  let f := a ≫ (fullPart A P).ι
  let r (x : Vertex Δ[n]) := if h : x ∈ S.obj _ then f.app _ ⟨x,h⟩ else v (b.app _ x)
  have hr (x : Vertex Δ[n]) : P (r x) := by
    unfold r
    split
    · exact onPart (a.app _ _)
    · exact hp _
  have hs (x : Vertex (S : SSet)) : f.app _ x = r x.val := by
    unfold r; rw [dite_eq_left x.property]; rfl
  have e : f ≫ p = S.ι ≫ b := by unfold f; rw [Category.assoc]; exact w.w
  have he (x : Vertex Δ[n]) : p.app _ (r x) = b.app _ x := by
    unfold r
    split
    · rename_i h
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) (⟨x,h⟩ : Vertex (S : SSet))
    · exact hv _
  obtain ⟨z,s,t,k⟩ := relativeLift p b S f e r he hs
    (fun _ _ _ => hl _ _ (hr _) (hr _))
  let d := intoPart (P := P) z (by intro x; rw [k]; exact hr _)
  refine ⟨⟨d,?_,s⟩⟩
  apply (cancel_mono (fullPart A P).ι).mp
  rw [Category.assoc]
  exact t

lemma frozenEquiv {f g : A ⟶ C} [C.Quasicategory] (e : A ⟶ Arr C)
    (s : e ≫ src C = f) (t : e ≫ tgt C = g)
    (h : ∀ x : Vertex A, e.app _ x = frozen Δ[1] (f.app _ x)) :
    NaturallyEquivalent f g := by
  have z (a : A ⟶ C) : flip A C 0 (Named a) = a ≫ diagonal Δ[0] C := by
    rw [flip_def,yonedaEquiv_symm_zero,constName,uncurry_natural_left,name,uncurry_curry]
    apply uncurry_injective
    rw [uncurry_curry,uncurry_natural_left,diagonal,uncurry_curry]
    rfl
  let d : Edge (Named f) (Named g) := Edge.mk ((flip A C 1).symm e)
    (by apply (flip A C 0).injective; rw [flip_ends,z,← Category.assoc]; exact congrArg (· ≫ _) s)
    (by apply (flip A C 0).injective; rw [flip_ends,z,← Category.assoc]; exact congrArg (· ≫ _) t)
  have : IsIso (homMk d) := by
    apply (MotMappingCore.pointwiseIso _).mpr
    intro x
    apply (good_iff (d.map (evaluate C x))).mp
    change Good ((evaluate C x).app _ ((flip A C 1).symm e))
    rw [eval_flip,h,frozenEq,comp_const]
    have k := readIdent (f.app _ x)
    rw [readSimplex,ident,uncurry_curry,comp_const] at k
    rw [k]
    exact goodConstant _ _
  exact ⟨asIso (homMk d)⟩

lemma identityUniversal [A.Quasicategory] [C.Quasicategory] (j : A ⟶ C)
    (hj : fullyFaithful j) (a : Vertex (Frame 0 j))
    (he : Frame.proj.app _ a = j.app _ (Frame.tip.app _ a))
    (hl : Frame.line.app _ a = frozen Δ[1] (Frame.proj.app _ a)) :
    Universal 0 (Frame.pin a) := by
  apply initialOfComparison (Frame.proj.app _ a) j (Frame.pin a)
  intro y
  unfold MappingUniversal.inc fiberAt
  rw [constVertex]
  change ∃ (e : mappingSpace (Frame.tip.app _ a) y ⟶
      mappingSpace (Frame.proj.app _ a) (j.app _ y))
    (t : mappingSpace (Frame.tip.app _ a) y ⟶ Tri C),
    Mot.WeakEquivalence e ∧ t ≫ edgeRestriction C 2 = SSet.const (Frame.line.app _ a) ∧
    t ≫ edgeRestriction C 0 = forgetEndpoints _ _ ≫ act j ∧
    t ≫ edgeRestriction C 1 = e ≫ forgetEndpoints _ _
  rw [hl,he]
  obtain ⟨e,d,h⟩ := hj (Frame.tip.app _ a) y
  let b := e ≫ forgetEndpoints _ _
  refine ⟨e,deg 0 b,h,?_,(degId 0 b 0 (.inl rfl)).trans d,degId 0 b 1 (.inr rfl)⟩
  rw [degOther 0 b 2 (.inl ⟨rfl,rfl⟩)]
  apply uncurry_injective
  rw [uncurry_curry,frozenEq]
  change snd _ _ ≫ (e ≫ forgetEndpoints _ _) ≫ src C = _
  rw [(mem e).1,comp_const]

theorem categoricalOfSurjective [A.Quasicategory] [C.Quasicategory] (j : A ⟶ C)
    (hj : fullyFaithful j) (hs : Function.Surjective (j.app (op ⦋0⦌))) :
    CategoricalEquivalence j := by
  obtain ⟨a,ap,atip,al⟩ := Frame.make 0 j j (𝟙 A) (still j) (stillEnd j 0)
    (by rw [Category.id_comp]; exact stillEnd j 1)
  let p : Frame 0 j ⟶ C := Frame.proj
  let P (x : Vertex (Frame 0 j)) := p.app _ x = j.app _ (Frame.tip.app _ x) ∧
    Frame.line.app _ x = frozen Δ[1] (p.app _ x)
  have vertex (x : Vertex A) : p.app _ (a.app _ x) = j.app _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app ap _) x
  have ha (x : Vertex A) : P (a.app _ x) := by
    have ht : Frame.tip.app _ (a.app _ x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app atip _) x
    have hl : Frame.line.app _ (a.app _ x) = (still j).app _ x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app al _) x
    unfold P
    rw [ht,hl,stillVertex,vertex]
    exact ⟨rfl,rfl⟩
  choose r hr using hs
  have : InnerFibration p := Frame.inner 0 j
  let H := fullPart _ P
  let q := H.ι ≫ p
  have tq : Kan.Trivial q := localTrivial p P (fun x => a.app _ (r x))
    (fun x => (vertex _).trans (hr x)) (fun x => ha _)
    (fun x y hx _ => Frame.localOfUniversal x y (identityUniversal j hj x hx.1 hx.2))
  have : HasLiftingProperty (Limits.initial.to C) q :=
    tq _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (Limits.initial.to (H : SSet)) (Limits.initial.to C) q (𝟙 C) := ⟨by simp⟩
  let z := sq.lift ≫ H.ι
  let i := z ≫ Frame.tip
  have zp : z ≫ p = 𝟙 C := by unfold z; rw [Category.assoc]; exact sq.fac_right
  refine ⟨i, ?_, ?_⟩
  · have h := equivalentOver q tq (j ≫ sq.lift) (intoPart (P := P) a ha)
      (by rw [Category.assoc,sq.fac_right,Category.comp_id]; exact ap.symm)
    have k := whisker h (𝟙 A) (H.ι ≫ Frame.tip)
    rw [Category.id_comp,Category.id_comp,Category.assoc,← Category.assoc (intoPart a ha)] at k
    change NaturallyEquivalent (j ≫ sq.lift ≫ H.ι ≫ Frame.tip) (a ≫ Frame.tip) at k
    rw [atip] at k
    unfold i z
    rw [Category.assoc]
    exact k
  · have h := frozenEquiv (z ≫ Frame.line) (Frame.sides z).1 (Frame.sides z).2
      (fun x => (onPart (P := P) (sq.lift.app _ x)).2)
    change NaturallyEquivalent (z ≫ p) (i ≫ j) at h
    rw [zp] at h
    exact ⟨h.some.symm⟩

lemma fullQuasi [A.Quasicategory] (P : Vertex A → Prop) :
    (fullPart A P : SSet).Quasicategory := by
  constructor
  intro n i a l r
  obtain ⟨b,h⟩ := Quasicategory.hornFilling l r (a ≫ (fullPart A P).ι)
  have hb (x : Vertex Δ[n+2]) : P (b.app _ x) := by
    let y : Vertex (Λ[n+2,i] : SSet) := ⟨x,by rw [horn_obj_zero]; trivial⟩
    have e : (a.app _ y).val = b.app _ x :=
      by have ht := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y; exact ht
    rw [← e]
    exact onPart _
  refine ⟨intoPart b hb,?_⟩
  apply (cancel_mono (fullPart A P).ι).mp
  rw [Category.assoc]
  exact h

open GeoVolumeTwo.Mot.MappingCore

lemma vertexOfArrow {P : Vertex C → Prop} {x y : Vertex C} (hx : P x) (hy : P y)
    (e : A ⟶ Arr C) (s : e ≫ src C = SSet.const x) (t : e ≫ tgt C = SSet.const y)
    (z : Vertex (Δ[1] ⊗ A)) : P ((uncurry e).app _ z) := by
  have aux (i : Fin 2) (u : Vertex C) (hu : P u)
      (h : e ≫ evalAt C 1 i = SSet.const u) (k : stdSimplex.obj₀Equiv z.1 = i) :
      P ((uncurry e).app _ z) := by
    have a : (MappingCore.atEnd i A).app _ z.2 = z := by
      refine Prod.ext ?_ rfl
      change (SSet.const (X := A) (stdSimplex.const 1 i _)).app _ z.2 = z.1
      rw [constVertex]
      apply stdSimplex.obj₀Equiv.injective
      exact k.symm
    rw [← end_uncurry] at h
    have q := ConcreteCategory.congr_hom (NatTrans.congr_app h _) z.2
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,a,constVertex] at q
    rwa [q]
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (stdSimplex.obj₀Equiv z.1) with h|h
  · exact aux 0 x hx s h
  · exact aux 1 y hy t h

lemma fullMapping (P : Vertex C → Prop) (x y : Vertex (fullPart C P : SSet)) :
    ∃ i : mappingSpace x.val y.val ≅ mappingSpace x y,
      (i.hom ≫ forgetEndpoints x y) ≫ act (fullPart C P).ι = forgetEndpoints x.val y.val := by
  let p := (fullPart C P).ι
  let e := forgetEndpoints x.val y.val
  have se : e ≫ src C = SSet.const x.val := by simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace x.val y.val))).1
  have te : e ≫ tgt C = SSet.const y.val := by simpa only [Category.id_comp] using (mem (𝟙 (mappingSpace x.val y.val))).2
  let b := curry (intoPart (P := P) (uncurry e) (vertexOfArrow (onPart x) (onPart y) e se te))
  have bp : b ≫ act p = e := by
    apply uncurry_injective
    unfold b; rw [act,uncurry_natural_right,uncurry_curry]
    rfl
  have bs : b ≫ src _ = SSet.const x := by
    apply (cancel_mono p).mp
    rw [src,← ev,bp,const_comp]
    exact se
  have bt : b ≫ tgt _ = SSet.const y := by
    apply (cancel_mono p).mp
    rw [tgt,← ev,bp,const_comp]
    exact te
  let d := forgetEndpoints x y ≫ act p
  have ds : d ≫ src _ = SSet.const x.val := by
    unfold d
    rw [src,ev]
    have h := (mem (𝟙 (mappingSpace x y))).1
    rw [Category.id_comp] at h
    rw [show evalAt _ 1 0 = src _ from rfl,h,const_comp]; rfl
  have dt : d ≫ tgt _ = SSet.const y.val := by
    unfold d
    rw [tgt,ev]
    have h := (mem (𝟙 (mappingSpace x y))).2
    rw [Category.id_comp] at h
    rw [show evalAt _ 1 1 = tgt _ from rfl,h,const_comp]; rfl
  let f := restrictTo b bs bt
  let g := restrictTo d ds dt
  have fg : f ≫ g = 𝟙 _ := by
    apply mapExt
    rw [Category.assoc,Category.id_comp]
    change f ≫ forgetEndpoints x y ≫ act p = _
    rw [← Category.assoc]
    exact bp
  have gf : g ≫ f = 𝟙 _ := by
    apply mapExt
    rw [Category.assoc,Category.id_comp]
    change g ≫ b = forgetEndpoints x y
    apply uncurry_injective
    apply (cancel_mono p).mp
    rw [← uncurry_natural_right,← uncurry_natural_right,Category.assoc]
    rw [show (ihom Δ[1]).map p = act p from rfl,bp]
    rfl
  exact ⟨⟨f,g,fg,gf⟩,bp⟩

def factorImage (j : A ⟶ C) : A ⟶ (fullImage j : SSet) :=
  intoPart (P := Set.range (j.app (op ⦋0⦌))) j (fun x => ⟨x,rfl⟩)

theorem factorData [A.Quasicategory] [C.Quasicategory] (j : A ⟶ C)
    (hj : fullyFaithful j) : fullyFaithful (factorImage j) ∧ Function.Surjective ((factorImage j).app (op ⦋0⦌)) := by
  let P : Vertex C → Prop := Set.range (j.app (op ⦋0⦌))
  let q := factorImage j
  let p := (fullImage j).ι
  have : (fullImage j : SSet).Quasicategory := fullQuasi P
  constructor
  · intro x y
    obtain ⟨f,h,w⟩ := hj x y
    obtain ⟨i,e⟩ := fullMapping P (q.app _ x) (q.app _ y)
    refine ⟨f ≫ i.hom,?_,weakPostIso w i⟩
    apply uncurry_injective
    apply (cancel_mono p).mp
    rw [← uncurry_natural_right,← uncurry_natural_right]
    apply congrArg uncurry
    change ((f ≫ i.hom) ≫ forgetEndpoints _ _) ≫ act p =
      (forgetEndpoints x y ≫ act q) ≫ act p
    change (i.hom ≫ forgetEndpoints _ _) ≫ act p = _ at e
    erw [Category.assoc,Category.assoc f,← Category.assoc i.hom,e,Category.assoc]
    unfold act
    erw [← CategoryTheory.Functor.map_comp]
    exact h
  · intro x
    obtain ⟨y,h⟩ := onPart (P := P) x
    exact ⟨y,Subtype.ext h⟩

theorem factorEquivalence [A.Quasicategory] [C.Quasicategory] (j : A ⟶ C)
    (hj : fullyFaithful j) : CategoricalEquivalence (factorImage j) := by
  have : (fullImage j : SSet).Quasicategory := fullQuasi _
  exact categoricalOfSurjective _ (factorData j hj).1 (factorData j hj).2

lemma factorImage_comp (j : A ⟶ C) : factorImage j ≫ (fullImage j).ι = j := rfl

theorem freeOfFullImage [A.Quasicategory] [C.Quasicategory] (j : A ⟶ C)
    (hj : fullyFaithful j) (h : free.{v,u} (fullImage j).ι) : free.{v,u} j := by
  have k := freeComp (factorEquivalence j hj) h
  rwa [factorImage_comp] at k
end Image

section Lift
open Pointwise SSet.HomotopyCategory

def raiseEdge {x y : Vertex A} (e : Edge x y) :
    Edge (X := raise.{u,v}.obj A) (ULift.up x) (ULift.up y) :=
  Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)

lemma raiseComp [A.Quasicategory] {x y z : Vertex A}
    (e : Edge x y) (f : Edge y z) (g : Edge x z) (h : homMk e ≫ homMk f = homMk g) :
    homMk (raiseEdge.{u,v} e) ≫ homMk (raiseEdge f) = homMk (raiseEdge g) := by
  obtain ⟨s⟩ := Pointwise.triangle e f g h
  exact homMk_comp_homMk (Edge.CompStruct.mk (ULift.up s.simplex)
    (congrArg ULift.up s.d₂) (congrArg ULift.up s.d₀) (congrArg ULift.up s.d₁))

lemma raiseIso [A.Quasicategory] {x y : Vertex A}
    (h : Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)) :
    Nonempty (SSet.HomotopyCategory.mk (X := raise.{u,v}.obj A) (ULift.up x) ≅
      SSet.HomotopyCategory.mk (ULift.up y)) := by
  obtain ⟨i⟩ := h
  obtain ⟨e,he⟩ := Pointwise.representative i.hom
  obtain ⟨f,hf⟩ := Pointwise.representative i.inv
  refine ⟨⟨homMk (raiseEdge e),homMk (raiseEdge f),?_,?_⟩⟩
  · exact (raiseComp e f (.id _) (by erw [he,hf,i.hom_inv_id,homMk_id]; rfl)).trans (homMk_id _)
  · exact (raiseComp f e (.id _) (by erw [hf,he,i.inv_hom_id,homMk_id]; rfl)).trans (homMk_id _)

def raisePair (A C : SSet.{u}) :
    raise.{u,v}.obj A ⊗ raise.{u,v}.obj C ⟶ raise.{u,v}.obj (A ⊗ C) where
  app _ := ↾fun z => ⟨(z.1.down,z.2.down)⟩
  naturality _ _ _ := rfl

def raiseMap (A C : SSet.{u}) :
    raise.{u,v}.obj (Mapping A C) ⟶ Mapping (raise.{u,v}.obj A) (raise.{u,v}.obj C) :=
  curry (raisePair A (Mapping A C) ≫ raise.map (uncurry (𝟙 (Mapping A C))))

lemma raiseNamed (f : A ⟶ C) :
    (raiseMap.{u,v} A C).app _ (ULift.up (Named f)) = Named (raise.{u,v}.map f) := by
  let t : 𝟙_ SSet.{max u v} ⟶ raise.{u,v}.obj (𝟙_ SSet.{u}) :=
    { app _ := ↾fun _ => ⟨PUnit.unit⟩
      naturality _ _ _ := rfl }
  have k : (t ≫ raise.map (name f)) ≫ raiseMap A C = name (raise.{u,v}.map f) := by
    apply uncurry_injective
    rw [uncurry_natural_left,raiseMap,uncurry_curry]
    conv_rhs => rw [name,uncurry_curry]
    have h : (A ◁ name f) ≫ uncurry (𝟙 (Mapping A C)) = (ρ_ A).hom ≫ f := by
      rw [← uncurry_natural_left,Category.comp_id,name,uncurry_curry]
    have e := congrArg (fun g => raise.{u,v}.map g) h
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp] at e
    exact congrArg (fun g => ((raise.{u,v}.obj A ◁ t) ≫ raisePair A (𝟙_ SSet)) ≫ g) e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app k (op ⦋0⦌)) PUnit.unit

lemma raiseNatural [C.Quasicategory] {f g : A ⟶ C} (h : NaturallyEquivalent f g) :
    NaturallyEquivalent (raise.{u,v}.map f) (raise.{u,v}.map g) := by
  have : (Mapping A C).Quasicategory := MotMappingCore.exponentials.2 _ _
  unfold NaturallyEquivalent
  rw [← raiseNamed,← raiseNamed]
  exact transportIso (raiseMap A C) (raiseIso h)

theorem raiseCategorical [A.Quasicategory] [C.Quasicategory] {j : A ⟶ C}
    (h : CategoricalEquivalence j) : CategoricalEquivalence (raise.{u,v}.map j) := by
  obtain ⟨g,l,r⟩ := h
  refine ⟨raise.map g,?_,?_⟩
  · simpa only [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using
      raiseNatural.{u,v} l
  · simpa only [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using
      raiseNatural.{u,v} r

theorem freeOfRaisedImage [A.Quasicategory] [C.Quasicategory] (j : A ⟶ C)
    (hj : fullyFaithful j) (h : free.{w,max u v} (raise.{u,v}.map (fullImage j).ι)) :
    free.{w,max u v} (raise.{u,v}.map j) := by
  have : (fullImage j : SSet).Quasicategory := fullQuasi _
  have k := freeComp (raiseCategorical.{u,v} (factorEquivalence j hj)) h
  rwa [← CategoryTheory.Functor.map_comp,factorImage_comp] at k
end Lift

section Size
open MappingUniversal Pointwise Pointwise.Comparison CartesianMonoidalCategory
variable {B T : SSet.{u+1}}

/-- Count maps with vertices chosen from a small family, allowing arbitrary
higher simplices. The objects of the uncurried diagrams are then fixed. -/
lemma smallPresheafMaps (h : Small.{u} B.N) (ht : FunctorToTypes.Small.{u} T)
    (P : Vertex (presheaves B) → Prop) (hp : Small.{u} (Subtype P)) :
    Small.{u} {f : T ⟶ presheaves B // ∀ x : Vertex T, P (f.app _ x)} := by
  let D := B.op ⊗ T
  have hd : FunctorToTypes.Small.{u} D := by
    intro m
    have hb : Small.{u} (B.op.obj m) := smallLevels h m
    have := ht m
    change Small.{u} (B.op.obj m × T.obj m)
    infer_instance
  have := ht (op ⦋0⦌)
  let F := Vertex T → Subtype P
  let ob (r : F) (x : Vertex D) : Space.{u} :=
    ((evaluate Spaces x.1).app _ (r x.2).val).ob 0
  let M (r : F) := {g : D ⟶ Spaces.{u} // ∀ x : Vertex D, (g.app _ x).ob 0 = ob r x}
  have hm (r : F) : Small.{u} (M r) := smallMaps hd (ob r)
  have hf : Small.{u} F := by unfold F Vertex; infer_instance
  let enc : {f : T ⟶ presheaves B // ∀ x : Vertex T, P (f.app _ x)} → Σ r : F, M r :=
    fun f => ⟨fun x => ⟨_,f.property x⟩,uncurry f.val,by
      intro x
      have k := ConcreteCategory.congr_hom
        (NatTrans.congr_app (GeoVolumeTwo.MotMappingPointwise.Family.atK x.1 f.val) (op ⦋0⦌)) x.2
      have u : (GeoVolumeTwo.MotMappingPointwise.Family.insert x.1 T).app _ x.2 = x := by
        refine Prod.ext ?_ rfl
        exact MappingUniversal.constVertex x.1 x.2
      rw [NatTrans.comp_app,ConcreteCategory.comp_apply,u] at k
      exact congrArg (fun z : Vertex Spaces.{u} => z.ob 0) k⟩
  apply small_of_injective (f := enc)
  intro a b e
  apply Subtype.ext
  apply uncurry_injective
  exact congrArg (fun z : Σ r : F, M r => z.2.val) e

lemma smallImageLevels (h : Small.{u} B.N) (j : B ⟶ presheaves B) :
    FunctorToTypes.Small.{u} (fullImage j : SSet) := by
  let P : Vertex (presheaves B) → Prop := Set.range (j.app (op ⦋0⦌))
  have := smallLevels h (op ⦋0⦌)
  have hp : Small.{u} (Subtype P) := small_of_surjective
    (Set.rangeFactorization_surjective (f := j.app (op ⦋0⦌)))
  intro m
  let T := stdSimplex.{u+1}.obj m.unop
  have ht : FunctorToTypes.Small.{u} T := fun _ => small_of_injective stdSimplex.objEquiv.injective
  have := smallPresheafMaps h ht P hp
  let p := (fullImage j).ι
  have hm : Small.{u} (T ⟶ (fullImage j : SSet)) := by
    apply small_of_injective (f := fun f : T ⟶ (fullImage j : SSet) =>
      (⟨f ≫ p,fun x => onPart (P := P) (f.app _ x)⟩ :
        {g : T ⟶ presheaves B // ∀ x : Vertex T, P (g.app _ x)}))
    intro a b e
    exact (cancel_mono p).mp (congrArg Subtype.val e)
  exact small_of_injective (β := T ⟶ (fullImage j : SSet)) SSet.yonedaEquiv.symm.injective

lemma smallPathsLevels (h : Small.{u} B.N) (ht : FunctorToTypes.Small.{u} T)
    (f g : T ⟶ presheaves B) : FunctorToTypes.Small.{u} (paths f g) := by
  have := ht (op ⦋0⦌)
  let ends : Fin 2 × Vertex T → Vertex (presheaves B) :=
    fun z => if z.1 = 0 then f.app _ z.2 else g.app _ z.2
  let P : Vertex (presheaves B) → Prop := Set.range ends
  have hp : Small.{u} (Subtype P) := small_of_surjective
    (Set.rangeFactorization_surjective (f := ends))
  intro m
  let D := stdSimplex.{u+1}.obj m.unop
  have hd : FunctorToTypes.Small.{u} (Δ[1] ⊗ D) := by
    intro n
    have hs (i : SimplexCategory) : Small.{u} ((stdSimplex.{u+1}.obj i).obj n) :=
      small_of_injective stdSimplex.objEquiv.injective
    change Small.{u} ((Δ[1] : SSet.{u+1}).obj n × (stdSimplex.{u+1}.obj m.unop).obj n)
    infer_instance
  let M := {a : Δ[1] ⊗ D ⟶ presheaves B // ∀ x : Vertex (Δ[1] ⊗ D), P (a.app _ x)}
  have hm : Small.{u} M := smallPresheafMaps h hd P hp
  have hv (a : D ⟶ paths f g) (x : Vertex (Δ[1] ⊗ D)) :
      P ((uncurry (a ≫ leg f g)).app _ x) := by
    let i := stdSimplex.obj₀Equiv x.1
    have ax : (GeoVolumeTwo.Mot.MappingCore.atEnd i D).app _ x.2 = x := by
      refine Prod.ext ?_ rfl
      change (SSet.const (X := D) (stdSimplex.const 1 i _)).app _ x.2 = x.1
      rw [constVertex]
      apply stdSimplex.obj₀Equiv.injective
      rfl
    refine ⟨(i,(a ≫ base f g).app _ x.2),?_⟩
    have k := ConcreteCategory.congr_hom
      (NatTrans.congr_app (end_uncurry (a ≫ leg f g) i) (op ⦋0⦌)) x.2
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,ax] at k
    rw [k]
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with hi|hi
    · rw [hi]; exact (ConcreteCategory.congr_hom (NatTrans.congr_app (endsOf a).1 _) x.2).symm
    · rw [hi]; exact (ConcreteCategory.congr_hom (NatTrans.congr_app (endsOf a).2 _) x.2).symm
  have ht' : Small.{u} (D ⟶ T) := by
    have := ht m
    exact small_of_injective (β := T.obj m) SSet.yonedaEquiv.injective
  let encode : (D ⟶ paths f g) → (D ⟶ T) × M :=
    fun a => (a ≫ base f g,⟨uncurry (a ≫ leg f g),hv a⟩)
  have he : Function.Injective encode := by
    intro a b e
    exact over_ext (congrArg Prod.fst e)
      (uncurry_injective (congrArg (fun z : (D ⟶ T) × M => z.2.val) e))
  have := small_of_injective he
  exact small_of_injective (β := D ⟶ paths f g) SSet.yonedaEquiv.symm.injective

lemma smallRaisedN {K : SSet.{w}} (hk : FunctorToTypes.Small.{u} K) :
    Small.{u} (raise.{w,v}.obj K).N := by
  let L := raise.{w,v}.obj K
  let code : L.N → Σ n : ℕ, K _⦋n⦌ := fun z => ⟨z.dim,z.simplex.down⟩
  have h (n : ℕ) : Small.{u} (K _⦋n⦌) := hk _
  apply small_of_injective (f := code)
  intro x y e
  apply (SSet.N.ext_iff _ _).mpr
  exact congrArg (fun z : Σ n : ℕ, K _⦋n⦌ => ({dim := z.1, simplex := ULift.up z.2} : L.S)) e

theorem imageColimits (h : Small.{u} B.N) (j : B ⟶ presheaves B)
    (E : SSet.{max (u+1) v}) (he : HasSmallColimits.{max (u+1) v,u} E)
    (F : raise.{u+1,v}.obj (fullImage j : SSet) ⟶ E) (x : Vertex (presheaves B)) :
    ∃ c, IsColimit (raise.{u+1,v}.map (base (fullImage j).ι (SSet.const x)) ≫ F) c :=
  he _ (smallRaisedN.{u,v,u+1} (smallPathsLevels h (smallImageLevels h j) (fullImage j).ι (SSet.const x))) _

/-- Reduction to extending families from the lifted full image. The
colimits for the individual comma diagrams are supplied by imageColimits. -/
theorem restrictionOfImageExtensions
    (ext : ∀ (B : SSet.{u+1}) [B.Quasicategory], Small.{u} B.N →
      ∀ j : B ⟶ presheaves B, represents j → fullyFaithful j → dense.{u,u+1} j →
      ∀ (E : SSet.{max (u+1) v}) [E.Quasicategory], HasSmallColimits.{max (u+1) v,u} E →
      (∀ (F : raise.{u+1,v}.obj (fullImage j : SSet) ⟶ E) (x : Vertex (presheaves B)),
        ∃ c, IsColimit (raise.{u+1,v}.map (base (fullImage j).ι (SSet.const x)) ≫ F) c) →
      ExtendsAlong.{max (u+1) v,u} (raise.{u+1,v}.map (fullImage j).ι) E) :
    ReductionCompletion.Expected.restriction.{u,v} := by
  intro B _ h j hr hf hd
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (presheaves B).Quasicategory := MotMappingCore.exponentials.2 B.op Spaces
  apply freeOfRaisedImage.{u+1,v,u} j hf
  apply freeOfExtensions
  intro E _ he
  exact ext B h j hr hf hd E he (imageColimits h j E he)

end Size



open CartesianMonoidalCategory

/-- Levelwise change of universe, with natural bijections. -/
structure Change (X : SSet.{u}) (Y : SSet.{v}) where
  atLevel : ∀ n, X.obj n ≃ Y.obj n
  natural : ∀ {n m} (i : n ⟶ m) (z : X.obj n),
    atLevel m (X.map i z) = Y.map i (atLevel n z)

namespace Change
variable {X Y Z : SSet.{u}} {X' Y' Z' : SSet.{v}}
variable (a : Change X X') (b : Change Y Y') (c : Change Z Z')

def symm : Change X' X where
  atLevel n := (a.atLevel n).symm
  natural := by
    intro n m i z
    apply (a.atLevel m).injective
    rw [Equiv.apply_symm_apply,a.natural,Equiv.apply_symm_apply]

def up (X : SSet.{u}) : Change X (raise.{u,v}.obj X) where
  atLevel _ := Equiv.ulift.symm
  natural _ _ := rfl

def delta (n : SimplexCategory) : Change (stdSimplex.{u}.obj n) (stdSimplex.{v}.obj n) where
  atLevel _ := Equiv.ulift.trans Equiv.ulift.symm
  natural _ _ := rfl

def unitChange : Change (𝟙_ SSet.{u}) (𝟙_ SSet.{v}) where
  atLevel _ := Equiv.punitEquivPUnit
  natural _ _ := rfl

def prod : Change (X ⊗ Y) (X' ⊗ Y') where
  atLevel n := Equiv.prodCongr (a.atLevel n) (b.atLevel n)
  natural := by
    intro n m i z
    exact Prod.ext (a.natural i z.1) (b.natural i z.2)

def Matched (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  ∀ n x, b.atLevel n (f.app n x) = g.app n (a.atLevel n x)

variable {a b c} {f : X ⟶ Y} {g : X' ⟶ Y'} {h : Y ⟶ Z} {k : Y' ⟶ Z'}

lemma Matched.symm (hf : Matched a b f g) : Matched a.symm b.symm g f := by
  intro n x
  apply (b.atLevel n).injective
  change b.atLevel n ((b.atLevel n).symm _) = _
  rw [Equiv.apply_symm_apply,hf]
  exact congrArg (g.app _ ·) ((a.atLevel n).apply_symm_apply x).symm

lemma Matched.comp (hf : Matched a b f g) (hh : Matched b c h k) :
    Matched a c (f ≫ h) (g ≫ k) := by
  intro n x
  rw [NatTrans.comp_app,ConcreteCategory.comp_apply,hh,hf]
  rfl

lemma Matched.unique (hf : Matched a b f g) {q : X' ⟶ Y'} (hq : Matched a b f q) :
    g = q := by
  ext n x
  obtain ⟨x,rfl⟩ := (a.atLevel n).surjective x
  exact (hf n x).symm.trans (hq n x)

variable (a b)
def move (f : X ⟶ Y) : X' ⟶ Y' where
  app n := ↾fun x => b.atLevel n (f.app n ((a.atLevel n).symm x))
  naturality := by
    intro n m i
    ext x
    change b.atLevel m (f.app m (a.symm.atLevel m (X'.map i x))) =
      Y'.map i (b.atLevel n (f.app n (a.symm.atLevel n x)))
    rw [a.symm.natural,NatTrans.naturality_apply,b.natural]

lemma matchMove (f : X ⟶ Y) : Matched a b f (move a b f) := by
  intro n x
  change _ = b.atLevel n (f.app n ((a.atLevel n).symm _))
  rw [Equiv.symm_apply_apply]

def homEquiv : (X ⟶ Y) ≃ (X' ⟶ Y') where
  toFun := move a b
  invFun := move a.symm b.symm
  left_inv f := (matchMove a.symm b.symm _).unique (matchMove a b f).symm
  right_inv g := (matchMove a b _).unique (matchMove a.symm b.symm g).symm

def simplexEquiv (n : SimplexCategory) :
    (Mapping X Y).obj (op n) ≃ (X ⊗ stdSimplex.obj n ⟶ Y) :=
  SSet.yonedaEquiv.symm.trans
    { toFun := uncurry
      invFun := curry
      left_inv := curry_uncurry
      right_inv := uncurry_curry }

lemma simplexNatural {n m : SimplexCategory} (i : m ⟶ n) (z : (Mapping X Y).obj (op n)) :
    simplexEquiv m ((Mapping X Y).map i.op z) =
      (X ◁ stdSimplex.map i) ≫ simplexEquiv n z := by
  change uncurry (SSet.yonedaEquiv.symm _) = _ ≫ uncurry (SSet.yonedaEquiv.symm z)
  rw [← yonedaEquiv_symm_naturality_left,uncurry_natural_left]

def exp : Change (Mapping X Y) (Mapping X' Y') where
  atLevel n := (simplexEquiv n.unop).trans
    ((homEquiv (a.prod (delta n.unop)) b).trans (simplexEquiv n.unop).symm)
  natural := by
    rintro ⟨n⟩ ⟨m⟩ i z
    let e (l : SimplexCategory) := homEquiv (a.prod (delta l)) b
    apply (simplexEquiv m).injective
    change simplexEquiv m ((simplexEquiv m).symm (e m (simplexEquiv m _))) =
      simplexEquiv m ((Mapping X' Y').map i.unop.op ((simplexEquiv n).symm (e n (simplexEquiv n z))))
    erw [Equiv.apply_symm_apply,simplexNatural i.unop]

variable {a b} {r : X ⊗ Y ⟶ Z} {s : X' ⊗ Y' ⟶ Z'}

lemma Matched.curry (hr : Matched (a.prod b) c r s) :
    Matched b (a.exp c) (MonoidalClosed.curry r) (MonoidalClosed.curry s) := by
  rintro ⟨n⟩ x
  apply (simplexEquiv n).injective
  change simplexEquiv n ((simplexEquiv n).symm
    (move (a.prod (delta n)) c (simplexEquiv n ((MonoidalClosed.curry r).app _ x)))) =
    simplexEquiv n ((MonoidalClosed.curry s).app _ (b.atLevel _ x))
  rw [Equiv.apply_symm_apply]
  apply (matchMove _ _ _).unique
  change Matched _ _ (uncurry (SSet.yonedaEquiv.symm _)) (uncurry (SSet.yonedaEquiv.symm _))
  rw [← SSet.yonedaEquiv_symm_comp,← SSet.yonedaEquiv_symm_comp,
    uncurry_natural_left,uncurry_natural_left,uncurry_curry,uncurry_curry]
  refine Matched.comp ?_ hr
  intro m z
  exact Prod.ext rfl (b.natural z.2.down.op x)

lemma Matched.uncurry {r : Y ⟶ Mapping X Z} {s : Y' ⟶ Mapping X' Z'}
    (hr : Matched b (a.exp c) r s) :
    Matched (a.prod b) c (MonoidalClosed.uncurry r) (MonoidalClosed.uncurry s) := by
  have h := matchMove (a.prod b) c (MonoidalClosed.uncurry r)
  have e := h.curry
  rw [curry_uncurry] at e
  rw [← e.unique hr,uncurry_curry]
  exact h

lemma matConst (a : Change X X') (b : Change Y Y') (x : Vertex Y) :
    Matched a b (SSet.const x) (SSet.const (b.atLevel _ x)) :=
  fun _ _ => b.natural _ _

lemma matId (a : Change X X') : Matched a a (𝟙 X) (𝟙 X') := fun _ _ => rfl

lemma Matched.diag (a : Change X X') (b : Change Y Y') :
    Matched b (a.exp b) (diagonal X Y) (diagonal X' Y') :=
  Matched.curry (fun _ _ => rfl)

lemma Matched.fixed (hf : Matched a b f g) :
    Matched b (a.exp b) (fixedDiagram f) (fixedDiagram g) := by
  have hn : Matched unitChange (a.exp b) (name f) (name g) :=
    Matched.curry (Matched.comp (b := a) (fun _ _ => rfl) hf)
  exact Matched.comp (fun _ _ => rfl) hn

lemma matEval (a : Change X X') (i : Fin 2) :
    Matched ((delta ⦋1⦌).exp a) a (evalAt X 1 i) (evalAt X' 1 i) := by
  let d := (delta ⦋1⦌).exp a
  have h := (matId d).uncurry
  unfold evalAt
  rw [← Category.assoc,← Category.assoc]
  exact Matched.comp (fun _ _ => rfl) h

def fiber {r : X ⟶ Z} {s : X' ⟶ Z'} (hr : Matched a c r s) (hh : Matched b c h k) :
    Change (fiberProduct r h) (fiberProduct s k) where
  atLevel n :=
    { toFun := fun z => ⟨(a.atLevel n z.val.1,b.atLevel n z.val.2), by
        rw [← hr,← hh,z.property]⟩
      invFun := fun z => ⟨(a.symm.atLevel n z.val.1,b.symm.atLevel n z.val.2), by
        rw [← hr.symm,← hh.symm,z.property]⟩
      left_inv := fun z => Subtype.ext (Prod.ext
        ((a.atLevel n).symm_apply_apply z.val.1) ((b.atLevel n).symm_apply_apply z.val.2))
      right_inv := fun z => Subtype.ext (Prod.ext
        ((a.atLevel n).apply_symm_apply z.val.1) ((b.atLevel n).apply_symm_apply z.val.2)) }
  natural := by
    intro n m i z
    exact Subtype.ext (Prod.ext (a.natural i z.val.1) (b.natural i z.val.2))

lemma Matched.ends {f' : X ⟶ Y} {g' : X' ⟶ Y'} (hf : Matched a b f g)
    (hg : Matched a b f' g') : Matched a (b.prod b) (Mot.ends f f') (Mot.ends g g') :=
  fun n z => Prod.ext (hf n z) (hg n z)

def path {f' : X ⟶ Y} {g' : X' ⟶ Y'} (hf : Matched a b f g)
    (hg : Matched a b f' g') : Change (paths f f') (paths g g') :=
  fiber (hf.ends hg) ((matEval b 0).ends (matEval b 1))

def maps (a : Change X X') (x y : Vertex X) :
    Change (mappingSpace x y) (mappingSpace (a.atLevel _ x) (a.atLevel _ y)) :=
  path (matConst unitChange a x) (matConst unitChange a y)

def coco (hf : Matched a b f g) : Change (Mot.cocones f) (Mot.cocones g) :=
  path hf.fixed (Matched.diag a b)

def bd (n : ℕ) : Change (∂Δ[n] : SSet.{u}) (∂Δ[n] : SSet.{v}) where
  atLevel _ :=
    { toFun := fun z => ⟨⟨z.val.down⟩,z.property⟩
      invFun := fun z => ⟨⟨z.val.down⟩,z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  natural _ _ := rfl

lemma contract (a : Change X X') (hx : Contractible X) : Contractible X' := by
  intro n p
  let q := move (bd.{u,v} n).symm a.symm p
  obtain ⟨r,k⟩ := hx n q
  refine ⟨move (delta ⦋n⦌) a r, ?_⟩
  have h : Matched (bd n) a (∂Δ[n].ι ≫ r) (∂Δ[n].ι ≫ move (delta ⦋n⦌) a r) :=
    Matched.comp (fun _ _ => rfl) (matchMove _ _ r)
  rw [k] at h
  exact h.unique (matchMove (bd.{u,v} n).symm a.symm p).symm

lemma colimit (hf : Matched a b f g) {d : Vertex (Mot.cocones f)} (hd : IsColimit f d) :
    IsColimit g ((coco hf).atLevel _ d) := by
  intro e
  obtain ⟨e,rfl⟩ := ((coco hf).atLevel _).surjective e
  exact contract ((coco hf).maps d e) (hd e)

lemma Matched.legs (hf : Matched a b f g) (d : Vertex (Mot.cocones f)) :
    Matched a ((delta ⦋1⦌).exp b) (Mot.legs f d) (Mot.legs g ((coco hf).atLevel _ d)) := by
  let D := delta.{u,v} ⦋1⦌
  have m := (matConst unitChange (D.exp (a.exp b)) d.val.2).uncurry
  have t := Matched.comp (a := D) (f := (ρ_ _).inv) (g := (ρ_ _).inv) (fun _ _ => rfl) m
  exact Matched.curry (Matched.comp (fun _ _ => rfl) t.uncurry)

def iso {W : SSet.{max u v}} (a : Change X W) : raise.{u,v}.obj X ≅ W where
  hom :=
    { app n := ↾fun x => a.atLevel n x.down
      naturality := by intro n m i; ext x; exact a.natural i x.down }
  inv :=
    { app n := ↾fun x => ⟨a.symm.atLevel n x⟩
      naturality := by intro n m i; ext x; exact congrArg ULift.up (a.symm.natural i x) }
  hom_inv_id := by ext n x; exact congrArg ULift.up ((a.atLevel n).symm_apply_apply x.down)
  inv_hom_id := by ext n x; exact (a.atLevel n).apply_symm_apply x

lemma matUp (f : X ⟶ Y) : Matched (up.{u,v} X) (up.{u,v} Y) f (raise.map f) :=
  fun _ _ => rfl

def hornChange (n : ℕ) (i : Fin (n+1)) :
    Change (Λ[n,i] : SSet.{u}) (Λ[n,i] : SSet.{v}) where
  atLevel _ :=
    { toFun := fun z => ⟨⟨z.val.down⟩,z.property⟩
      invFun := fun z => ⟨⟨z.val.down⟩,z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  natural _ _ := rfl

lemma quasi (a : Change X X') [X.Quasicategory] : X'.Quasicategory := by
  constructor
  intro n i p l r
  let q := move (hornChange.{u,v} _ i).symm a.symm p
  obtain ⟨s,k⟩ := Quasicategory.hornFilling l r q
  refine ⟨move (delta ⦋n+2⦌) a s, ?_⟩
  have h : Matched (hornChange _ i) a (Λ[n+2,i].ι ≫ s)
      (Λ[n+2,i].ι ≫ move (delta ⦋n+2⦌) a s) :=
    Matched.comp (fun _ _ => rfl) (matchMove _ _ s)
  rw [← k] at h
  exact (h.unique (matchMove (hornChange.{u,v} _ i).symm a.symm p).symm).symm

lemma isoCategorical {D E : SSet.{v}} (e : D ≅ E) : CategoricalEquivalence e.hom := by
  refine ⟨e.inv,?_,?_⟩
  · rw [e.hom_inv_id]; exact ⟨Iso.refl _⟩
  · rw [e.inv_hom_id]; exact ⟨Iso.refl _⟩

lemma Matched.categorical {W : SSet.{max u v}} [X.Quasicategory] [Y.Quasicategory]
    {e : Change Y W} {p : raise.{u,v}.obj X ⟶ W}
    (hp : Matched (up.{u,v} X) e f p) (hf : CategoricalEquivalence f) :
    CategoricalEquivalence p := by
  have k : Matched (up.{u,v} X) e f (raise.{u,v}.map f ≫ e.iso.hom) := fun _ _ => rfl
  rw [hp.unique k]
  exact catComp (raiseCategorical hf) (isoCategorical e.iso)

open ReductionCompletion MappingUniversal GeoVolumeTwo.MotMappingCore Pointwise

theorem raiseDense {A C : SSet.{u+1}} [A.Quasicategory] [C.Quasicategory]
    {j : A ⟶ C} (hd : dense.{u,u+1} j) :
    dense.{u,max (u+1) v} (raise.{u+1,v}.map j) := by
  intro y
  obtain ⟨x,rfl⟩ := ((up.{u+1,v} C).atLevel _).surjective y
  obtain ⟨J,hJ,qJ,t,ht,d,hx,hl,hc⟩ := hd x
  let a := up.{u+1,v} A
  let b := up.{u+1,v} C
  let l := up.{u+1,v} J
  let k := raise.{u+1,v}.map j
  let e := path (matUp.{u+1,v} j) (matConst a b x)
  let t' := move l e t
  have := pathsQuasi j (SSet.const x)
  have mt := matchMove l e t
  refine ⟨_,smallRaisedN.{u,v,u+1} (GeoVolumeTwo.MotMappingExistence.smallLevels hJ),
    l.quasi,t',mt.categorical ht,?_⟩
  have m : Matched l b (t ≫ base j (SSet.const x) ≫ j)
      (t' ≫ base k (SSet.const (b.atLevel _ x)) ≫ k) :=
    mt.comp (Matched.comp (b := a) (fun _ _ => rfl) (matUp j))
  refine ⟨(coco m).atLevel _ d,congrArg (b.atLevel _) hx,?_,colimit m hc⟩
  have h := m.legs d
  change Matched l _ (Mot.legs _ d) _ at h
  erw [hl] at h
  exact h.unique (mt.comp (fun _ _ => rfl))

end Change

open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion
open GeoVolumeTwo.MotMappingExistence GeoVolumeTwo.MotKan
open GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise Border MappingUniversal Pointwise
open Pointwise.Comparison CartesianMonoidalCategory

namespace Elements
variable {A B C T U : SSet.{u}}

def Frozen (e : T ⟶ Arr B) : Prop := ∀ x : Vertex T,
  e.app _ x = (still (e ≫ src B)).app _ x

lemma Frozen.pre {e : T ⟶ Arr B} (he : Frozen e) (p : U ⟶ T) : Frozen (p ≫ e) := by
  intro x
  rw [Category.assoc,← stillPre]
  exact he _

lemma Frozen.post {e : T ⟶ Arr B} (he : Frozen e) (g : B ⟶ C) :
    Frozen (e ≫ act g) := by
  intro x
  rw [src,ev,← stillPost,NatTrans.comp_app,NatTrans.comp_app,ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply,he]

lemma Frozen.good [B.Quasicategory] {e : T ⟶ Arr B} (he : Frozen e) :
    Good ((Pointwise.flip T B 1).symm e) := by
  apply Pointwise.detect
  intro x
  rw [eval_flip,he,stillVertex,frozenEq,comp_const]
  have k := readIdent ((e ≫ src B).app _ x)
  rw [readSimplex,ident,uncurry_curry,comp_const] at k
  rw [k]
  exact goodConstant _ _

lemma terminalIdentity [B.Quasicategory] (a : Vertex (Frame 1 (𝟙 B)))
    (he : Frame.proj.app _ a = Frame.tip.app _ a)
    (hl : Frame.line.app _ a = frozen Δ[1] (Frame.proj.app _ a)) :
    Universal 1 (Frame.pin a) := by
  apply terminalOfComparison (Frame.proj.app _ a) (𝟙 B) (Frame.pin a)
  intro y
  unfold MappingUniversal.inc fiberAt
  rw [constVertex]
  change ∃ (e : mappingSpace y (Frame.tip.app _ a) ⟶
      mappingSpace y (Frame.proj.app _ a))
    (t : mappingSpace y (Frame.tip.app _ a) ⟶ Tri B),
    Mot.WeakEquivalence e ∧ t ≫ edgeRestriction B 0 = SSet.const (Frame.line.app _ a) ∧
    t ≫ edgeRestriction B 2 = forgetEndpoints _ _ ≫ act (𝟙 B) ∧
    t ≫ edgeRestriction B 1 = e ≫ forgetEndpoints _ _
  rw [hl,he]
  let b := forgetEndpoints y (Frame.tip.app _ a)
  have := mappingKan y (Frame.tip.app _ a)
  refine ⟨𝟙 _,deg 1 b,?_,?_,?_,?_⟩
  · apply (weakIso _).mpr
    exact trivialIso _ (fun _ _ => by infer_instance)
  · rw [degOther 1 b 0 (.inr ⟨rfl,rfl⟩)]
    apply uncurry_injective
    rw [uncurry_curry,frozenEq]
    have h := (mem (𝟙 (mappingSpace y (Frame.tip.app _ a)))).2
    rw [Category.id_comp] at h
    change snd _ _ ≫ b ≫ tgt B = _
    rw [show b ≫ tgt B = _ from h,comp_const]
  · rw [act,CategoryTheory.Functor.map_id,Category.comp_id]
    exact degId 1 b 2 (.inr rfl)
  · rw [Category.id_comp]
    exact degId 1 b 1 (.inl rfl)

variable {i : Fin 2} {q : A ⟶ B}

def IdentityVertex (z : Vertex (Frame i q)) : Prop :=
  Frame.proj.app _ z = q.app _ (Frame.tip.app _ z) ∧
  Frame.line.app _ z = frozen Δ[1] (Frame.proj.app _ z)

abbrev H (i : Fin 2) (q : A ⟶ B) := fullPart (Frame i q) IdentityVertex
abbrev left : (H i q : SSet) ⟶ B := (H i q).ι ≫ Frame.proj
abbrev right : (H i q : SSet) ⟶ A := (H i q).ι ≫ Frame.tip
abbrev line : (H i q : SSet) ⟶ Arr B := (H i q).ι ≫ Frame.line

lemma sides (a : T ⟶ (H i q : SSet)) :
    (a ≫ line) ≫ atI i B = a ≫ left ∧
    (a ≫ line) ≫ atI i.rev B = (a ≫ right) ≫ q := by
  simpa only [left,right,line,Category.assoc] using Frame.sides (a ≫ (H i q).ι)

lemma ext {a b : T ⟶ (H i q : SSet)} (u : a ≫ left = b ≫ left)
    (v : a ≫ right = b ≫ right) (w : a ≫ line = b ≫ line) : a = b := by
  apply (cancel_mono (H i q).ι).mp
  apply Frame.ext <;> rw [Category.assoc,Category.assoc]
  · exact u
  · exact v
  · exact w

lemma make (i : Fin 2) (q : A ⟶ B) (b : T ⟶ B) (a : T ⟶ A) (e : T ⟶ Arr B)
    (s : e ≫ atI i B = b) (t : e ≫ atI i.rev B = a ≫ q) (he : Frozen e) :
    ∃ z : T ⟶ (H i q : SSet), z ≫ left = b ∧ z ≫ right = a ∧ z ≫ line = e := by
  obtain ⟨z,u,v,w⟩ := Frame.make i q b a e s t
  have hv (x : Vertex T) : IdentityVertex (z.app _ x) := by
    have p (k : Fin 2) : (e ≫ evalAt B 1 k).app _ x = (e ≫ src B).app _ x := by
      have r := ConcreteCategory.congr_hom (NatTrans.congr_app (stillEnd (e ≫ src B) k) _) x
      rw [NatTrans.comp_app,ConcreteCategory.comp_apply,he]
      exact r
    have eu : Frame.proj.app _ (z.app _ x) = (e ≫ src B).app _ x := by
      rw [← p i,show evalAt B 1 i = atI i B from rfl,s,← u]; rfl
    have ev : q.app _ (Frame.tip.app _ (z.app _ x)) = (e ≫ src B).app _ x := by
      rw [← p i.rev,show evalAt B 1 i.rev = atI i.rev B from rfl,t,← v]; rfl
    refine ⟨eu.trans ev.symm,?_⟩
    rw [eu,← stillVertex,← he,← w]
    rfl
  refine ⟨intoPart z hv,?_,?_,?_⟩
  · rw [left,← Category.assoc]; exact u
  · rw [right,← Category.assoc]; exact v
  · erw [line,← Category.assoc]; exact w

lemma stillFrozen (b : T ⟶ B) : Frozen (still b) := by
  intro x
  rw [src,stillEnd]

lemma frozenSrc (x : Vertex B) : (src B).app _ (frozen Δ[1] x) = x := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (stillEnd (𝟙 B) 0) (op ⦋0⦌)) x
  rw [NatTrans.comp_app,ConcreteCategory.comp_apply,stillVertex] at h
  exact h

lemma fixedLine (a : T ⟶ (H i q : SSet)) : Frozen (a ≫ line) := by
  intro x
  have h : IdentityVertex (a.app _ x).val := onPart (a.app _ x)
  have l : (a ≫ line).app _ x = frozen Δ[1] ((a ≫ left).app _ x) := h.2
  have r : ((a ≫ line) ≫ src B).app _ x = (a ≫ left).app _ x := by
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,l,frozenSrc]
  rw [l,stillVertex,r]

lemma leftTrivial [A.Quasicategory] [B.Quasicategory]
    (surj : Function.Surjective (q.app (op ⦋0⦌)))
    (univ : ∀ z : Vertex (Frame i q), IdentityVertex z → Universal i (Frame.pin z)) :
    Kan.Trivial (left (i := i) (q := q)) := by
  obtain ⟨a,al,_⟩ := make i q q (𝟙 _) (still q) (stillEnd q i)
    (by rw [Category.id_comp]; exact stillEnd q i.rev) (stillFrozen q)
  choose r hr using surj
  have := Frame.inner i q
  apply localTrivial Frame.proj IdentityVertex (fun x => (a.app _ (r x)).val)
  · intro x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app al _) (r x)).trans (hr x)
  · intro x; exact onPart _
  · intro x y hx hy
    apply Frame.localOfUniversal
    fin_cases i
    · exact univ x hx
    · exact univ y hy

lemma rightTrivial [B.Quasicategory] (q : A ⟶ B) :
    Kan.Trivial (right (i := 0) (q := q)) := by
  have ht : Kan.Trivial (left (i := 1) (q := 𝟙 B)) :=
    leftTrivial (fun x => ⟨x,rfl⟩) (fun z hz => terminalIdentity z hz.1 hz.2)
  intro U T j hj
  have : HasLiftingProperty j (left (i := 1) (q := 𝟙 B)) := ht _ hj
  refine ⟨fun {a b} w => ?_⟩
  obtain ⟨d,dl,dr,de⟩ := make 1 (𝟙 B) ((a ≫ right) ≫ q) (a ≫ left) (a ≫ line)
    (sides a).2 (by rw [Category.comp_id]; exact (sides a).1) (fixedLine a)
  have k : CommSq d j left (b ≫ q) := ⟨by rw [dl,w.w,Category.assoc]⟩
  obtain ⟨u,ul,ur,ue⟩ := make 0 q (k.lift ≫ right) b (k.lift ≫ line)
    (by exact (sides k.lift).2.trans (Category.comp_id _))
    ((sides k.lift).1.trans k.fac_right) (fixedLine k.lift)
  refine ⟨⟨u,?_,ur⟩⟩
  apply ext
  · rw [Category.assoc,ul,← Category.assoc,k.fac_left,dr]
  · rw [Category.assoc,ur,w.w]
  · rw [Category.assoc,ue,← Category.assoc,k.fac_left,de]

variable {p : B ⟶ C} {x : Vertex C}

abbrev topMap (q : A ⟶ B) (p : B ⟶ C) (x : Vertex C) :
    (H 0 q : SSet) ⟶ Arr C ⊗ C := CartesianMonoidalCategory.lift (line ≫ act p) (SSet.const x)

abbrev botMap (C : SSet.{u}) : Tri C ⟶ Arr C ⊗ C :=
  CartesianMonoidalCategory.lift (edgeRestriction C 2) (edgeRestriction C 0 ≫ tgt C)

abbrev W (q : A ⟶ B) (p : B ⟶ C) (x : Vertex C) := fiberProduct (topMap q p x) (botMap C)
abbrev frame : W q p x ⟶ (H 0 q : SSet) := first _ _
abbrev triangle : W q p x ⟶ Tri C := second _ _

lemma build (z : T ⟶ (H 0 q : SSet)) (t : T ⟶ Tri C)
    (l : t ≫ edgeRestriction C 2 = (z ≫ line) ≫ act p)
    (r : (t ≫ edgeRestriction C 0) ≫ tgt C = SSet.const x) :
    ∃ a : T ⟶ W q p x, a ≫ frame = z ∧ a ≫ triangle = t := by
  have h : z ≫ topMap q p x = t ≫ botMap C := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (Category.assoc _ _ _).symm.trans l.symm
    · change z ≫ SSet.const x = (t ≫ edgeRestriction C 0) ≫ tgt C
      rw [comp_const,r]
  exact ⟨pairOver z t h,rfl,rfl⟩

lemma conditions (a : T ⟶ W q p x) :
    (a ≫ triangle) ≫ edgeRestriction C 2 = ((a ≫ frame) ≫ line) ≫ act p ∧
    ((a ≫ triangle) ≫ edgeRestriction C 0) ≫ tgt C = SSet.const x := by
  have e : (a ≫ frame) ≫ topMap q p x = (a ≫ triangle) ≫ botMap C := by
    rw [Category.assoc,Category.assoc]
    exact congrArg (a ≫ ·) (fiberProductSquare (topMap q p x) (botMap C)).w
  constructor
  · exact congrArg (· ≫ fst _ _) e.symm
  · exact (congrArg (· ≫ snd _ _) e.symm).trans (comp_const (a ≫ frame) x)

lemma endpoints (a : T ⟶ W q p x) :
    ((a ≫ triangle) ≫ edgeRestriction C 1) ≫ src C = ((a ≫ frame) ≫ left) ≫ p ∧
    ((a ≫ triangle) ≫ edgeRestriction C 1) ≫ tgt C = SSet.const x ∧
    ((a ≫ triangle) ≫ edgeRestriction C 0) ≫ src C = ((a ≫ frame) ≫ right) ≫ q ≫ p := by
  obtain ⟨l,r⟩ := conditions a
  obtain ⟨e,f,g⟩ := faceEnds (a ≫ triangle)
  refine ⟨?_,f.trans r,?_⟩
  · rw [e,l,src,ev]
    exact congrArg (· ≫ p) (sides (a ≫ frame)).1
  · rw [← g,l,tgt,ev,← Category.assoc]
    exact congrArg (· ≫ p) (sides (a ≫ frame)).2

def toImage (q : A ⟶ B) (p : B ⟶ C) (x : Vertex C) :
    W q p x ⟶ paths p (SSet.const x) :=
  pack (frame ≫ left) (triangle ≫ edgeRestriction C 1)
    (by simpa only [Category.id_comp] using (endpoints (𝟙 (W q p x))).1)
    (by rw [comp_const]; simpa only [Category.id_comp] using (endpoints (𝟙 (W q p x))).2.1)

def toSource (q : A ⟶ B) (p : B ⟶ C) (x : Vertex C) :
    W q p x ⟶ paths (q ≫ p) (SSet.const x) :=
  pack (frame ≫ right) (triangle ≫ edgeRestriction C 0)
    (by simpa only [Category.id_comp] using (endpoints (𝟙 (W q p x))).2.2)
    (by rw [comp_const]; simpa only [Category.id_comp] using (conditions (𝟙 (W q p x))).2)

lemma sourceTrivial [B.Quasicategory] [C.Quasicategory] (q : A ⟶ B) (p : B ⟶ C)
    (x : Vertex C) : Kan.Trivial (toSource q p x) := by
  intro U T j hj
  have : Mono j := hj
  have : HasLiftingProperty j (right (i := 0) (q := q)) := rightTrivial q _ hj
  refine ⟨fun {a b} w => ?_⟩
  let f := q ≫ p
  let g := SSet.const (X := A) x
  have d : CommSq (a ≫ frame) j right (b ≫ base f g) := by
    constructor
    exact congrArg (· ≫ base f g) w.w
  let e := (d.lift ≫ line) ≫ act p
  have h : e ≫ tgt C = (b ≫ leg f g) ≫ src C := by
    unfold e
    rw [tgt,ev,(endsOf b).1]
    exact (congrArg (· ≫ p) (sides d.lift).2).trans (congrArg (· ≫ f) d.fac_right)
  have l : (a ≫ triangle) ≫ edgeRestriction C 2 = j ≫ e := by
    unfold e
    rw [(conditions a).1,← Category.assoc j,← Category.assoc j,d.fac_left]
  have r : (a ≫ triangle) ≫ edgeRestriction C 0 = j ≫ b ≫ leg f g :=
    congrArg (· ≫ leg f g) w.w
  obtain ⟨t,lt,rt,jt⟩ := liftSpine j e _ _ h l r
  obtain ⟨z,u,v⟩ := build d.lift t lt
    (x := x) (by rw [rt,(endsOf b).2]; exact comp_const _ x)
  refine ⟨⟨z,?_,?_⟩⟩
  · apply over_ext
    · change (j ≫ z) ≫ frame = _
      rw [Category.assoc,u]; exact d.fac_left
    · change (j ≫ z) ≫ triangle = _
      rw [Category.assoc,v]; exact jt
  · apply over_ext
    · change (z ≫ frame) ≫ right = b ≫ base f g
      rw [u]; exact d.fac_right
    · change (z ≫ triangle) ≫ edgeRestriction C 0 = b ≫ leg f g
      rw [v]; exact rt

lemma imageTrivial [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (q : A ⟶ B) (p : B ⟶ C) (x : Vertex C)
    (hf : fullyFaithful q) (hs : Function.Surjective (q.app (op ⦋0⦌))) :
    Kan.Trivial (toImage q p x) := by
  have hl : Kan.Trivial (left (i := 0) (q := q)) :=
    leftTrivial hs (fun z h => identityUniversal q hf z h.1 h.2)
  intro U T j hj
  have : Mono j := hj
  have : HasLiftingProperty j (left (i := 0) (q := q)) := hl _ hj
  refine ⟨fun {a b} w => ?_⟩
  let g := SSet.const (X := B) x
  have d : CommSq (a ≫ frame) j left (b ≫ base p g) := by
    constructor
    exact congrArg (· ≫ base p g) w.w
  let e := (d.lift ≫ line) ≫ act p
  have h : e ≫ src C = (b ≫ leg p g) ≫ src C := by
    unfold e
    rw [src,ev,(endsOf b).1]
    exact (congrArg (· ≫ p) (sides d.lift).1).trans (congrArg (· ≫ p) d.fac_right)
  have l : (a ≫ triangle) ≫ edgeRestriction C 2 = j ≫ e := by
    unfold e
    rw [(conditions a).1,← Category.assoc j,← Category.assoc j,d.fac_left]
  have r : (a ≫ triangle) ≫ edgeRestriction C 1 = j ≫ b ≫ leg p g :=
    congrArg (· ≫ leg p g) w.w
  obtain ⟨t,lt,rt,jt⟩ := liftLeft j e _ _ h ((fixedLine d.lift).post p).good l r
  obtain ⟨z,u,v⟩ := build d.lift t lt
    (x := x) (by rw [← (faceEnds t).2.1,rt,(endsOf b).2]; exact comp_const _ x)
  refine ⟨⟨z,?_,?_⟩⟩
  · apply over_ext
    · change (j ≫ z) ≫ frame = _
      rw [Category.assoc,u]; exact d.fac_left
    · change (j ≫ z) ≫ triangle = _
      rw [Category.assoc,v]; exact jt
  · apply over_ext
    · change (z ≫ frame) ≫ left = b ≫ base p g
      rw [u]; exact d.fac_right
    · change (z ≫ triangle) ≫ edgeRestriction C 1 = b ≫ leg p g
      rw [v]; exact rt

theorem changeBase [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (q : A ⟶ B) (p : B ⟶ C) (x : Vertex C)
    (hf : fullyFaithful q) (hs : Function.Surjective (q.app (op ⦋0⦌))) :
    ∃ e : paths (q ≫ p) (SSet.const x) ⟶ paths p (SSet.const x),
      CategoricalEquivalence e ∧ e ≫ base _ _ = base _ _ ≫ q ∧ e ≫ leg _ _ = leg _ _ := by
  let f := q ≫ p
  let g := SSet.const (X := A) x
  let b := base f g
  let l := leg f g
  have s : l ≫ src C = b ≫ q ≫ p := (endsOf (𝟙 (paths f g))).1
  have t : l ≫ tgt C = SSet.const x :=
    (endsOf (𝟙 (paths f g))).2.trans (comp_const b x)
  obtain ⟨a,al,ar,ae⟩ := make 0 q (b ≫ q) b (still (b ≫ q)) (stillEnd _ 0)
    (stillEnd _ 1) (stillFrozen _)
  have k : deg 0 l ≫ edgeRestriction C 2 = (a ≫ line) ≫ act p := by
    rw [degOther 0 l 2 (.inl ⟨rfl,rfl⟩),ae,stillPost,Category.assoc]
    change curry (snd _ _ ≫ l ≫ src C) = _
    rw [s]; rfl
  obtain ⟨z,u,v⟩ := build a (deg 0 l) k
    (x := x) (by rw [degId 0 l 0 (.inl rfl)]; exact t)
  have hz : z ≫ toSource q p x = 𝟙 _ := by
    apply over_ext
    · change (z ≫ frame) ≫ right = b
      rw [u,ar]
    · change (z ≫ triangle) ≫ edgeRestriction C 0 = l
      rw [v,degId 0 l 0 (.inl rfl)]
  have cz : CategoricalEquivalence z := by
    refine ⟨toSource q p x,?_,equivalentOver _ (sourceTrivial q p x) _ _ ?_⟩
    · rw [hz]; exact ⟨Iso.refl _⟩
    · rw [Category.assoc,hz,Category.comp_id,Category.id_comp]
  refine ⟨z ≫ toImage q p x,catComp cz (categoricalOfTrivial _ (imageTrivial q p x hf hs)),?_,?_⟩
  · change (z ≫ frame) ≫ left = b ≫ q
    rw [u,al]
  · change (z ≫ triangle) ≫ edgeRestriction C 1 = l
    rw [v,degId 0 l 1 (.inr rfl)]

theorem denseChangeBase [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (q : A ⟶ B) (p : B ⟶ C)
    (hf : fullyFaithful q) (hs : Function.Surjective (q.app (op ⦋0⦌)))
    (hd : dense.{v,u} (q ≫ p)) : dense.{v,u} p := by
  intro x
  obtain ⟨e,he,hb,hl⟩ := changeBase q p x hf hs
  obtain ⟨J,hJ,qJ,t,ht,c,hx,hw,hc⟩ := hd x
  refine ⟨J,hJ,qJ,t ≫ e,catComp ht he,?_⟩
  change ∃ c : Vertex (Mot.cocones ((t ≫ e) ≫ base p (SSet.const x) ≫ p)),
    c.val.1 = x ∧ Mot.legs _ c = (t ≫ e) ≫ leg p (SSet.const x) ∧ IsColimit _ c
  rw [Category.assoc,← Category.assoc e,hb,Category.assoc (base _ _),Category.assoc t e,hl]
  exact ⟨c,hx,hw,hc⟩

end Elements

theorem denseImage [A.Quasicategory] [C.Quasicategory] {j : A ⟶ C}
    (hf : fullyFaithful j) (hd : dense.{v,u} j) : dense.{v,u} (fullImage j).ι := by
  have : (fullImage j : SSet).Quasicategory := fullQuasi _
  apply Elements.denseChangeBase (factorImage j) _ (factorData j hf).1 (factorData j hf).2
  rwa [factorImage_comp]

theorem denseRaisedImage {A C : SSet.{u+1}} [A.Quasicategory] [C.Quasicategory]
    {j : A ⟶ C} (hf : fullyFaithful j) (hd : dense.{u,u+1} j) :
    dense.{u,max (u+1) v} (raise.{u+1,v}.map (fullImage j).ι) := by
  have : (fullImage j : SSet).Quasicategory := fullQuasi _
  exact Change.raiseDense (denseImage hf hd)

namespace Transport
open GeoVolumeTwo.MotMappingCopowers hiding turn
open Limits
variable {A B C T U : SSet.{u}}

def onMaps (f : A ⟶ B) (x y : Vertex A) :
    mappingSpace x y ⟶ mappingSpace (f.app _ x) (f.app _ y) :=
  restrictTo (forgetEndpoints x y ≫ act f)
    (by rw [src,ev]; have h := (mem (𝟙 (mappingSpace x y))).1
        rw [Category.id_comp] at h; rw [show evalAt A 1 0 = src A from rfl,h,const_comp])
    (by rw [tgt,ev]; have h := (mem (𝟙 (mappingSpace x y))).2
        rw [Category.id_comp] at h; rw [show evalAt A 1 1 = tgt A from rfl,h,const_comp])

lemma onMaps_eq (f : A ⟶ B) (x y : Vertex A) :
    onMaps f x y ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ act f := rfl

lemma onMaps_comp (f : A ⟶ B) (g : B ⟶ C) (x y : Vertex A) :
    onMaps (f ≫ g) x y = onMaps f x y ≫ onMaps g _ _ := by
  apply mapExt
  erw [onMaps_eq]

structure Bridge {x y z w : Vertex C} (u v : Vertex (Arr C))
    (a : T ⟶ mappingSpace x y) (b : T ⟶ mappingSpace z w) where
  low : T ⟶ Tri C
  high : T ⟶ Tri C
  bottom : low ≫ edgeRestriction C 2 = SSet.const u
  right : low ≫ edgeRestriction C 0 = b ≫ forgetEndpoints _ _
  left : high ≫ edgeRestriction C 2 = a ≫ forgetEndpoints _ _
  top : high ≫ edgeRestriction C 0 = SSet.const v
  seam : low ≫ edgeRestriction C 1 = high ≫ edgeRestriction C 1

variable {x y z w : Vertex C} {u v : Vertex (Arr C)}
variable {a a' : T ⟶ mappingSpace x y} {b b' : T ⟶ mappingSpace z w}

def Bridge.pull (s : Bridge u v a b) (r : U ⟶ T) : Bridge u v (r ≫ a) (r ≫ b) where
  low := r ≫ s.low
  high := r ≫ s.high
  bottom := by rw [Category.assoc,s.bottom,comp_const]
  right := by rw [Category.assoc,s.right,Category.assoc]
  left := by rw [Category.assoc,s.left,Category.assoc]
  top := by rw [Category.assoc,s.top,comp_const]
  seam := by rw [Category.assoc,s.seam,Category.assoc]

variable [C.Quasicategory]
structure Invertible (x z : Vertex C) (u : Vertex (Arr C)) : Prop where
  src_eq : ∀ T : SSet.{u}, SSet.const (X := T) u ≫ src C = SSet.const x
  tgt_eq : ∀ T : SSet.{u}, SSet.const (X := T) u ≫ tgt C = SSet.const z
  good : ∀ T : SSet.{u}, Good ((Pointwise.flip T C 1).symm (SSet.const u))

lemma Bridge.compareLeft (s : Bridge u v a b) (t : Bridge u v a' b)
    (hu : Invertible x z u) (hv : Invertible y w v) : GeoVolumeTwo.MotMappingCopowers.Rel a a' := by
  have := rimMono T
  let i := T ◁ ∂Δ[1].ι
  let p := fst T (Δ[1] : SSet)
  obtain ⟨l,l₂,l₀,li⟩ := liftSpine i (SSet.const u) (p ≫ b ≫ forgetEndpoints _ _)
    (both s.low t.low) (by rw [hu.tgt_eq,Category.assoc p,(mem b).1,comp_const])
    (both_ext s.bottom t.bottom) (both_ext s.right t.right)
  obtain ⟨h,h₀,h₁,hi⟩ := liftRight i (SSet.const v) (l ≫ edgeRestriction C 1)
    (both s.high t.high) (by rw [hv.tgt_eq,(faceEnds l).2.1,l₀,Category.assoc p,
      (mem b).2,comp_const]) (hv.good _) (both_ext s.top t.top)
    (by rw [← Category.assoc,li]; exact both_ext s.seam.symm t.seam.symm)
  let H := restrictTo (h ≫ edgeRestriction C 2)
    (x := x) (y := y) (by rw [← (faceEnds h).1,h₁,(faceEnds l).1,l₂,hu.src_eq])
    (by rw [(faceEnds h).2.2,h₀,hv.src_eq])
  have h₀' : ι₀ ≫ h = s.high := congrArg (ins T 0 ≫ ·) hi
  have h₁' : ι₁ ≫ h = t.high := congrArg (ins T 1 ≫ ·) hi
  refine .rel _ _ ⟨H,mapExt ?_,mapExt ?_⟩
  · rw [Category.assoc]; exact (Category.assoc _ h _).symm.trans
      ((congrArg (· ≫ edgeRestriction C 2) h₀').trans s.left)
  · rw [Category.assoc]; exact (Category.assoc _ h _).symm.trans
      ((congrArg (· ≫ edgeRestriction C 2) h₁').trans t.left)

lemma Bridge.compareRight (s : Bridge u v a b) (t : Bridge u v a b')
    (hu : Invertible x z u) (hv : Invertible y w v) :
    GeoVolumeTwo.MotMappingCopowers.Rel b b' := by
  have := rimMono T
  let i := T ◁ ∂Δ[1].ι
  let p := fst T (Δ[1] : SSet)
  obtain ⟨h,h₂,h₀,hi⟩ := liftSpine i (p ≫ a ≫ forgetEndpoints _ _) (SSet.const v)
    (both s.high t.high) (by rw [hv.src_eq,Category.assoc p,(mem a).2,comp_const])
    (both_ext s.left t.left) (both_ext s.top t.top)
  obtain ⟨l,l₂,l₁,li⟩ := liftLeft i (SSet.const u) (h ≫ edgeRestriction C 1)
    (both s.low t.low) (by rw [hu.src_eq,(faceEnds h).1,h₂,Category.assoc p,
      (mem a).1,comp_const]) (hu.good _) (both_ext s.bottom t.bottom)
    (by rw [← Category.assoc,hi]; exact both_ext s.seam t.seam)
  let H := restrictTo (l ≫ edgeRestriction C 0)
    (x := z) (y := w) (by rw [← (faceEnds l).2.2,l₂,hu.tgt_eq])
    (by rw [← (faceEnds l).2.1,l₁,(faceEnds h).2.1,h₀,hv.tgt_eq])
  have l₀' : ι₀ ≫ l = s.low := congrArg (ins T 0 ≫ ·) li
  have l₁' : ι₁ ≫ l = t.low := congrArg (ins T 1 ≫ ·) li
  refine .rel _ _ ⟨H,mapExt ?_,mapExt ?_⟩
  · rw [Category.assoc]; exact (Category.assoc _ l _).symm.trans
      ((congrArg (· ≫ edgeRestriction C 0) l₀').trans s.right)
  · rw [Category.assoc]; exact (Category.assoc _ l _).symm.trans
      ((congrArg (· ≫ edgeRestriction C 0) l₁').trans t.right)

lemma solve (hu : Invertible x z u) (hv : Invertible y w v)
    (a : T ⟶ mappingSpace x y) :
    ∃ b : T ⟶ mappingSpace z w, Nonempty (Bridge u v a b) := by
  obtain ⟨h,h₂,h₀⟩ := Comparison.compose (a ≫ forgetEndpoints x y) (SSet.const v)
    (by rw [(mem a).2,hv.src_eq])
  obtain ⟨l,l₂,l₁,_⟩ := liftLeft (initial.to T) (SSet.const u) (h ≫ edgeRestriction C 1)
    (initial.to _) (by rw [hu.src_eq,(faceEnds h).1,h₂,(mem a).1]) (hu.good _)
    (by subsingleton) (by subsingleton)
  let b := restrictTo (l ≫ edgeRestriction C 0)
    (x := z) (y := w) (by rw [← (faceEnds l).2.2,l₂,hu.tgt_eq])
    (by rw [← (faceEnds l).2.1,l₁,(faceEnds h).2.1,h₀,hv.tgt_eq])
  exact ⟨b,⟨⟨l,h,l₂,rfl,h₂,h₀,l₁⟩⟩⟩

lemma weakOfBridge (hu : Invertible x z u) (hv : Invertible y w v)
    (f : mappingSpace z w ⟶ mappingSpace x y) (s : Bridge u v f (𝟙 _)) :
    WeakEquivalence f := by
  have := mappingKan x y
  have := mappingKan z w
  obtain ⟨g,⟨t⟩⟩ := solve hu hv (𝟙 (mappingSpace x y))
  apply isoOfInverse f g
  · have h := t.pull f
    rw [Category.comp_id] at h
    exact h.compareRight s hu hv
  · have h := s.pull g
    rw [Category.comp_id] at h
    exact h.compareLeft t hu hv

lemma flipNamed (f : A ⟶ B) :
    Pointwise.flip A B 0 (Named f) = f ≫ diagonal Δ[0] B := by
  rw [flip_def,yonedaEquiv_symm_zero,constName,uncurry_natural_left,name,uncurry_curry]
  apply uncurry_injective
  rw [uncurry_curry,uncurry_natural_left,diagonal,uncurry_curry]
  rfl

lemma homotopy {f g : C ⟶ C} (h : NaturallyEquivalent f g) :
    ∃ H : C ⟶ Arr C, H ≫ src C = f ∧ H ≫ tgt C = g ∧
      ∀ x : Vertex C, Invertible (f.app _ x) (g.app _ x) (H.app _ x) := by
  have : (Mapping C C).Quasicategory := GeoVolumeTwo.MotMappingCore.exponentials.2 _ _
  obtain ⟨e,he⟩ := Pointwise.representative h.some.hom
  have hh : Good e.edge := by
    apply (good_iff e).mpr
    rw [he]
    exact ⟨h.some.inv,h.some.hom_inv_id,h.some.inv_hom_id⟩
  let H := Pointwise.flip C C 1 e.edge
  have m := diagZeroMono C
  have L : H ≫ src C = f := by
    apply (cancel_mono (diagonal Δ[0] C)).mp
    have z := flip_ends H 1
    unfold H at z
    rw [Equiv.symm_apply_apply,e.src_eq] at z
    exact (Category.assoc _ _ _).trans (z.symm.trans (flipNamed f))
  have R : H ≫ tgt C = g := by
    apply (cancel_mono (diagonal Δ[0] C)).mp
    have z := flip_ends H 0
    unfold H at z
    rw [Equiv.symm_apply_apply,e.tgt_eq] at z
    exact (Category.assoc _ _ _).trans (z.symm.trans (flipNamed g))
  refine ⟨H,L,R,fun x => ⟨?_,?_,?_⟩⟩
  · intro T; rw [← const_comp,Category.assoc,L,const_comp]
  · intro T; rw [← const_comp,Category.assoc,R,const_comp]
  · intro T
    have k := good_map (Diagram.evaluate C x) hh
    have l := eval_flip H x
    rw [show (Pointwise.flip C C 1).symm H = e.edge from Equiv.symm_apply_apply _ _] at l
    have v : Good (readSimplex (SSet.const (X := pt) (H.app _ x))) := by
      rw [readSimplex,← l]; exact k
    have w := readGood _ v T
    rwa [comp_const] at w

lemma endoWeak (f : C ⟶ C) (h : NaturallyEquivalent f (𝟙 C)) (x y : Vertex C) :
    WeakEquivalence (onMaps f x y) := by
  obtain ⟨H,L,R,k⟩ := homotopy h
  let d := forgetEndpoints x y
  let W := d ≫ act H
  have s : d ≫ src C = SSet.const x := (mem (𝟙 (mappingSpace x y))).1
  have t : d ≫ tgt C = SSet.const y := (mem (𝟙 (mappingSpace x y))).2
  refine weakOfBridge (k x) (k y) _ ⟨Square.tri W 0,Square.tri W 1,?_,?_,?_,?_,Square.seam W⟩
  · unfold W; rw [Square.bottom,src,ev,s,const_comp]
  · unfold W; rw [Square.right,Category.assoc,act,act,← CategoryTheory.Functor.map_comp,R,
      CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]; rfl
  · unfold W; rw [Square.left,Category.assoc,act,act,← CategoryTheory.Functor.map_comp,L]; rfl
  · unfold W; rw [Square.top,tgt,ev,t,const_comp]

lemma three {X Y Z W : Type u} {f : X → Y} {g : Y → Z} {k : Z → W}
    (h : Function.Bijective (g ∘ f)) (l : Function.Bijective (k ∘ g)) : Function.Bijective f := by
  refine ⟨Function.Injective.of_comp h.1, fun y => ?_⟩
  obtain ⟨x,hx⟩ := h.2 (g y)
  exact ⟨x,Function.Injective.of_comp l.1 hx⟩

lemma weakThree {D : SSet.{u}} [A.KanComplex] [B.KanComplex] [D.KanComplex]
    {K : SSet.{u}} [K.KanComplex] (f : A ⟶ B) (g : B ⟶ D) (k : D ⟶ K)
    (h : WeakEquivalence (f ≫ g)) (l : WeakEquivalence (g ≫ k)) : WeakEquivalence f := by
  rw [weakIso] at h l ⊢
  constructor
  · have e := h.1
    have t := l.1
    rw [compZero] at e t
    exact three e t
  · intro n x
    have e := h.2 n x
    have t := l.2 n (f.app _ x)
    rw [groupComp] at e t
    exact three e t

lemma faithful [B.Quasicategory] {f : C ⟶ B} (e : CategoricalEquivalence f) (x y : Vertex C) :
    WeakEquivalence (onMaps f x y) := by
  obtain ⟨g,l,r⟩ := e
  have h := endoWeak _ l x y
  have k := endoWeak _ r (f.app _ x) (f.app _ y)
  rw [onMaps_comp] at h k
  have := mappingKan x y
  have := mappingKan (f.app _ x) (f.app _ y)
  have := mappingKan (g.app _ (f.app _ x)) (g.app _ (f.app _ y))
  have := mappingKan (f.app _ (g.app _ (f.app _ x))) (f.app _ (g.app _ (f.app _ y)))
  have := mappingKan ((f ≫ g).app _ x) ((f ≫ g).app _ y)
  have := mappingKan ((g ≫ f).app _ (f.app _ x)) ((g ≫ f).app _ (f.app _ y))
  exact weakThree _ _ _ h k

theorem fullyFaithfulOfCategorical [B.Quasicategory] {f : C ⟶ B}
    (e : CategoricalEquivalence f) : fullyFaithful f :=
  fun x y => ⟨onMaps f x y,onMaps_eq f x y,faithful e x y⟩

lemma compositeCocone (f : A ⟶ C) (d : Vertex (Mot.cocones f)) (x : Vertex C) :
    ∃ (e : mappingSpace (apex f d) x ⟶ mappingSpace (Named f) ((diagonal A C).app _ x))
      (t : mappingSpace (apex f d) x ⟶ Tri (Mapping A C)),
      t ≫ edgeRestriction _ 2 = SSet.const d.val.2 ∧
      t ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act (diagonal A C) ∧
      t ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _ := by
  obtain ⟨l,r⟩ := barIncl 0 d x
  obtain ⟨t,lt,rt⟩ := Comparison.compose _ _ r
  have s : (t ≫ edgeRestriction _ 1) ≫ src _ = SSet.const (Named f) := by
    rw [(faceEnds t).1,lt,(barEnds d _).1]
    rw [const_comp]; rfl
  have k : (t ≫ edgeRestriction _ 1) ≫ tgt _ = SSet.const ((diagonal A C).app _ x) := by
    rw [(faceEnds t).2.1,rt,tgt,ev]
    have h := (mem (𝟙 (mappingSpace (apex f d) x))).2
    rw [Category.id_comp] at h
    change (forgetEndpoints (apex f d) x ≫ tgt C) ≫ _ = _
    rw [h,const_comp]; rfl
  exact ⟨restrictTo _ s k,t,lt,rt,rfl⟩

lemma comparisonWeak [T.KanComplex] {x y : Vertex C}
    {a b : T ⟶ mappingSpace x y} (wa : WeakEquivalence a)
    (t s : T ⟶ Tri C) (ta : t ≫ edgeRestriction _ 1 = a ≫ forgetEndpoints _ _)
    (sb : s ≫ edgeRestriction _ 1 = b ≫ forgetEndpoints _ _)
    (l : t ≫ edgeRestriction _ 2 = s ≫ edgeRestriction _ 2)
    (r : t ≫ edgeRestriction _ 0 = s ≫ edgeRestriction _ 0) : WeakEquivalence b := by
  have := mappingKan x y
  apply (weakIso _).mpr
  refine (moveIso ?_).mp ((weakIso _).mp wa)
  refine compareTriangles t s ta sb r (fst _ _ ≫ t ≫ edgeRestriction _ 2) ?_ ?_ ?_ ?_
  · rw [ι₀_fst_assoc]
  · rw [ι₁_fst_assoc,l]
  · rw [Category.assoc,← (faceEnds t).1,ta,(mem a).1,comp_const]
  · rw [Category.assoc,← Category.assoc t,(faceEnds t).2.2,Category.assoc]

lemma cancelWeak [A.KanComplex] [B.KanComplex] [T.KanComplex] {a : A ⟶ B} {b : B ⟶ T}
    (hb : WeakEquivalence b) (h : WeakEquivalence (a ≫ b)) : WeakEquivalence a := by
  rw [weakIso] at hb h ⊢
  refine ⟨?_,fun n x => ?_⟩
  · have k := h.1
    rwa [compZero,Function.Bijective.of_comp_iff' hb.1] at k
  · have k := h.2 n x
    rwa [groupComp,Function.Bijective.of_comp_iff' (hb.2 _ _)] at k

lemma preDiag (r : B ⟶ A) (C : SSet.{u}) :
    diagonal A C ≫ (MonoidalClosed.pre r).app C = diagonal B C := by
  apply uncurry_injective
  rw [uncurry_pre_app,diagonal,diagonal,uncurry_curry,uncurry_curry]; rfl

omit [C.Quasicategory] in
lemma preDiagApp (r : B ⟶ A) (x : Vertex C) :
    ((MonoidalClosed.pre r).app C).app _ ((diagonal A C).app _ x) =
      (diagonal B C).app _ x := by
  rw [diagonalNamed,diagonalNamed,namedPre,comp_const]

lemma postFace (t : T ⟶ Tri A) (p : A ⟶ B) (i : Fin 3) :
    (t ≫ (ihom Δ[2]).map p) ≫ edgeRestriction B i = (t ≫ edgeRestriction A i) ≫ act p := by
  rw [Category.assoc,edgeRestriction,← pre_comm_ihom_map,← Category.assoc]
  rfl

theorem reflectColimit {r : B ⟶ A} (hr : CategoricalEquivalence r)
    (f : A ⟶ C) (c : Vertex (Mot.cocones f)) (d : Vertex (Mot.cocones (r ≫ f)))
    (hx : apex (r ≫ f) d = apex f c)
    (hl : d.val.2 = (act ((MonoidalClosed.pre r).app C)).app _ c.val.2)
    (hd : IsColimit _ d) : IsColimit f c := by
  apply (isColimit_iff f c).mpr
  intro x
  obtain ⟨a,t,l,m,n⟩ := compositeCocone f c x
  refine ⟨a,t,?_,l,m,n⟩
  let p := (MonoidalClosed.pre r).app C
  have H := (isColimit_iff _ d).mp hd x
  rw [hx,hl,← namedPre r f,← preDiagApp r x] at H
  obtain ⟨b,s,hb,sl,sm,sn⟩ := H
  have := mappingKan (apex f c) x
  have := mappingKan (Named f) ((diagonal A C).app _ x)
  have := mappingKan (p.app _ (Named f)) (p.app _ ((diagonal A C).app _ x))
  apply cancelWeak (faithful (catPre hr C) (Named f) ((diagonal A C).app _ x))
  apply comparisonWeak hb s (t ≫ (ihom Δ[2]).map p) sn
  · rw [postFace,n,Category.assoc,Category.assoc a,onMaps_eq]
  · rw [sl,postFace,l,const_comp]
  · rw [sm,postFace,m,Category.assoc,act,act,← CategoryTheory.Functor.map_comp]
    rw [show diagonal A C ≫ p = diagonal B C from preDiag r C]

lemma unnameNamed (f : A ⟶ B) : unname (Named f) = f := by
  rw [unname,constName,uncurry_natural_left,name,uncurry_curry]
  change (ρ_ A).inv ≫ (ρ_ A).hom ≫ f = _
  rw [Iso.inv_hom_id_assoc]

lemma namedUnname (e : Vertex (Mapping A B)) : Named (unname e) = e := by
  have h : name (unname e) = SSet.const e := by
    rw [name,unname,Iso.hom_inv_id_assoc,curry_uncurry]
  rw [Named,h,constVertex]

open GeoVolumeTwo.MotMappingPointwise.Family

omit [C.Quasicategory] in
lemma turnTwice (f : A ⟶ Mapping B C) : turn (turn f) = f := by
  rw [turn,turn,uncurry_curry]
  simp

omit [C.Quasicategory] in
lemma legsName (f : A ⟶ C) (c : Vertex (Mot.cocones f)) :
    Named (turn (Mot.legs f c)) = c.val.2 := by
  change Named (turn (turn (unname c.val.2))) = _
  rw [turnTwice,namedUnname]

omit [C.Quasicategory] in
lemma turnPre (r : B ⟶ A) (e : A ⟶ Arr C) :
    turn (r ≫ e) = turn e ≫ (MonoidalClosed.pre r).app C := by
  apply uncurry_injective
  rw [uncurry_pre_app,turn,turn,uncurry_curry,uncurry_curry,uncurry_natural_left]
  rfl

theorem reflectLegs {r : B ⟶ A} (hr : CategoricalEquivalence r)
    (f : A ⟶ C) (c : Vertex (Mot.cocones f)) (d : Vertex (Mot.cocones (r ≫ f)))
    (hx : d.val.1 = c.val.1)
    (hl : Mot.legs _ d = r ≫ Mot.legs _ c)
    (hd : IsColimit _ d) : IsColimit f c := by
  apply reflectColimit hr f c d hx _ hd
  calc
    _ = Named (turn (Mot.legs _ d)) := (legsName _ d).symm
    _ = _ := by rw [hl,turnPre,← namedPost,legsName]

omit [C.Quasicategory] in
lemma turnEndpoint (e : A ⟶ Arr C) (i : Fin 2) :
    (evalAt _ 1 i).app _ (Named (turn e)) = Named (e ≫ evalAt C 1 i) := by
  have h : name (turn e) ≫ evalAt _ 1 i = name (e ≫ evalAt C 1 i) := by
    rw [← end_uncurry,name,uncurry_curry,← Category.assoc,turn,
      name,← curry_natural_left,← end_uncurry]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit

omit [C.Quasicategory] in
lemma realizeCocone (f : A ⟶ C) (x : Vertex C) (e : A ⟶ Arr C) (s : e ≫ src C = f)
    (t : e ≫ tgt C = SSet.const x) :
    ∃ c : Vertex (Mot.cocones f), c.val.1 = x ∧ Mot.legs f c = e := by
  let c : Vertex (Mot.cocones f) := ⟨(x,Named (turn e)),by
    apply Prod.ext
    · change (fixedDiagram f).app _ x = (evalAt _ 1 0).app _ (Named (turn e))
      rw [turnEndpoint,show e ≫ evalAt C 1 0 = f from s]; rfl
    · change (diagonal A C).app _ x = (evalAt _ 1 1).app _ (Named (turn e))
      rw [turnEndpoint,show e ≫ evalAt C 1 1 = _ from t,diagonalNamed]⟩
  refine ⟨c,rfl,?_⟩
  change turn (unname (Named (turn e))) = e
  rw [unnameNamed,turnTwice]

lemma canonicalDensity {j : A ⟶ C} (h : dense.{v,u} j) (x : Vertex C) :
    ∃ c : Vertex (Mot.cocones (objects j x ≫ j)), c.val.1 = x ∧
      Mot.legs _ c = arrows j x ∧ IsColimit _ c := by
  have e := endsOf (𝟙 (elements j x))
  rw [Category.id_comp,Category.id_comp,comp_const] at e
  obtain ⟨c,hx,hl⟩ := realizeCocone (objects j x ≫ j) x (arrows j x) e.1 e.2
  refine ⟨c,hx,hl,?_⟩
  obtain ⟨J,_,_,r,hr,d,hd,hw,hc⟩ := h x
  exact reflectLegs hr _ c d (hd.trans hx.symm) (by rw [hl]; exact hw) hc

omit [C.Quasicategory] in
lemma turnPost (p : B ⟶ C) (e : A ⟶ Arr B) :
    turn (e ≫ act p) = turn e ≫ (ihom A).map p := by
  apply uncurry_injective
  rw [uncurry_natural_right,turn,turn,uncurry_curry,uncurry_curry,act,uncurry_natural_right,
    Category.assoc]

omit [C.Quasicategory] in
lemma legsImage {p : B ⟶ C} {f : A ⟶ B} {c : Vertex (Mot.cocones f)}
    {d : Vertex (Mot.cocones (f ≫ p))} (h : Diagram.imageCocone p f c d) :
    Mot.legs _ d = Mot.legs _ c ≫ act p := by
  suffices e : Named (turn (Mot.legs _ d)) = Named (turn (Mot.legs _ c ≫ act p)) by
    have w := congrArg (fun z => turn (unname z)) e
    rwa [unnameNamed,unnameNamed,turnTwice,turnTwice] at w
  rw [turnPost,← namedPost,legsName,legsName]
  exact h.2

omit [C.Quasicategory] in
theorem extensionOfPreserves [B.Quasicategory] (j : A ⟶ B) (p : B ⟶ C)
    (hd : dense.{v,u} j) (hs : ∀ x : Vertex B, Small.{v} (elements j x).N)
    (hp : preserves.{v,u} (Named p)) : PointwiseExtension j p := by
  change ∀ J : SSet.{u}, Small.{v} J.N → ∀ (f : J ⟶ B) (c : Vertex (Mot.cocones f)),
    IsColimit f c → ∃ d, Diagram.imageCocone (unname (Named p)) f c d ∧ IsColimit _ d at hp
  rw [unnameNamed] at hp
  intro x
  obtain ⟨c,hx,hl,hc⟩ := canonicalDensity hd x
  obtain ⟨d,e,k⟩ := hp _ (hs x) _ c hc
  refine ⟨d,?_,?_,k⟩
  · rw [e.1,hx]
  · rw [legsImage e,hl]

end Transport

open Transport
lemma Change.smallN {X : SSet.{v}} {Y : SSet.{w}} (e : Change X Y)
    (h : FunctorToTypes.Small.{u} X) : Small.{u} Y.N := by
  have hs (n : ℕ) : Small.{u} (Y.nonDegenerate n) := by
    have := h (op ⦋n⦌)
    have := small_of_injective (e.atLevel (op ⦋n⦌)).symm.injective
    infer_instance
  exact small_of_surjective (f := fun z : Σ n : ℕ, Y.nonDegenerate n => N.mk _ z.2.property)
    (fun z => ⟨⟨z.dim,z.simplex,z.nonDegenerate⟩,rfl⟩)

section Application
variable {B : SSet.{u+1}}

theorem smallElements (h : Small.{u} B.N) (j : B ⟶ presheaves B)
    (x : Vertex (raise.{u+1,v}.obj (presheaves B))) :
    Small.{u} (elements (inclusion.{u,v} j) x).N := by
  obtain ⟨y,rfl⟩ := ((Change.up.{u+1,v} (presheaves B)).atLevel _).surjective x
  let a := Change.up.{u+1,v} (fullImage j : SSet)
  let b := Change.up.{u+1,v} (presheaves B)
  let e := Change.path (Change.matUp.{u+1,v} (fullImage j).ι) (Change.matConst a b y)
  exact e.smallN (smallPathsLevels h (smallImageLevels h j) _ _)

theorem pointwiseOfPreserves [B.Quasicategory] (h : Small.{u} B.N)
    (j : B ⟶ presheaves B) (hf : fullyFaithful j) (hd : dense.{u,u+1} j)
    {E : SSet.{max (u+1) v}} (p : raise.{u+1,v}.obj (presheaves B) ⟶ E)
    (hp : preserves.{u,max (u+1) v} (Named p)) :
    PointwiseExtension (inclusion.{u,v} j) p := by
  have : Spaces.{u}.Quasicategory := GeoVolumeTwo.MotMappingCore.spaces.1
  have : (presheaves B).Quasicategory := GeoVolumeTwo.MotMappingCore.exponentials.2 B.op Spaces
  have := (Change.up.{u+1,v} (presheaves B)).quasi
  exact extensionOfPreserves _ p (denseRaisedImage hf hd) (smallElements h j) hp

end Application
namespace Relative
open Transport Family
variable {J K E : SSet.{u}}

abbrev FirstPoint {n : ℕ} (x : K _⦋n⦌) : Vertex K :=
  (SSet.yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm 0)

abbrev Initial (x : Vertex (Total 0 J E)) := Universal 0 (Frame.pin x)

/-- Fill a relative family of cocones. Only the initial vertices of
unprescribed simplices need universal cocones on the prescribed part. -/
theorem extend [E.Quasicategory] (J : SSet.{u}) (b : K ⟶ Mapping J E)
    (S : K.Subcomplex) (a : (S : SSet) ⟶ Total 0 J E)
    (ha : a ≫ Frame.proj = S.ι ≫ b)
    (P : Vertex K → Prop)
    (start : ∀ (n : ℕ) (x : K _⦋n+1⦌), x ∉ S.obj _ → P (FirstPoint x))
    (init : ∀ t : Vertex (S : SSet), P t.val → Initial (a.app _ t))
    (existsColim : ∀ t : Vertex K, t ∉ S.obj _ →
      ∃ c, IsColimit (unname (b.app _ t)) c) :
    ∃ d : K ⟶ Total 0 J E, d ≫ Frame.proj = b ∧ S.ι ≫ d = a ∧
      ∀ t : Vertex K, P t → Initial (d.app _ t) := by
  classical
  have choose (t : Vertex K) : ∃ v : Vertex (Total 0 J E),
      Frame.proj.app _ v = b.app _ t ∧ (P t → Initial v) ∧
      ∀ h : t ∈ S.obj _, a.app _ ⟨t,h⟩ = v := by
    by_cases h : t ∈ S.obj _
    · refine ⟨a.app _ ⟨t,h⟩,?_,init ⟨t,h⟩,fun _ => rfl⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app ha (op ⦋0⦌))
        (show Vertex (S : SSet) from ⟨t,h⟩)
    have h' : ∃ c : Vertex (Span 0 (SSet.const (b.app _ t)) (diagonal J E)), Universal 0 c := by
      have e : SSet.const (X := E) (b.app _ t) = fixedDiagram (unname (b.app _ t)) := by
        rw [fixedDiagram,← constName,namedUnname]
      rw [e]
      exact existsColim t h
    obtain ⟨v,l,r⟩ := Frame.chooseVertex 0 (diagonal J E) _ h'
    exact ⟨v,l,fun _ => r,fun h₁ => (h h₁).elim⟩
  choose v hv hu hw using choose
  have := Frame.inner 0 (diagonal J E)
  obtain ⟨d,l,r,k⟩ := relativeLift Frame.proj b S a ha v hv (fun x => hw _ x.property)
    (fun n x hx => Frame.localOfUniversal _ _ (hu _ (start n x hx)))
  exact ⟨d,l,r,fun t h => by rw [k]; exact hu _ h⟩

lemma firstZero {n m : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌) (h : x ∉ (∂Δ[n]).obj _) :
    stdSimplex.obj₀Equiv (FirstPoint (K := Δ[n]) x) = 0 := by
  have e : Function.Surjective (stdSimplex.asOrderHom x) := not_not.mp h
  obtain ⟨i,hi⟩ := e 0
  exact le_antisymm (((stdSimplex.asOrderHom x).monotone (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _)

/-- The boundary problem over a simplex with a second simplex of parameters. -/
theorem extendPrism [E.Quasicategory] (J : SSet.{u}) (hJ : Small.{v} J.N)
    (he : HasSmallColimits.{u,v} E) (m n : ℕ) (b : Δ[m] ⊗ Δ[n] ⟶ Mapping J E)
    (a : ((∂Δ[m]).unionProd ∂Δ[n] : SSet) ⟶ Total 0 J E)
    (ha : a ≫ Frame.proj = ((∂Δ[m]).unionProd ∂Δ[n]).ι ≫ b)
    (hi : ∀ t : Vertex ((∂Δ[m]).unionProd ∂Δ[n] : SSet),
      stdSimplex.obj₀Equiv t.val.1 = 0 → Initial (a.app _ t)) :
    ∃ d : Δ[m] ⊗ Δ[n] ⟶ Total 0 J E, d ≫ Frame.proj = b ∧
      ((∂Δ[m]).unionProd ∂Δ[n]).ι ≫ d = a ∧
      ∀ t : Vertex (Δ[m] ⊗ Δ[n]), stdSimplex.obj₀Equiv t.1 = 0 → Initial (d.app _ t) := by
  refine extend J b _ a ha (fun t => stdSimplex.obj₀Equiv t.1 = 0) ?_ hi (fun _ _ => he _ hJ _)
  intro k x hx
  exact firstZero x.1 (fun h => hx ((Subcomplex.mem_unionProd_iff ∂Δ[m] ∂Δ[n] x).mpr (.inr h)))

variable {A C : SSet.{u}}
lemma atTurn (a : K ⟶ Mapping C E) (t : Vertex K) :
    turn a ≫ Diagram.evaluate E t = unname (a.app _ t) := by
  have h := turnAt (turn a) t
  rw [turnTwice] at h
  exact (unnameNamed _).symm.trans (congrArg unname h.symm)

lemma turnPrecomp (a : K ⟶ Mapping C E) (f : J ⟶ C) :
    turn (f ≫ turn a) = a ≫ (MonoidalClosed.pre f).app E := by
  apply uncurry_injective
  rw [uncurry_pre_app,turn,uncurry_curry,uncurry_natural_left,turn,uncurry_curry]
  rfl

lemma initialOfCone (f : J ⟶ E) (c : Vertex (Mot.cocones f)) (hc : IsColimit f c)
    (z : Vertex (Total 0 J E)) (hz : Frame.proj.app _ z = Named f)
    (ht : Frame.tip.app _ z = c.val.1) (hl : Frame.line.app _ z = c.val.2) :
    Initial z := by
  have w : SSet.const (Frame.proj.app _ z) = fixedDiagram f := by rw [hz,fixedDiagram,← constName]
  have aux (p : E ⟶ Mapping J E) (h : SSet.const (Frame.proj.app _ z) = p)
      (d : Vertex (paths p (diagonal J E))) (dt : Frame.tip.app _ z = d.val.1)
      (dl : Frame.line.app _ z = d.val.2) (hd : Universal 0 d) : Initial z := by
    subst p
    have e : Frame.pin z = d := Subtype.ext (Prod.ext dt dl)
    unfold Initial; rw [e]; exact hd
  exact aux _ w c ht hl hc

lemma familyOfCone (f : J ⟶ C) (c : Vertex (Mot.cocones f)) (a : K ⟶ Mapping C E)
    (ha : ∀ t : Vertex K, ∃ d, Diagram.imageCocone (unname (a.app _ t)) f c d ∧ IsColimit _ d) :
    ∃ z : K ⟶ Total 0 J E, z ≫ Frame.proj = a ≫ (MonoidalClosed.pre f).app E ∧
      z ≫ Frame.tip = a ≫ Diagram.evaluate E c.val.1 ∧
      (∀ t : Vertex K, Initial (z.app _ t)) ∧
      Represents (i := 0) (f := f ≫ turn a) ((mapCocone f (turn a)).app _ c) z := by
  obtain ⟨z,hz⟩ := Family.rep (i := 0) (f := f ≫ turn a) ((mapCocone f (turn a)).app _ c)
  refine ⟨z,hz.base.trans (turnPrecomp a f),?_,?_,hz⟩
  · have h := hz.witness.obj
    erw [Category.assoc,const_comp] at h
    change fst K pt ≫ z ≫ Frame.tip = uncurry (SSet.const ((turn a).app _ c.val.1)) at h
    rw [turnAt,constName,uncurry_natural_left,name,uncurry_curry] at h
    apply (cancel_epi (ρ_ K).hom).mp
    exact h
  · intro t
    obtain ⟨d,hd,hi⟩ := ha t
    obtain ⟨u,v⟩ := hz.point t
    apply initialOfCone _ d hi
    · change (z ≫ Frame.proj).app _ t = _
      rw [hz.base,turnAt,Category.assoc,atTurn]
    · rw [hd.1,← atTurn]
      exact u
    · rw [hd.2,← atTurn]
      unfold act at v
      rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
      exact v

theorem extendObject [C.Quasicategory] [E.Quasicategory]
    (j : A ⟶ C) (hd : dense.{v,u} j)
    (hs : ∀ x : Vertex C, Small.{v} (elements j x).N)
    (he : HasSmallColimits.{u,v} E)
    (S : K.Subcomplex) (a : (S : SSet) ⟶ Mapping C E) (b : K ⟶ Mapping A E)
    (ha : ∀ t : Vertex (S : SSet), preserves.{v,u} (a.app _ t))
    (h : a ≫ (MonoidalClosed.pre j).app E = S.ι ≫ b) (x : Vertex C) :
    ∃ (c : Vertex (Mot.cocones (objects j x ≫ j))) (z : K ⟶ Total 0 (elements j x) E),
      c.val.1 = x ∧ Mot.legs _ c = arrows j x ∧ IsColimit _ c ∧
      z ≫ Frame.proj = b ≫ (MonoidalClosed.pre (objects j x)).app E ∧
      S.ι ≫ z ≫ Frame.tip = a ≫ Diagram.evaluate E x ∧
      (∀ t : Vertex K, Initial (z.app _ t)) ∧
      Represents (i := 0) (f := (objects j x ≫ j) ≫ turn a)
        ((mapCocone _ (turn a)).app _ c) (S.ι ≫ z) := by
  obtain ⟨c,hx,hl,hc⟩ := canonicalDensity hd x
  obtain ⟨d,u,v,hv,hr⟩ := familyOfCone _ c a (fun t => ha t _ (hs x) _ c hc)
  rw [pre_map,NatTrans.comp_app,← Category.assoc a,h,Category.assoc S.ι] at u
  obtain ⟨z,p,q,r⟩ := extend _ _ S d u (fun _ => True) (fun _ _ _ => trivial)
    (fun t _ => hv t) (fun _ _ => he _ (hs x) _)
  refine ⟨c,z,hx,hl,hc,p,?_,fun t => r t trivial,?_⟩
  · rw [← Category.assoc,q,v,hx]
  · rwa [q]

end Relative

open Transport
section Reduction
variable {A C E : SSet.{u}}

lemma extendByKan [C.Quasicategory] (i : A ⟶ C) (hd : dense.{v,u} i)
    (hs : ∀ x : Vertex C, Small.{v} (elements i x).N)
    (hk : KanFamilies i E)
    (hp : ∀ p : C ⟶ E, PointwiseExtension i p → preserves.{v,u} (Named p)) :
    ExtendsAlong.{u,v} i E := by
  intro n a b ha hab
  have h (t : Vertex (∂Δ[n] : SSet)) :
      PointwiseExtension i (unname ((curry a).app _ t)) := by
    apply extensionOfPreserves i _ hd hs
    rw [namedUnname]; exact ha _
  have k : curry a ≫ (MonoidalClosed.pre i).app E = ∂Δ[n].ι ≫ curry b := by
    apply uncurry_injective
    rw [uncurry_pre_app,uncurry_natural_left,uncurry_curry,uncurry_curry,hab]
  obtain ⟨d,s,t,hv⟩ := hk n (curry a) (curry b) h k
  refine ⟨uncurry d,?_,?_,?_⟩
  · rw [← uncurry_natural_left,s,uncurry_curry]
  · rw [← uncurry_pre_app,t,uncurry_curry]
  · intro x
    have z := hp _ (hv x)
    rwa [curry_uncurry,← namedUnname (d.app _ x)]

end Reduction

section
variable {B : SSet.{u+1}}

/-- Two remaining ingredients in the free cocompletion argument. -/
theorem restrictionOfPointwise
    (extensions : ∀ (B : SSet.{u+1}) [B.Quasicategory], Small.{u} B.N →
      ∀ j : B ⟶ presheaves B, represents j → fullyFaithful j → dense.{u,u+1} j →
      ∀ E : SSet.{max (u+1) v}, E.Quasicategory → HasSmallColimits.{max (u+1) v,u} E →
      KanFamilies (inclusion.{u,v} j) E)
    (preservation : ∀ (B : SSet.{u+1}) [B.Quasicategory], Small.{u} B.N →
      ∀ j : B ⟶ presheaves B, represents j → fullyFaithful j → dense.{u,u+1} j →
      ∀ E : SSet.{max (u+1) v}, E.Quasicategory → HasSmallColimits.{max (u+1) v,u} E →
      ∀ p : raise.{u+1,v}.obj (presheaves B) ⟶ E, PointwiseExtension (inclusion.{u,v} j) p →
        preserves.{u,max (u+1) v} (Named p)) :
    ReductionCompletion.Expected.restriction.{u,v} := by
  intro B _ h j hr hf hd
  have : Spaces.{u}.Quasicategory := GeoVolumeTwo.MotMappingCore.spaces.1
  have : (presheaves B).Quasicategory := GeoVolumeTwo.MotMappingCore.exponentials.2 B.op Spaces
  have := (Change.up.{u+1,v} (presheaves B)).quasi
  apply freeOfRaisedImage.{u+1,v,u} j hf
  apply freeOfExtensions
  intro E hE he
  exact extendByKan (inclusion.{u,v} j) (denseRaisedImage hf hd) (smallElements h j)
    (extensions B h j hr hf hd E hE he) (preservation B h j hr hf hd E hE he)

end
namespace Contraction
open Transport Family
open GeoVolumeTwo.MotMappingCopowers hiding turn
variable {A B C J T : SSet.{u}}

lemma constantArrow (d : T ⟶ Arr A) (x : Vertex B) :
    d ≫ act (SSet.const x) = SSet.const (frozen Δ[1] x) := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,frozenEq,comp_const]

lemma deg0 (d : T ⟶ Arr A) (x : Vertex A) (s : d ≫ src A = SSet.const x) :
    deg 0 d ≫ edgeRestriction _ 2 = SSet.const (frozen Δ[1] x) := by
  rw [degConst 0 d d x 2 s (.inl ⟨rfl,rfl⟩),constantArrow]

lemma deg1 (d : T ⟶ Arr A) (x : Vertex A) (s : d ≫ tgt A = SSet.const x) :
    deg 1 d ≫ edgeRestriction _ 0 = SSet.const (frozen Δ[1] x) := by
  rw [degConst 1 d d x 0 s (.inr ⟨rfl,rfl⟩),constantArrow]

lemma sameComposite [C.Quasicategory] {x y : Vertex C} {a b : T ⟶ mappingSpace x y}
    (s t : T ⟶ Tri C) (d : s ≫ edgeRestriction C 1 = a ≫ forgetEndpoints _ _)
    (e : t ≫ edgeRestriction C 1 = b ≫ forgetEndpoints _ _)
    (l : s ≫ edgeRestriction C 2 = t ≫ edgeRestriction C 2)
    (r : s ≫ edgeRestriction C 0 = t ≫ edgeRestriction C 0) :
    GeoVolumeTwo.MotMappingCopowers.Rel a b := by
  refine compareTriangles s t d e r (fst _ _ ≫ s ≫ edgeRestriction _ 2) ?_ ?_ ?_ ?_
  · rw [ι₀_fst_assoc]
  · rw [ι₁_fst_assoc,l]
  · rw [Category.assoc,← (faceEnds s).1,d,(mem a).1,comp_const]
  · rw [Category.assoc,← Category.assoc s,(faceEnds s).2.2,Category.assoc]

lemma lineHomotopy {r : C ⟶ A} {g : A ⟶ C} (H : C ⟶ Arr C)
    (s : H ≫ src C = 𝟙 _) (t : H ≫ tgt C = r ≫ g)
    {y : Vertex C} {x : Vertex A} (v : H.app _ (g.app _ x) = frozen Δ[1] (g.app _ x))
    {a : T ⟶ mappingSpace (r.app _ y) x} {b : T ⟶ mappingSpace y (g.app _ x)}
    (h : a ≫ forgetEndpoints _ _ = (b ≫ forgetEndpoints _ _) ≫ act r) :
    Nonempty (Bridge (H.app _ y) (frozen Δ[1] (g.app _ x)) b
      (a ≫ onMaps g _ _)) := by
  let W := (b ≫ forgetEndpoints _ _) ≫ act H
  refine ⟨⟨Square.tri W 0,Square.tri W 1,?_,?_,?_,?_,Square.seam W⟩⟩
  · unfold W; rw [Square.bottom,src,ev,(mem b).1,const_comp]
  · unfold W
    rw [Square.right,actComp,t,← actComp,← h,Category.assoc a (onMaps _ _ _),onMaps_eq,Category.assoc a]
  · unfold W
    rw [Square.left,actComp,s,act,CategoryTheory.Functor.map_id,Category.comp_id]
  · unfold W; rw [Square.top,tgt,ev,(mem b).2,const_comp,v]

lemma weak [A.Quasicategory] [C.Quasicategory] {r : C ⟶ A} {g : A ⟶ C}
    (H : C ⟶ Arr C) (s : H ≫ src C = 𝟙 _) (t : H ≫ tgt C = r ≫ g)
    (rg : g ≫ r = 𝟙 A)
    (y : Vertex C) (x : Vertex A) (v : H.app _ (g.app _ x) = frozen Δ[1] (g.app _ x))
    (u : (act r).app _ (H.app _ y) = frozen Δ[1] (r.app _ y))
    (e : mappingSpace (r.app _ y) x ⟶ mappingSpace y (g.app _ x))
    (j : mappingSpace (r.app _ y) x ⟶ Tri C)
    (l : j ≫ edgeRestriction C 2 = SSet.const (H.app _ y))
    (m : j ≫ edgeRestriction C 0 = forgetEndpoints _ _ ≫ act g)
    (n : j ≫ edgeRestriction C 1 = e ≫ forgetEndpoints _ _) : WeakEquivalence e := by
  have := mappingKan (r.app _ y) x
  have := mappingKan y (g.app _ x)
  let p := forgetEndpoints y (g.app _ x)
  let d := forgetEndpoints (r.app _ y) x
  have ps : p ≫ src C = SSet.const y := (mem (𝟙 _)).1
  have pt : p ≫ tgt C = SSet.const (g.app _ x) := (mem (𝟙 _)).2
  have ds : d ≫ src A = SSet.const (r.app _ y) := (mem (𝟙 _)).1
  have rx : r.app _ (g.app _ x) = x := ConcreteCategory.congr_hom (NatTrans.congr_app rg _) x
  let a := restrictTo (p ≫ act r) (x := r.app _ y) (y := x)
    (by rw [src,ev,ps,const_comp]) (by rw [tgt,ev,pt,const_comp,rx])
  apply isoOfInverse e a
  · apply sameComposite (j ≫ (ihom Δ[2]).map r) (deg 0 d)
    · rw [postFace,n,Category.assoc,Category.assoc]; rfl
    · exact degId 0 d 1 (.inr rfl)
    · rw [postFace,l,const_comp,u,deg0 d _ ds]
    · rw [postFace,m,actComp,rg,act,CategoryTheory.Functor.map_id,Category.comp_id,
        degId 0 d 0 (.inl rfl)]
  · obtain ⟨w⟩ := lineHomotopy H s t (x := x) (y := y) v (b := 𝟙 _) (a := a) rfl
    have ds' : w.low ≫ edgeRestriction C 1 = w.high ≫ edgeRestriction C 1 := w.seam
    let h := restrictTo (w.low ≫ edgeRestriction C 1) (x := y) (y := g.app _ x)
      (by rw [ds',(faceEnds w.high).1,w.left,(mem _).1])
      (by rw [(faceEnds w.low).2.1,w.right,(mem _).2])
    refine .trans _ h _ (sameComposite (a ≫ j) w.low ?_ rfl ?_ ?_)
      (sameComposite w.high (deg 1 p) ds'.symm (degId 1 p 1 (.inl rfl)) ?_ ?_)
    · rw [Category.assoc,n,Category.assoc]
    · rw [Category.assoc,l,comp_const,w.bottom]
    · rw [Category.assoc,m,w.right,Category.assoc a (onMaps _ _ _),onMaps_eq]
    · rw [w.left,Category.id_comp,degId 1 p 2 (.inr rfl)]
    · rw [w.top,deg1 p _ pt]

open Relative

lemma evaluatePre (J : SSet.{u}) (f : A ⟶ C) :
    preFamily J A C ≫ Diagram.evaluate (Mapping J C) (Named f) = (ihom J).map f := by
  rw [← atK,preFamily,uncurry_curry,atCross,← CategoryTheory.Functor.map_comp,
    atTurn,NatTrans.id_app,ConcreteCategory.id_apply,unnameNamed]

def induced (C : SSet.{u}) (η : J ⟶ Arr J) : Mapping J C ⟶ Arr (Mapping J C) :=
  turn (turn η ≫ preFamily J J C)

lemma inducedAt (η : J ⟶ Arr J) (f : J ⟶ C) :
    (induced C η).app _ (Named f) = Named (turn (η ≫ act f)) := by
  rw [induced,turnAt,Category.assoc,evaluatePre,turnPost]

lemma inducedEnd (η : J ⟶ Arr J) (i : Fin 2) (C : SSet.{u}) :
    induced C η ≫ evalAt _ 1 i = (MonoidalClosed.pre (η ≫ evalAt _ 1 i)).app C := by
  have h := turnEndpoint (induced C η) i
  have k := ev (SSet.const (X := pt) (Named (turn η))) (preFamily J J C) i
  rw [const_comp,const_comp,const_comp,const_comp,turnEndpoint,preFamily_named] at k
  have w := ConcreteCategory.congr_hom (NatTrans.congr_app k (op ⦋0⦌)) PUnit.unit
  rw [constVertex,constVertex] at w
  rw [induced,turnTwice,← namedPost] at h
  exact (unnameNamed _).symm.trans ((congrArg unname (h.symm.trans w)).trans (unnameNamed _))

lemma diagEval (C : SSet.{u}) (j : Vertex J) :
    diagonal J C ≫ Diagram.evaluate C j = 𝟙 C := by
  rw [← atK,diagonal,uncurry_curry]
  rfl

lemma preConst (C : SSet.{u}) (j : Vertex J) :
    (MonoidalClosed.pre (SSet.const (X := J) j)).app C =
    Diagram.evaluate C j ≫ diagonal J C := by
  apply uncurry_injective
  rw [uncurry_natural_left,diagonal,uncurry_curry ]
  erw [show Diagram.evaluate C j = _ from ((Category.id_comp _).symm.trans (atK j (𝟙 (Mapping J C))).symm)]
  conv_lhs => rw [← Category.id_comp ((MonoidalClosed.pre _).app C),uncurry_pre_app]
  rfl

lemma inducedConstant (η : J ⟶ Arr J) (x : Vertex C) :
    (induced C η).app _ ((diagonal J C).app _ x) =
      frozen Δ[1] ((diagonal J C).app _ x) := by
  rw [diagonalNamed,inducedAt,constantArrow,frozen,diagonalNamed]
  congr 1

lemma evalNamed (j : Vertex J) (f : J ⟶ C) :
    (Diagram.evaluate C j).app _ (Named f) = f.app _ j := by
  have h := (atK j (name f)).symm
  rw [name,uncurry_curry,← Category.assoc] at h
  change name f ≫ Diagram.evaluate C j = SSet.const j ≫ f at h
  rw [const_comp] at h
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit
  rw [constVertex] at k
  exact k

lemma evalComponent (η : J ⟶ Arr J) (j : Vertex J) (f : J ⟶ C)
    (hj : (η ≫ act f).app _ j = frozen Δ[1] (f.app _ j)) :
    (act (Diagram.evaluate C j)).app _ ((induced C η).app _ (Named f)) =
      frozen Δ[1] ((Diagram.evaluate C j).app _ (Named f)) := by
  rw [inducedAt,act,namedPost,atTurn,hj,namedUnname,evalNamed]

theorem colimit [C.Quasicategory] (j : Vertex J) (η : J ⟶ Arr J)
    (hs : η ≫ src J = 𝟙 J) (ht : η ≫ tgt J = SSet.const j)
    (f : J ⟶ C) (hj : (η ≫ act f).app _ j = frozen Δ[1] (f.app _ j))
    (d : Vertex (Mot.cocones f)) (hx : d.val.1 = f.app _ j)
    (hl : Mot.legs _ d = η ≫ act f) : IsColimit f d := by
  let r := Diagram.evaluate C j
  let g := diagonal J C
  have h₀ : induced C η ≫ src _ = 𝟙 _ := by
    rw [src,inducedEnd,show η ≫ evalAt J 1 0 = 𝟙 _ from hs,pre_id]; rfl
  have h₁ : induced C η ≫ tgt _ = r ≫ g := by
    rw [tgt,inducedEnd,show η ≫ evalAt J 1 1 = _ from ht,preConst]
  have hv : (induced C η).app _ (Named f) = d.val.2 := by
    rw [inducedAt,← hl,legsName]
  have hy : apex f d = r.app _ (Named f) := by
    rw [apex,hx]
    exact (evalNamed j f).symm
  apply (isColimit_iff f d).mpr
  intro x
  have h := compositeCocone f d x
  rw [hy] at h ⊢
  obtain ⟨e,t,l,m,n⟩ := h
  refine ⟨e,t,?_,l,m,n⟩
  rw [← hv] at l
  exact weak (induced C η) h₀ h₁ (diagEval C j) (Named f) x
    (inducedConstant η x) (evalComponent η j f hj) e t l m n

lemma frozenAct (f : A ⟶ B) (x : Vertex A) :
    (act f).app _ (frozen Δ[1] x) = frozen Δ[1] (f.app _ x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (diagNat Δ[1] f).symm (op ⦋0⦌)) x

def FullOnVertices (i : A ⟶ B) : Prop :=
  ∀ (T : SSet.{u}) (p : T ⟶ B), (∀ x : Vertex T, p.app _ x ∈ Set.range (i.app _)) →
    ∃ q : T ⟶ A, q ≫ i = p

lemma liftLegs (i : A ⟶ B) [Mono i] (h : FullOnVertices i) (y : Vertex A) :
    ∃ e : elements i (i.app _ y) ⟶ Arr A,
      e ≫ src A = objects i (i.app _ y) ∧ e ≫ tgt A = SSet.const y ∧
      e ≫ act i = arrows i (i.app _ y) := by
  let x := i.app _ y
  let T := elements i x
  let a := arrows i x
  have h₀ : a ≫ src B = objects i x ≫ i := (endsOf (𝟙 T)).1
  have h₁ : a ≫ tgt B = SSet.const x := (endsOf (𝟙 T)).2.trans (comp_const (objects i x) x)
  have hv (z : Vertex (Δ[1] ⊗ T)) : (uncurry a).app _ z ∈ Set.range (i.app _) := by
    let k := stdSimplex.obj₀Equiv z.1
    have w : (GeoVolumeTwo.Mot.MappingCore.atEnd k T).app _ z.2 = z := by
      refine Prod.ext ?_ rfl
      change (SSet.const (X := T) (stdSimplex.const 1 k _)).app _ z.2 = z.1
      rw [constVertex]
      apply stdSimplex.obj₀Equiv.injective
      rfl
    have d := ConcreteCategory.congr_hom (NatTrans.congr_app (end_uncurry a k) (op ⦋0⦌)) z.2
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,w] at d
    rw [d]
    rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) k with l|l
    · rw [l,show a ≫ evalAt B 1 0 = _ from h₀]; exact ⟨_,rfl⟩
    · rw [l,show a ≫ evalAt B 1 1 = _ from h₁,constVertex]; exact ⟨y,rfl⟩
  obtain ⟨p,hp⟩ := h _ _ hv
  have e : curry p ≫ act i = a := by rw [act,← curry_natural_right,hp,curry_uncurry]
  refine ⟨curry p,?_,?_,e⟩
  · apply (cancel_mono i).mp; rw [src,← ev,e]; exact h₀
  · apply (cancel_mono i).mp; rw [tgt,← ev,e,const_comp]; exact h₁

lemma terminalArrow (i : A ⟶ B) [Mono i] (h : FullOnVertices i) (y : Vertex A) :
    ∃ (j : Vertex (elements i (i.app _ y))) (η : elements i (i.app _ y) ⟶ Arr (elements i (i.app _ y))),
      η ≫ src _ = 𝟙 _ ∧ η ≫ tgt _ = SSet.const j ∧ (objects i _).app _ j = y ∧
      (η ≫ act (objects i _)).app _ j = frozen Δ[1] y ∧
      (η ≫ act (objects i _)) ≫ act i = arrows i _ := by
  let x := i.app _ y
  let T := elements i x
  let a := arrows i x
  let g := SSet.const (X := A) x
  have h₁ : a ≫ tgt B = SSet.const x := (endsOf (𝟙 T)).2.trans (comp_const (objects i x) x)
  obtain ⟨d,s,t,l⟩ := liftLegs i h y
  obtain ⟨w,wa,wb⟩ := Square.glue (deg 1 a) (deg 1 a) rfl
  obtain ⟨η,u,v⟩ := bundle (f := i) (g := g) d w
    (by rw [← Square.left,wb,l]; exact degId 1 a 2 (.inr rfl))
    (by rw [← Square.right,wa,deg1 a _ h₁]; exact (constantArrow d x).symm)
  have e : η ≫ src T = 𝟙 T := by
    apply over_ext
    · change (η ≫ src T) ≫ base i g = 𝟙 T ≫ base i g
      rw [src,← ev,u,s]; rfl
    · change (η ≫ src T) ≫ leg i g = 𝟙 T ≫ leg i g
      rw [src,← ev,v,← Square.bottom,wa,degId 1 a 2 (.inr rfl)]; rfl
  have k : (η ≫ tgt T) ≫ base i g = SSet.const y := by rw [tgt,← ev,u,t]
  have m : (η ≫ tgt T) ≫ leg i g = SSet.const (frozen Δ[1] x) := by
    rw [tgt,← ev,v,← Square.top,wb,deg1 a _ h₁]
  let j : Vertex T := ⟨(y,frozen Δ[1] x),by
    apply Prod.ext
    · exact (Elements.frozenSrc x).symm
    · have q := ConcreteCategory.congr_hom (NatTrans.congr_app (stillEnd (𝟙 B) 1) (op ⦋0⦌)) x
      rw [NatTrans.comp_app,ConcreteCategory.comp_apply,stillVertex] at q
      change g.app _ y = _
      rw [constVertex]; exact q.symm⟩
  refine ⟨j,η,e,?_,rfl,?_,by rw [u,l]⟩
  · apply over_ext
    · exact k.trans (const_comp j (base i g)).symm
    · exact m.trans (const_comp j (leg i g)).symm
  · rw [u]
    have mono : Mono (act i) := by
      constructor
      intro U b c eq
      apply uncurry_injective
      apply (cancel_mono i).mp
      rw [← uncurry_natural_right,← uncurry_natural_right,eq]
    apply (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp mono (op ⦋0⦌))
    rw [frozenAct]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app l (op ⦋0⦌)) j

theorem atImage [C.Quasicategory] (i : A ⟶ B) [Mono i] (h : FullOnVertices i) (y : Vertex A) (F : A ⟶ C) :
    ∃ (d : elements i (i.app _ y) ⟶ Arr A) (c : Vertex (Mot.cocones (objects i (i.app _ y) ≫ F))),
      d ≫ act i = arrows i _ ∧ c.val.1 = F.app _ y ∧ Mot.legs _ c = d ≫ act F ∧ IsColimit _ c := by
  obtain ⟨j,η,s,t,b,e,l⟩ := terminalArrow i h y
  let d := η ≫ act (objects i (i.app _ y))
  have ds : d ≫ src A = objects i (i.app _ y) := by unfold d; rw [src,ev,s,Category.id_comp]
  have dt : d ≫ tgt A = SSet.const y := by unfold d; rw [tgt,ev,t,const_comp,b]
  obtain ⟨c,hx,hl⟩ := realizeCocone (objects i (i.app _ y) ≫ F) (F.app _ y) (d ≫ act F)
    (by rw [src,ev,ds]) (by rw [tgt,ev,dt,const_comp])
  refine ⟨d,c,l,hx,hl,Contraction.colimit j η s t _ ?_ c ?_ ?_⟩
  · rw [← actComp,NatTrans.comp_app,ConcreteCategory.comp_apply,e,frozenAct,NatTrans.comp_app,
        ConcreteCategory.comp_apply,b]
  · rw [hx,NatTrans.comp_app,ConcreteCategory.comp_apply,b]
  · rw [hl]; exact actComp η _ _

theorem raisedFull (P : Vertex B → Prop) :
    Mono (raise.{u,v}.map (fullPart B P).ι) ∧ FullOnVertices (raise.{u,v}.map (fullPart B P).ι) := by
  constructor
  · rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro x y e
    exact congrArg ULift.up (Subtype.ext (congrArg ULift.down e))
  intro T p h
  have hp (x : Vertex T) : P (p.app _ x).down := by
    obtain ⟨y,hy⟩ := h x
    rw [← hy]
    exact onPart (P:=P) y.down
  let q : T ⟶ raise.{u,v}.obj (fullPart B P : SSet) := {
    app m := ↾fun z => ⟨⟨(p.app _ z).down,by
      intro a
      have w := congrArg ULift.down (NatTrans.naturality_apply p a z)
      exact Eq.mp (congrArg P w) (hp (T.map a z))⟩⟩
    naturality := by
      intro n m a
      ext z
      exact congrArg ULift.up (Subtype.ext (congrArg ULift.down (NatTrans.naturality_apply p a z))) }
  exact ⟨q,rfl⟩
end Contraction
end GeoVolumeTwo.MotYonedaFree
