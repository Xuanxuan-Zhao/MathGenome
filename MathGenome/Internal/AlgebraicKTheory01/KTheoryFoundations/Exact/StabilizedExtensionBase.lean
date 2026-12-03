import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizedExtensionBase
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

noncomputable section

namespace KTheoryFoundations.StabilizedExtensionBase

open Specs.ExtensionBase Specs.MarkedIntervals

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
set_option backward.isDefEq.respectTransparency false

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} {C : E}

abbrev Extensions (A : ExactStructureData E) (C : E) := Specs.ExtensionBase.Extensions A C
abbrev forgetDenominator : ForgetDenominatorType := @Specs.ExtensionBase.forgetDenominator
abbrev unit (h : IsSplit A) (C : E) : Extensions A C := Specs.ExtensionBase.unit h C

private abbrev middleIso {I J : Fixed A C} (f : I ⟶ J) := (Fixed.Hom.right f)

@[simp] private theorem middle_id (I : Fixed A C) :
    middleIso (𝟙 I) = Iso.refl I.middle := rfl

@[simp] private theorem middle_comp {I J K : Fixed A C} (f : I ⟶ J) (g : J ⟶ K) :
    middleIso (f ≫ g) = middleIso f ≪≫ middleIso g := rfl

@[simp] private theorem middle_add {I J : Fixed A C} {T U : E} (e : T ≅ U) (f : I ⟶ J) :
    middleIso (Fixed.addMap e f) = biprod.mapIso e (middleIso f) := rfl

@[simp] private theorem middle_action_map {I J : Fixed A C} {T U : E}
    (e : T ≅ U) (f : I ⟶ J) :
    middleIso ((Fixed.action A C).map e f) = biprod.mapIso e (middleIso f) := rfl

@[simp] private theorem middle_unit (I : Fixed A C) :
    middleIso ((Fixed.action A C).unit I).hom = Specs.C07.leftUnit I.middle := rfl

@[simp] private theorem middle_assoc (T U : E) (I : Fixed A C) :
    middleIso ((Fixed.action A C).assoc T U I).hom = biprod.associator T U I.middle := rfl

private def kernelLimit (I : Fixed A C) :
    IsLimit (KernelFork.ofι I.inclusion I.zero) :=
  Classical.choice (A.isKernel I.conflation)

private def kernelLift (I : Fixed A C) {X : E} (f : X ⟶ I.middle)
    (hf : f ≫ I.projection = 0) : X ⟶ I.kernel :=
  (kernelLimit I).lift (KernelFork.ofι f hf)

@[reassoc (attr := simp)] private theorem kernelLift_inclusion (I : Fixed A C)
    {X : E} (f : X ⟶ I.middle) (hf : f ≫ I.projection = 0) :
    kernelLift I f hf ≫ I.inclusion = f :=
  (kernelLimit I).fac (KernelFork.ofι f hf) WalkingParallelPair.zero

private theorem kernel_ext (I : Fixed A C) {X : E} {f g : X ⟶ I.kernel}
    (h : f ≫ I.inclusion = g ≫ I.inclusion) : f = g :=
  Fork.IsLimit.hom_ext (kernelLimit I) h

/-- The middle isomorphism over the fixed quotient determines the kernel isomorphism. -/
def ofMiddleIso {I J : Fixed A C} (e : I.middle ≅ J.middle)
    (he : e.hom ≫ J.projection = I.projection) : I ⟶ J := by
  have he' : e.inv ≫ I.projection = J.projection := by rw [← he, Iso.inv_hom_id_assoc]
  let f := kernelLift J (I.inclusion ≫ e.hom) (by simp [he, I.zero])
  let g := kernelLift I (J.inclusion ≫ e.inv) (by simp [he', J.zero])
  exact ⟨⟨f, g, kernel_ext I (by simp [f, g]), kernel_ext J (by simp [f, g])⟩,
    e, kernelLift_inclusion .., he⟩

@[simp] private theorem middle_ofMiddleIso {I J : Fixed A C} (e : I.middle ≅ J.middle)
    (he : e.hom ≫ J.projection = I.projection) :
    middleIso (ofMiddleIso e he) = e := rfl

private theorem fixed_hom_ext {I J : Fixed A C} {f g : I ⟶ J}
    (h : (middleIso f).hom = (middleIso g).hom) : f = g := by
  apply Fixed.Hom.ext _ (Iso.ext h)
  exact Iso.ext (kernel_ext J (by rw [Fixed.Hom.comm, Fixed.Hom.comm, h]))

namespace Representative

variable {I J K : Extensions A C}

def embedding (f : Representative I J) : I.fixed.middle ⟶ J.fixed.middle :=
  biprod.inr ≫ (middleIso f.leg).hom

def retraction (f : Representative I J) : J.fixed.middle ⟶ I.fixed.middle :=
  (middleIso f.leg).inv ≫ biprod.snd

@[reassoc (attr := simp)] theorem embedding_retraction (f : Representative I J) :
    embedding f ≫ retraction f = 𝟙 _ := by simp [embedding, retraction]

@[simp] theorem embedding_id (I : Extensions A C) :
    embedding (Specs.ExtensionBase.Representative.id I) = 𝟙 _ := by
  simp [Specs.ExtensionBase.Representative.id, embedding]

@[simp] theorem retraction_id (I : Extensions A C) :
    retraction (Specs.ExtensionBase.Representative.id I) = 𝟙 _ := by
  simp [Specs.ExtensionBase.Representative.id, retraction]

@[simp] theorem embedding_comp (f : Representative I J) (g : Representative J K) :
    embedding (f.comp g) = embedding f ≫ embedding g := by
  have hh : biprod.inr ≫ (biprod.associator g.summand f.summand I.fixed.middle).hom =
      biprod.inr ≫ biprod.inr := by
    apply biprod.hom_ext
    · simp
    · apply biprod.hom_ext <;> simp
  simp only [Specs.ExtensionBase.Representative.comp, embedding, middle_comp, middle_assoc,
    middle_action_map, Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom, Category.assoc]
  simp only [reassoc_of% hh]
  change biprod.inr ≫ biprod.inr ≫ biprod.map (𝟙 g.summand) (middleIso f.leg).hom ≫
    (middleIso g.leg).hom = _
  rw [biprod.inr_map_assoc]

@[simp] theorem retraction_comp (f : Representative I J) (g : Representative J K) :
    retraction (f.comp g) = retraction g ≫ retraction f := by
  have eq : (biprod.associator g.summand f.summand I.fixed.middle).inv ≫ biprod.snd =
      biprod.snd ≫ biprod.snd := by simp
  simp only [Specs.ExtensionBase.Representative.comp, retraction, middle_comp, middle_assoc,
    middle_action_map, Iso.trans_inv, biprod.mapIso_inv, Iso.refl_inv, Category.assoc, eq]
  change (middleIso g.leg).inv ≫ biprod.map (𝟙 g.summand) (middleIso f.leg).inv ≫
    biprod.snd ≫ biprod.snd = _
  rw [biprod.map_snd_assoc]

private theorem block_iso {T U B : E} (e : T ⊞ B ≅ U ⊞ B)
    (hi : biprod.inr ≫ e.hom = biprod.inr) (hp : e.hom ≫ biprod.snd = biprod.snd) :
    ∃ b : T ≅ U, biprod.map b.hom (𝟙 B) = e.hom := by
  have hi' : biprod.inr ≫ e.inv = biprod.inr := by rw [← hi, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hp' : e.inv ≫ biprod.snd = biprod.snd := by rw [← hp, Iso.inv_hom_id_assoc]
  let f := biprod.inl ≫ e.hom ≫ biprod.fst
  let g := biprod.inl ≫ e.inv ≫ biprod.fst
  have hf : f ≫ biprod.inl = biprod.inl ≫ e.hom := by
    apply biprod.hom_ext
    · simp [f]
    · simp [hp, f]
  have hg : g ≫ biprod.inl = biprod.inl ≫ e.inv := by
    apply biprod.hom_ext
    · simp [g]
    · simp [hp', g]
  let b : T ≅ U :=
    ⟨f, g, by dsimp [g]; rw [← Category.assoc, hf]; simp,
      by dsimp [f]; rw [← Category.assoc, hg]; simp⟩
  refine ⟨b, ?_⟩
  apply biprod.hom_ext'
  · simpa [b] using hf
  · simp [hi]

/-- The middle inclusion and retraction determine the quotient arrow. -/
theorem ext_middle (f g : Representative I J)
    (hi : embedding f = embedding g) (hr : retraction f = retraction g) :
    f.arrow = g.arrow := by
  let e := middleIso f.leg ≪≫ (middleIso g.leg).symm
  have hei : biprod.inr ≫ e.hom = biprod.inr := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
    change embedding f ≫ (middleIso g.leg).inv = _
    rw [hi]
    simp [embedding]
  have hep : e.hom ≫ biprod.snd = biprod.snd := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    change (middleIso f.leg).hom ≫ retraction g = _
    rw [← hr]
    simp [retraction]
  obtain ⟨b, hb⟩ := block_iso e hei hep
  apply (Specs.ExtensionBase.Representative.arrow_eq_iff f g).mpr
  refine ⟨b, fixed_hom_ext ?_⟩
  simp only [middle_comp, middle_add, middle_id, Iso.trans_hom, biprod.mapIso_hom,
    Iso.refl_hom, hb]
  change ((middleIso f.leg).hom ≫ (middleIso g.leg).inv) ≫ _ = _
  simp

end Representative

private def fromFixed {I J : Extensions A C} (f : I.fixed ⟶ J.fixed) :
    Representative I J :=
  ⟨0, ((Fixed.action A C).unit I.fixed).hom ≫ f⟩

@[simp] private theorem embedding_fromFixed {I J : Extensions A C} (f : I.fixed ⟶ J.fixed) :
    Representative.embedding (fromFixed f) = (middleIso f).hom := by simp [fromFixed, Representative.embedding]

@[simp] private theorem retraction_fromFixed {I J : Extensions A C} (f : I.fixed ⟶ J.fixed) :
    Representative.retraction (fromFixed f) = (middleIso f).inv := by simp [fromFixed, Representative.retraction]

variable (h : IsSplit A)

private def splitting (I : Extensions A C) :
    (ShortComplex.mk I.fixed.inclusion I.fixed.projection I.fixed.zero).Splitting :=
  Classical.choice ((h _).mp I.fixed.conflation)

/-- Every split extension receives an arrow from the unit. -/
def fromUnit (I : Extensions A C) : unit h C ⟶ I := by
  let e := (splitting h I).isoBinaryBiproduct.symm
  have he : e.hom ≫ I.fixed.projection = biprod.snd := by
    apply biprod.hom_ext'
    · simpa [e] using I.fixed.zero
    · exact (by simpa [e] using (splitting h I).s_g)
  exact (⟨I.fixed.kernel, ofMiddleIso e (by simpa [Fixed.add, unit, Specs.ExtensionBase.unit] using he)⟩ : Representative (unit h C) I).arrow



/-- The pullback extension, modeled as the first kernel summed with the second
middle term via a splitting of the first extension. -/
def product (I J : Extensions A C) : Extensions A C := by
  let i : I.fixed.kernel ⊞ J.fixed.kernel ⟶ I.fixed.kernel ⊞ J.fixed.middle :=
    biprod.map (𝟙 _) J.fixed.inclusion
  let p : I.fixed.kernel ⊞ J.fixed.middle ⟶ C := biprod.snd ≫ J.fixed.projection
  have w : i ≫ p = 0 := by simp [i, p, J.fixed.zero]
  let S := ShortComplex.mk i p w
  let s := splitting h J
  refine ⟨_, _, i, p, w, (h S).mpr ⟨?_⟩⟩
  refine ⟨biprod.map (𝟙 _) s.r, s.s ≫ biprod.inr, ?_, ?_, ?_⟩
  · change biprod.map (𝟙 _) J.fixed.inclusion ≫ biprod.map (𝟙 _) s.r = 𝟙 _
    apply biprod.hom_ext
    · simp
    · simp only [Category.assoc, biprod.map_snd, Category.id_comp, biprod.map_snd_assoc]
      rw [show J.fixed.inclusion ≫ s.r = 𝟙 _ from s.f_r, Category.comp_id]
  · change (s.s ≫ biprod.inr) ≫ biprod.snd ≫ J.fixed.projection = 𝟙 _
    rw [Category.assoc, biprod.inr_snd_assoc]
    exact s.s_g
  · change biprod.map (𝟙 _) s.r ≫ i + p ≫ s.s ≫ biprod.inr = 𝟙 _
    apply biprod.hom_ext
    · simp [i, p, Preadditive.add_comp]
    · simp only [i, p, Preadditive.add_comp, Category.assoc, biprod.map_snd, biprod.map_snd_assoc,
        biprod.inr_snd, Category.comp_id, Category.id_comp]
      rw [← Preadditive.comp_add]
      exact (congrArg (biprod.snd ≫ ·) s.id).trans (Category.comp_id _)

private def p₁ (I J : Extensions A C) : (product h I J).fixed.middle ⟶ I.fixed.middle :=
  biprod.fst ≫ I.fixed.inclusion + biprod.snd ≫ J.fixed.projection ≫ (splitting h I).s

private def p₂ (I J : Extensions A C) : (product h I J).fixed.middle ⟶ J.fixed.middle :=
  biprod.snd

@[reassoc (attr := simp)] private theorem p₁_projection (I J : Extensions A C) :
    p₁ h I J ≫ I.fixed.projection = (product h I J).fixed.projection := by
  have hs : (splitting h I).s ≫ I.fixed.projection = 𝟙 _ := (splitting h I).s_g
  simp [p₁, Preadditive.add_comp, I.fixed.zero, hs, product]

@[reassoc (attr := simp)] private theorem p₂_projection (I J : Extensions A C) :
    p₂ h I J ≫ J.fixed.projection = (product h I J).fixed.projection := rfl

@[reassoc (attr := simp)] private theorem p₁_retraction (I J : Extensions A C) :
    p₁ h I J ≫ (splitting h I).r = biprod.fst := by
  have hi : I.fixed.inclusion ≫ (splitting h I).r = 𝟙 _ := (splitting h I).f_r
  have hs : (splitting h I).s ≫ (splitting h I).r = 0 := (splitting h I).s_r
  simp [p₁, Preadditive.add_comp, hi, hs]

private theorem product_ext {I J : Extensions A C} {D : E}
    {f g : D ⟶ (product h I J).fixed.middle}
    (h₁ : f ≫ p₁ h I J = g ≫ p₁ h I J) (h₂ : f ≫ p₂ h I J = g ≫ p₂ h I J) :
    f = g := by
  apply biprod.hom_ext
  · simpa only [Category.assoc, p₁_retraction] using
      congrArg (· ≫ (splitting h I).r) h₁
  · exact h₂

private def productLift {I J : Extensions A C} {D : E}
    (f : D ⟶ I.fixed.middle) (g : D ⟶ J.fixed.middle)
    (_ : f ≫ I.fixed.projection = g ≫ J.fixed.projection) :
    D ⟶ (product h I J).fixed.middle :=
  biprod.lift (f ≫ (splitting h I).r) g

@[reassoc (attr := simp)] private theorem productLift_p₁ {I J : Extensions A C} {D : E}
    (f : D ⟶ I.fixed.middle) (g : D ⟶ J.fixed.middle)
    (w : f ≫ I.fixed.projection = g ≫ J.fixed.projection) :
    productLift h f g w ≫ p₁ h I J = f := by
  simp only [productLift, p₁, Preadditive.comp_add, biprod.lift_fst_assoc, biprod.lift_snd_assoc]
  rw [← reassoc_of% w, Category.assoc, ← Preadditive.comp_add]
  exact (congrArg (f ≫ ·) (splitting h I).id).trans (Category.comp_id _)

@[reassoc (attr := simp)] private theorem productLift_p₂ {I J : Extensions A C} {D : E}
    (f : D ⟶ I.fixed.middle) (g : D ⟶ J.fixed.middle)
    (w : f ≫ I.fixed.projection = g ≫ J.fixed.projection) :
    productLift h f g w ≫ p₂ h I J = g := by simp [productLift, p₂]

@[reassoc (attr := simp)] private theorem productLift_projection
    {I J : Extensions A C} {D : E} (f : D ⟶ I.fixed.middle) (g : D ⟶ J.fixed.middle)
    (w : f ≫ I.fixed.projection = g ≫ J.fixed.projection) :
    productLift h f g w ≫ (product h I J).fixed.projection = f ≫ I.fixed.projection := by
  rw [← p₁_projection h I J, productLift_p₁_assoc]

/-- The middle term of the product has the indicated pullback universal property. -/
theorem product_isPullback (I J : Extensions A C) :
    IsPullback (p₁ h I J) (p₂ h I J) I.fixed.projection J.fixed.projection := by
  have w := (p₁_projection h I J).trans (p₂_projection h I J).symm
  apply IsPullback.of_isLimit (c := PullbackCone.mk (p₁ h I J) (p₂ h I J) w)
  refine PullbackCone.IsLimit.mk w (fun s => productLift h s.fst s.snd s.condition)
    (fun s => productLift_p₁ h s.fst s.snd s.condition)
    (fun s => productLift_p₂ h s.fst s.snd s.condition) ?_
  intro s m hm₁ hm₂
  apply product_ext h
  · rw [productLift_p₁]
    exact hm₁
  · rw [productLift_p₂]
    exact hm₂


open Representative (embedding retraction)

variable {I J I' J' : Extensions A C}

private def addedFirst (T U : E) (I J : Extensions A C) :
    (T ⊞ U) ⊞ (product h I J).fixed.middle ⟶ T ⊞ I.fixed.middle :=
  biprod.map biprod.fst (p₁ h I J)

private def addedSecond (T U : E) (I J : Extensions A C) :
    (T ⊞ U) ⊞ (product h I J).fixed.middle ⟶ U ⊞ J.fixed.middle :=
  biprod.map biprod.snd (p₂ h I J)

private theorem added_ext {T U D : E}
    {a b : D ⟶ (T ⊞ U) ⊞ (product h I J).fixed.middle}
    (h₁ : a ≫ addedFirst h T U I J = b ≫ addedFirst h T U I J)
    (h₂ : a ≫ addedSecond h T U I J = b ≫ addedSecond h T U I J) : a = b := by
  apply biprod.hom_ext
  · apply biprod.hom_ext
    · simpa [addedFirst, Category.assoc] using congrArg (· ≫ biprod.fst) h₁
    · simpa [addedSecond, Category.assoc] using congrArg (· ≫ biprod.fst) h₂
  · apply product_ext h
    · simpa [addedFirst, Category.assoc] using congrArg (· ≫ biprod.snd) h₁
    · simpa [addedSecond, Category.assoc] using congrArg (· ≫ biprod.snd) h₂

private def addedLift {T U D : E}
    (a : D ⟶ T ⊞ I.fixed.middle) (b : D ⟶ U ⊞ J.fixed.middle)
    (w : a ≫ biprod.snd ≫ I.fixed.projection = b ≫ biprod.snd ≫ J.fixed.projection) :
    D ⟶ (T ⊞ U) ⊞ (product h I J).fixed.middle :=
  biprod.lift (biprod.lift (a ≫ biprod.fst) (b ≫ biprod.fst))
    (productLift h (a ≫ biprod.snd) (b ≫ biprod.snd) (by simpa only [Category.assoc] using w))

@[reassoc (attr := simp)] private theorem addedLift_first {T U D : E}
    (a : D ⟶ T ⊞ I.fixed.middle) (b : D ⟶ U ⊞ J.fixed.middle) (w) :
    addedLift h a b w ≫ addedFirst h T U I J = a := by
  apply biprod.hom_ext
  · simp [addedFirst, addedLift]
  · simp [addedFirst, addedLift]

@[reassoc (attr := simp)] private theorem addedLift_second {T U D : E}
    (a : D ⟶ T ⊞ I.fixed.middle) (b : D ⟶ U ⊞ J.fixed.middle) (w) :
    addedLift h a b w ≫ addedSecond h T U I J = b := by
  apply biprod.hom_ext
  · simp [addedSecond, addedLift]
  · simp [addedSecond, addedLift]

@[reassoc (attr := simp)] private theorem rep_over (f : Representative I J) :
    (middleIso f.leg).hom ≫ J.fixed.projection = biprod.snd ≫ I.fixed.projection :=
  Fixed.Hom.over f.leg

@[reassoc (attr := simp)] private theorem rep_inv_over (f : Representative I J) :
    (middleIso f.leg).inv ≫ biprod.snd ≫ I.fixed.projection = J.fixed.projection := by
  rw [← rep_over f, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)] private theorem embedding_over (f : Representative I J) :
    embedding f ≫ J.fixed.projection = I.fixed.projection := by simp [embedding]

@[reassoc (attr := simp)] private theorem retraction_over (f : Representative I J) :
    retraction f ≫ I.fixed.projection = J.fixed.projection := by
  simpa only [Representative.retraction, Category.assoc] using rep_inv_over f

private def productMiddleIso (f : Representative I I') (g : Representative J J') :
    (f.summand ⊞ g.summand) ⊞ (product h I J).fixed.middle ≅
      (product h I' J').fixed.middle where
  hom := productLift h
    (addedFirst h f.summand g.summand I J ≫ (middleIso f.leg).hom)
    (addedSecond h f.summand g.summand I J ≫ (middleIso g.leg).hom) (by
      simp [addedFirst, addedSecond])
  inv := addedLift h (p₁ h I' J' ≫ (middleIso f.leg).inv)
    (p₂ h I' J' ≫ (middleIso g.leg).inv) (by simp)
  hom_inv_id := by
    apply added_ext h <;> simp
  inv_hom_id := by
    apply product_ext h
    · simp only [Category.assoc, productLift_p₁, addedLift_first_assoc, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp]
    · simp only [Category.assoc, productLift_p₂, addedLift_second_assoc, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp]

private def productRep (f : Representative I I') (g : Representative J J') :
    Representative (product h I J) (product h I' J') :=
  ⟨f.summand ⊞ g.summand, ofMiddleIso (productMiddleIso h f g) (by
    simp [productMiddleIso, addedFirst, Fixed.add])⟩

@[reassoc (attr := simp)] private theorem product_rep_first
    (f : Representative I I') (g : Representative J J') :
    (middleIso (productRep h f g).leg).hom ≫ p₁ h I' J' =
      biprod.map biprod.fst (p₁ h I J) ≫ (middleIso f.leg).hom :=
  by simp only [productRep, middle_ofMiddleIso, productMiddleIso, productLift_p₁, addedFirst]

@[reassoc (attr := simp)] private theorem product_rep_second
    (f : Representative I I') (g : Representative J J') :
    (middleIso (productRep h f g).leg).hom ≫ p₂ h I' J' =
      biprod.map biprod.snd (p₂ h I J) ≫ (middleIso g.leg).hom :=
  by simp only [productRep, middle_ofMiddleIso, productMiddleIso, productLift_p₂, addedSecond]

@[reassoc (attr := simp)] private theorem product_embedding_first
    (f : Representative I I') (g : Representative J J') :
    embedding (productRep h f g) ≫ p₁ h I' J' = p₁ h I J ≫ embedding f := by
  simp [embedding]

@[reassoc (attr := simp)] private theorem product_embedding_second
    (f : Representative I I') (g : Representative J J') :
    embedding (productRep h f g) ≫ p₂ h I' J' = p₂ h I J ≫ embedding g := by
  simp [embedding]

@[reassoc (attr := simp)] private theorem product_retraction_first
    (f : Representative I I') (g : Representative J J') :
    retraction (productRep h f g) ≫ p₁ h I J = p₁ h I' J' ≫ retraction f := by
  simp [productRep, productMiddleIso, addedLift, Representative.retraction]

@[reassoc (attr := simp)] private theorem product_retraction_second
    (f : Representative I I') (g : Representative J J') :
    retraction (productRep h f g) ≫ p₂ h I J = p₂ h I' J' ≫ retraction g := by
  simp [productRep, productMiddleIso, addedLift, Representative.retraction]

private theorem related_components {f g : Representative I J} (hh : f.Related g) :
    embedding f = embedding g ∧ retraction f = retraction g := by
  obtain ⟨e, he⟩ := hh
  have hh : middleIso f.leg = biprod.mapIso e (Iso.refl I.fixed.middle) ≪≫ middleIso g.leg := by
    rw [← he, middle_comp, middle_add, middle_id]
  constructor
  · simp [embedding, hh]
  · simp only [Representative.retraction, hh, Iso.trans_inv, biprod.mapIso_inv, Iso.refl_inv,
      Category.assoc, biprod.map_snd, Category.comp_id]

/-- Pullback of the middles, with the two witnesses added on arrows. -/
def productFunctor : Extensions A C × Extensions A C ⥤ Extensions A C where
  obj x := product h x.1 x.2
  map f := Quotient.map₂ (productRep h) (by
    intro f f' hf g g' hg
    obtain ⟨hf₁, hf₂⟩ := related_components hf
    obtain ⟨hg₁, hg₂⟩ := related_components hg
    apply (Specs.ExtensionBase.Representative.arrow_eq_iff _ _).mp
    apply Representative.ext_middle
    · apply product_ext h <;> simp [hf₁, hg₁]
    · apply product_ext h <;> simp [hf₂, hg₂]) f.1 f.2
  map_id x := by
    apply Representative.ext_middle
    · apply product_ext h <;> simp
    · apply product_ext h <;> simp
  map_comp f g := by
    obtain ⟨f₁, f₂⟩ := f
    obtain ⟨g₁, g₂⟩ := g
    induction f₁, f₂, g₁ using Quotient.inductionOn₃ with
    | _ f₁ f₂ g₁ =>
      induction g₂ using Quotient.inductionOn with
      | _ g₂ =>
        change (productRep h (f₁.comp g₁) (f₂.comp g₂)).arrow =
          ((productRep h f₁ f₂).comp (productRep h g₁ g₂)).arrow
        apply Representative.ext_middle
        · apply product_ext h <;> simp
        · apply product_ext h <;> simp


private def diagonalMiddleIso (I : Extensions A C) :
    I.fixed.kernel ⊞ I.fixed.middle ≅ (product h I I).fixed.middle where
  hom := productLift h biprod.snd (biprod.snd + biprod.fst ≫ I.fixed.inclusion) (by
    simp [Preadditive.add_comp, I.fixed.zero])
  inv := biprod.lift
    (kernelLift I.fixed (p₂ h I I - p₁ h I I) (by simp [Preadditive.sub_comp])) (p₁ h I I)
  hom_inv_id := by
    apply biprod.hom_ext
    · apply kernel_ext I.fixed
      simp [Category.assoc, Preadditive.comp_sub]
    · simp
  inv_hom_id := by
    apply product_ext h
    · simp
    · simp [Preadditive.comp_add, add_sub_cancel]

private def diagonalRep (I : Extensions A C) : Representative I (product h I I) :=
  ⟨I.fixed.kernel, ofMiddleIso (diagonalMiddleIso h I) (by
    simp [diagonalMiddleIso, Fixed.add])⟩

@[reassoc (attr := simp)] private theorem diagonal_first (I : Extensions A C) :
    (middleIso (diagonalRep h I).leg).hom ≫ p₁ h I I = biprod.snd := by
  simp only [diagonalRep, middle_ofMiddleIso, diagonalMiddleIso, productLift_p₁]

@[reassoc (attr := simp)] private theorem diagonal_second (I : Extensions A C) :
    (middleIso (diagonalRep h I).leg).hom ≫ p₂ h I I =
      biprod.snd + biprod.fst ≫ I.fixed.inclusion := by
  simp only [diagonalRep, middle_ofMiddleIso, diagonalMiddleIso, productLift_p₂]

@[reassoc (attr := simp)] private theorem diagonal_embedding_first (I : Extensions A C) :
    embedding (diagonalRep h I) ≫ p₁ h I I = 𝟙 _ := by simp [embedding]

@[reassoc (attr := simp)] private theorem diagonal_embedding_second (I : Extensions A C) :
    embedding (diagonalRep h I) ≫ p₂ h I I = 𝟙 _ := by
  simp only [embedding, Category.assoc, diagonal_second, Preadditive.comp_add]
  change (biprod.inr : I.fixed.middle ⟶ I.fixed.kernel ⊞ I.fixed.middle) ≫ biprod.snd +
    biprod.inr ≫ biprod.fst ≫ I.fixed.inclusion = 𝟙 _
  simp

@[simp] private theorem diagonal_retraction (I : Extensions A C) :
    retraction (diagonalRep h I) = p₁ h I I := by
  simp [diagonalRep, diagonalMiddleIso, Representative.retraction]

/-- The natural diagonal uses the second-coordinate difference for its added kernel. -/
def diagonal : 𝟭 (Extensions A C) ⟶ (𝟭 _).prod' (𝟭 _) ⋙ productFunctor h where
  app I := (diagonalRep h I).arrow
  naturality {I J} f := by
    induction f using Quotient.inductionOn with
    | _ r =>
      change (r.comp (diagonalRep h J)).arrow =
        ((diagonalRep h I).comp (productRep h r r)).arrow
      apply Representative.ext_middle
      · apply product_ext h <;> simp
      · simp

theorem hasPullbackProduct : HasPullbackProduct.{u,v} := by
  intro E _ _ _ A h C
  refine ⟨{
    functor := productFunctor h
    first := p₁ h
    second := p₂ h
    isPullback := product_isPullback h
    over := p₁_projection h
    kernelIso := fun _ _ => Iso.refl _
    kernel_first := ?_
    kernel_second := ?_
    mapLeg := fun f g => (productRep h f g).leg
    map_first := product_rep_first h
    map_second := product_rep_second h
    map_arrow := fun _ _ => rfl
    diagonal := diagonal h
    diagonalLeg := fun I => (diagonalRep h I).leg
    diagonal_first := diagonal_first h
    diagonal_second := diagonal_second h
    diagonal_arrow := fun _ => rfl }⟩
  · intro I J
    change 𝟙 _ ≫ biprod.map (𝟙 I.fixed.kernel) J.fixed.inclusion ≫ p₁ h I J = _
    simp [p₁, Preadditive.comp_add, reassoc_of% J.fixed.zero]
  · intro I J
    change 𝟙 _ ≫ biprod.map (𝟙 I.fixed.kernel) J.fixed.inclusion ≫ biprod.snd = _
    simp

private abbrev rightFunctor : Extensions A C ⥤ Extensions A C :=
  (𝟭 _).prod' ((Functor.const _).obj (unit h C)) ⋙ productFunctor h

private abbrev leftFunctor : Extensions A C ⥤ Extensions A C :=
  ((Functor.const _).obj (unit h C)).prod' (𝟭 _) ⋙ productFunctor h

@[simp] private theorem unit_projection : (unit h C).fixed.projection = 𝟙 C := rfl

private theorem p₁_unit (I : Extensions A C) :
    p₁ h (unit h C) I = (product h (unit h C) I).fixed.projection := by
  have w := p₁_projection h (unit h C) I
  change (p₁ h (unit h C) I : _ ⟶ C) ≫ 𝟙 C = _ at w
  exact (Category.comp_id _).symm.trans w

private theorem p₂_unit (I : Extensions A C) :
    p₂ h I (unit h C) = (product h I (unit h C)).fixed.projection := by
  have w := p₂_projection h I (unit h C)
  change (p₂ h I (unit h C) : _ ⟶ C) ≫ 𝟙 C = _ at w
  exact (Category.comp_id _).symm.trans w

private def rightUnitIso (I : Extensions A C) :
    I.fixed.middle ≅ (product h I (unit h C)).fixed.middle where
  hom := productLift h (𝟙 _) I.fixed.projection (by
    change 𝟙 _ ≫ I.fixed.projection = I.fixed.projection ≫ 𝟙 C
    simp)
  inv := p₁ h I (unit h C)
  hom_inv_id := by simp
  inv_hom_id := by
    apply product_ext h
    · simp
    · simp only [Category.assoc, productLift_p₂, Category.id_comp]
      exact (p₁_projection h I (unit h C)).trans (p₂_unit h I).symm

private def leftUnitIso (I : Extensions A C) :
    I.fixed.middle ≅ (product h (unit h C) I).fixed.middle where
  hom := productLift h I.fixed.projection (𝟙 _) (by
    change I.fixed.projection ≫ 𝟙 C = 𝟙 _ ≫ I.fixed.projection
    simp)
  inv := p₂ h (unit h C) I
  hom_inv_id := by simp
  inv_hom_id := by
    apply product_ext h
    · simp only [Category.assoc, productLift_p₁, Category.id_comp]
      exact (p₂_projection h (unit h C) I).trans (p₁_unit h I).symm
    · simp

private def rightUnitRep (I : Extensions A C) : Representative I (product h I (unit h C)) :=
  fromFixed (ofMiddleIso (rightUnitIso h I) (by
    simp [rightUnitIso]))

private def leftUnitRep (I : Extensions A C) : Representative I (product h (unit h C) I) :=
  fromFixed (ofMiddleIso (leftUnitIso h I) (by
    have w : (leftUnitIso h I).hom ≫ p₂ h (unit h C) I = 𝟙 _ := by
      simp [leftUnitIso]
    rw [← p₂_projection h (unit h C) I, ← Category.assoc, w, Category.id_comp]))

@[reassoc (attr := simp)] private theorem rightUnit_embedding_first (I : Extensions A C) :
    embedding (rightUnitRep h I) ≫ p₁ h I (unit h C) = 𝟙 _ := by
  simp [rightUnitRep, rightUnitIso]

@[reassoc (attr := simp)] private theorem rightUnit_embedding_second (I : Extensions A C) :
    embedding (rightUnitRep h I) ≫ p₂ h I (unit h C) = I.fixed.projection := by
  simp [rightUnitRep, rightUnitIso]

@[simp] private theorem rightUnit_retraction (I : Extensions A C) :
    retraction (rightUnitRep h I) = p₁ h I (unit h C) := by
  simp [rightUnitRep, rightUnitIso]

@[reassoc (attr := simp)] private theorem leftUnit_embedding_first (I : Extensions A C) :
    embedding (leftUnitRep h I) ≫ p₁ h (unit h C) I = I.fixed.projection := by
  simp [leftUnitRep, leftUnitIso]

@[reassoc (attr := simp)] private theorem leftUnit_embedding_second (I : Extensions A C) :
    embedding (leftUnitRep h I) ≫ p₂ h (unit h C) I = 𝟙 _ := by
  simp [leftUnitRep, leftUnitIso]

@[simp] private theorem leftUnit_retraction (I : Extensions A C) :
    retraction (leftUnitRep h I) = p₂ h (unit h C) I := by
  simp [leftUnitRep, leftUnitIso]

private def rightUnitNat : 𝟭 (Extensions A C) ⟶ rightFunctor (C := C) h where
  app I := (rightUnitRep h I).arrow
  naturality {I J} f := by
    induction f using Quotient.inductionOn with
    | _ r =>
      change (r.comp (rightUnitRep h J)).arrow =
        ((rightUnitRep h I).comp (productRep h r (Specs.ExtensionBase.Representative.id _))).arrow
      apply Representative.ext_middle
      · apply product_ext h <;> simp
      · simp

private def leftUnitNat : 𝟭 (Extensions A C) ⟶ leftFunctor (C := C) h where
  app I := (leftUnitRep h I).arrow
  naturality {I J} f := by
    induction f using Quotient.inductionOn with
    | _ r =>
      change (r.comp (leftUnitRep h J)).arrow =
        ((leftUnitRep h I).comp (productRep h (Specs.ExtensionBase.Representative.id _) r)).arrow
      apply Representative.ext_middle
      · apply product_ext h <;> simp
      · simp

private theorem unit_p₁_eq_p₂ :
    p₁ h (unit h C) (unit h C) = p₂ h (unit h C) (unit h C) :=
  (p₁_unit h (unit h C)).trans (p₂_unit h (unit h C)).symm

private theorem rightUnit_app :
    (rightUnitNat h).app (unit h C) = (diagonal h).app (unit h C) := by
  apply Representative.ext_middle
  · apply product_ext h <;> (simp; try rfl)
  · simp

private theorem leftUnit_app :
    (leftUnitNat h).app (unit h C) = (diagonal h).app (unit h C) := by
  apply Representative.ext_middle
  · apply product_ext h <;> (simp; try rfl)
  · simpa using (unit_p₁_eq_p₂ (C := C) h).symm


section Realization

open scoped Simplicial _root_.Topology unitInterval
open CartesianMonoidalCategory MonoidalCategory
open P202Specs.Topology
open TopologyModelSpec (realization vertex classifyingVertex compactlyGeneratedProduct)

open private classifyingMap classifyingMap_comp classifyingMap_id classifyingMap_const
  natTransCylinderFunctor natTransSimplicialCylinder natTransSimplicialCylinder_zero
  natTransSimplicialCylinder_one productInverse productInverseCurried productInverse_projection
  productInverse_endpoint intervalVertex_zero intervalVertex_one realizationMap_const
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private abbrev B (D : Type u) [Category.{v} D] :=
  TopologyModelSpec.classifyingSpace.obj (Cat.of D)

private def nerveProductIso (D : Type u) [Category.{v} D] :
    nerve (D × D) ≅ nerve D ⊗ nerve D where
  hom := CartesianMonoidalCategory.lift (nerveMap (CategoryTheory.Prod.fst D D))
    (nerveMap (CategoryTheory.Prod.snd D D))
  inv := {
    app _ := ↾fun x => x.1.prod' x.2
    naturality _ _ _ := rfl }
  hom_inv_id := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro a
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j f
    change CategoryTheory.Prod.mkHom (a.map f).1 (a.map f).2 = _
    have hh : CategoryTheory.Prod.mkHom (a.map f).1 (a.map f).2 = a.map f := by
      cases a.map f
      rfl
    change _ = eqToHom _ ≫ a.map f ≫ eqToHom _
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hh
  inv_hom_id := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro a
    rfl

private theorem classifyingProduct (D : Type u) [Category.{v} D] :
    ∃ e : B (D × D) ≅ compactlyGeneratedProduct (B D) (B D),
      ∀ z, e.hom z = (classifyingMap (CategoryTheory.Prod.fst D D) z,
        classifyingMap (CategoryTheory.Prod.snd D D) z) := by
  obtain ⟨e, he⟩ := Topology.realizationProduct (nerve D) (nerve D)
  refine ⟨realization.mapIso (nerveProductIso D) ≪≫ e, ?_⟩
  intro z
  change e.hom (realization.map (nerveProductIso D).hom z) = _
  rw [he]
  apply Prod.ext
  · change realization.map (fst _ _) (realization.map (nerveProductIso D).hom z) = _
    rw [← TopCat.comp_app, ← Functor.map_comp]
    rfl
  · change realization.map (snd _ _) (realization.map (nerveProductIso D).hom z) = _
    rw [← TopCat.comp_app, ← Functor.map_comp]
    rfl

private def classifyingHomotopy {D D' : Type u} [Category.{v} D] [Category.{v} D']
    {F G : D ⥤ D'} (α : F ⟶ G) :
    (classifyingMap F).Homotopy (classifyingMap G) := by
  let : LocallyCompactSpace (realization.obj (Δ[1] : SSet.{max u v})) :=
    (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).locallyCompactSpace_iff.mpr inferInstance
  let intervalChart : C(I, realization.obj (Δ[1] : SSet.{max u v})) :=
    SSet.stdSimplex.toTopObjIsoI.inv.hom.comp ⟨ULift.up, continuous_uliftUp⟩
  let coordinates : C(I × B D, B D × realization.obj (Δ[1] : SSet.{max u v})) :=
    ContinuousMap.snd.prodMk (intervalChart.comp ContinuousMap.fst)
  let unpair : C(B D × realization.obj (Δ[1] : SSet.{max u v}), realization.obj (nerve D ⊗ Δ[1])) :=
    ⟨productInverse, ContinuousMap.continuous_uncurry_of_continuous
      (productInverseCurried (nerve D) Δ[1])⟩
  let H := (realization.map (natTransSimplicialCylinder α)).hom.comp (unpair.comp coordinates)
  refine ⟨H, ?_, ?_⟩
  · intro x
    change realization.map (natTransSimplicialCylinder α)
      (productInverse (x, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 0))) = _
    rw [← intervalVertex_zero, productInverse_endpoint]
    change realization.map (natTransSimplicialCylinder α) (realization.map SSet.ι₀ x) = _
    rw [← TopCat.comp_app, ← Functor.map_comp, natTransSimplicialCylinder_zero]
    rfl
  · intro x
    change realization.map (natTransSimplicialCylinder α)
      (productInverse (x, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 1))) = _
    rw [← intervalVertex_one, productInverse_endpoint]
    change realization.map (natTransSimplicialCylinder α) (realization.map SSet.ι₁ x) = _
    rw [← TopCat.comp_app, ← Functor.map_comp, natTransSimplicialCylinder_one]
    rfl

private theorem cylinder_vertex {D D' : Type u} [Category.{v} D] [Category.{v} D']
    {F G : D ⥤ D'} (α : F ⟶ G) (d : D) :
    CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm d)) (𝟙 Δ[1]) ≫
      natTransSimplicialCylinder α = SSet.yonedaEquiv.symm (nerve.edgeMk (α.app d)).edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change (_) = ComposableArrows.mk₁ (α.app d)
  refine ComposableArrows.ext₁ (F := _) (G := ComposableArrows.mk₁ (α.app d))
    rfl rfl ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (natTransCylinderFunctor α).map
    (CategoryTheory.Prod.mkHom (homOfLE (by decide : (0 : Fin 2) ≤ 1)) (𝟙 d)) = α.app d
  simp [natTransCylinderFunctor, CategoryTheory.Functor.uncurry_obj_map]

private theorem classifyingHomotopy_vertex {D D' : Type u} [Category.{v} D] [Category.{v} D']
    {F G : D ⥤ D'} (α : F ⟶ G) (d : D) (t : I) :
    classifyingHomotopy α (t, classifyingVertex d) =
      TopologyModelSpec.edgePathMap (nerve.edgeMk (α.app d)) (ULift.up t) := by
  let f : Δ[1] ⟶ nerve D ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm d)) (𝟙 Δ[1])
  let q := SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t)
  have w : productInverse (classifyingVertex d, q) = realization.map f q := by
    refine (congrArg productInverse ?_).trans
      (productInverse_projection (nerve D) Δ[1] (realization.map f q))
    apply Prod.ext
    · change vertex _ = realization.map (fst _ _) (realization.map f q)
      rw [← TopCat.comp_app, ← Functor.map_comp]
      change vertex _ = realization.map (SSet.const _) q
      exact (realizationMap_const _ _).symm
    · change q = realization.map (snd _ _) (realization.map f q)
      rw [← TopCat.comp_app, ← Functor.map_comp]
      change q = realization.map (𝟙 Δ[1]) q
      rw [CategoryTheory.Functor.map_id]
      rfl
  change realization.map (natTransSimplicialCylinder α) (productInverse (classifyingVertex d, q)) = _
  rw [w, ← TopCat.comp_app, ← Functor.map_comp, cylinder_vertex]
  rfl

private abbrev bMap {D D' : Type u} [Category.{v} D] [Category.{v} D']
    (F : D ⥤ D') (d : D) := Topology.basedClassifyingMap F d

private theorem pointedMap_ext {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {f g : PointedMap X Y x y} (w : f.map = g.map) : f = g := by
  cases f
  cases g
  cases w
  rfl

private theorem bMap_comp {D D' D'' : Type u} [Category.{v} D] [Category.{v} D']
    [Category.{v} D''] (F : D ⥤ D') (G : D' ⥤ D'') (d : D) :
    bMap (F ⋙ G) d = (bMap G (F.obj d)).comp (bMap F d) := by
  exact pointedMap_ext (classifyingMap_comp F G)

private theorem bMap_id {D : Type u} [Category.{v} D] (d : D) :
    bMap (𝟭 D) d = PointedMap.id (classifyingVertex d) :=
  pointedMap_ext (classifyingMap_id (D := D))

private theorem induced_comp_apply {D D' D'' : Type u} [Category.{v} D]
    [Category.{v} D'] [Category.{v} D''] (F : D ⥤ D') (G : D' ⥤ D'') (d : D)
    (n : ℕ) (a : HigherPi (n+1) (B D) (classifyingVertex d)) :
    higherInduced n (bMap G (F.obj d)) (higherInduced n (bMap F d) a) =
      higherInduced n (bMap (F ⋙ G) d) a := by
  rw [bMap_comp, P202.Topology.higherInduced_comp]
  rfl

private theorem induced_constant {D : Type u} [Category.{v} D]
    (d d' : D) (n : ℕ) (a : HigherPi (n+1) (B D) (classifyingVertex d)) :
    higherInduced n (bMap ((Functor.const D).obj d') d) a = 1 := by
  obtain ⟨a, rfl⟩ := P202.Topology.cubeClass_surjective a
  change cubeClass (cubeMap (bMap ((Functor.const D).obj d') d) a) = cubeClass GenLoop.const
  congr 1
  ext t
  exact congrFun (congrArg DFunLike.coe (classifyingMap_const (D := D) d')) (a t)

/-- The projection maps jointly detect classes of based cubes in the realized product. -/
private theorem product_detects {D : Type u} [Category.{v} D] (d : D) (n : ℕ)
    {a b : HigherPi (n + 1) (B (D × D)) (classifyingVertex (d, d))}
    (h₁ : higherInduced n (bMap (CategoryTheory.Prod.fst D D) (d, d)) a =
      higherInduced n (bMap (CategoryTheory.Prod.fst D D) (d, d)) b)
    (h₂ : higherInduced n (bMap (CategoryTheory.Prod.snd D D) (d, d)) a =
      higherInduced n (bMap (CategoryTheory.Prod.snd D D) (d, d)) b) : a = b := by
  obtain ⟨a, rfl⟩ := P202.Topology.cubeClass_surjective a
  obtain ⟨b, rfl⟩ := P202.Topology.cubeClass_surjective b
  obtain ⟨H₁⟩ := (P202.Topology.higherClassEquality _ _ _ _ _).mp h₁
  obtain ⟨H₂⟩ := (P202.Topology.higherClassEquality _ _ _ _ _).mp h₂
  obtain ⟨e, he⟩ := classifyingProduct D
  let W := ULift.{max u v} (I × UnitCube (n+1))
  have hc : Continuous (X := W) (Y := compactlyGeneratedProduct (B D) (B D))
      (fun z => (H₁ z.down, H₂ z.down)) := by
    apply (Topology.compactlyGeneratedProductContinuity (TopCat.of W) (B D) (B D) _).mpr
    exact ⟨H₁.continuous.comp continuous_uliftDown, H₂.continuous.comp continuous_uliftDown⟩
  let f : C(I × UnitCube (n+1), compactlyGeneratedProduct (B D) (B D)) :=
    ⟨fun z => (H₁ z, H₂ z), hc.comp continuous_uliftUp⟩
  let g := e.inv.hom.comp f
  have hg (z : I × UnitCube (n+1)) : e.hom (g z) = (H₁ z, H₂ z) :=
    e.inv_hom_id_apply (f z)
  apply (P202.Topology.higherClassEquality _ _ _ _ _).mpr
  refine ⟨⟨⟨g, ?_, ?_⟩, ?_⟩⟩
  · intro z
    apply (TopCat.homeoOfIso e).injective
    change e.hom (g (0,z)) = e.hom (a z)
    rw [hg, he]
    exact Prod.ext (H₁.apply_zero z) (H₂.apply_zero z)
  · intro z
    apply (TopCat.homeoOfIso e).injective
    change e.hom (g (1,z)) = e.hom (b z)
    rw [hg, he]
    exact Prod.ext (H₁.apply_one z) (H₂.apply_one z)
  · intro t z hz
    apply (TopCat.homeoOfIso e).injective
    change e.hom (g (t,z)) = e.hom (a z)
    rw [hg, he]
    exact Prod.ext (H₁.eq_fst t hz) (H₂.eq_fst t hz)

private abbrev diagonalFunctor (D : Type u) [Category.{v} D] : D ⥤ D × D :=
  (𝟭 D).prod' (𝟭 D)

private abbrev firstInsertion {D : Type u} [Category.{v} D] (d : D) : D ⥤ D × D :=
  (𝟭 D).prod' ((Functor.const D).obj d)

private abbrev secondInsertion {D : Type u} [Category.{v} D] (d : D) : D ⥤ D × D :=
  ((Functor.const D).obj d).prod' (𝟭 D)

set_option maxHeartbeats 800000 in
private theorem induced_diagonal {D : Type u} [Category.{v} D] (d : D) (n : ℕ)
    (a : HigherPi (n+1) (B D) (classifyingVertex d)) :
    higherInduced n (bMap (diagonalFunctor D) d) a =
      @Mul.mul (HigherPi (n+1) (B (D × D)) (classifyingVertex (d,d))) inferInstance
        (higherInduced n (bMap (firstInsertion d) d) a)
        (higherInduced n (bMap (secondInsertion d) d) a) := by
  apply product_detects d n
  · erw [map_mul (higherInduced n (bMap (CategoryTheory.Prod.fst D D) (d,d)))]
    erw [induced_comp_apply (diagonalFunctor D) (CategoryTheory.Prod.fst D D) d n a,
      induced_comp_apply (firstInsertion d) (CategoryTheory.Prod.fst D D) d n a,
      induced_comp_apply (secondInsertion d) (CategoryTheory.Prod.fst D D) d n a]
    change higherInduced n (bMap (𝟭 D) d) a =
      @Mul.mul (HigherPi (n+1) (B D) (classifyingVertex d)) inferInstance
        (higherInduced n (bMap (𝟭 D) d) a) (higherInduced n (bMap ((Functor.const D).obj d) d) a)
    erw [induced_constant d d n a]
    exact (mul_one _).symm
  · erw [map_mul (higherInduced n (bMap (CategoryTheory.Prod.snd D D) (d,d)))]
    erw [induced_comp_apply (diagonalFunctor D) (CategoryTheory.Prod.snd D D) d n a,
      induced_comp_apply (firstInsertion d) (CategoryTheory.Prod.snd D D) d n a,
      induced_comp_apply (secondInsertion d) (CategoryTheory.Prod.snd D D) d n a]
    change higherInduced n (bMap (𝟭 D) d) a =
      @Mul.mul (HigherPi (n+1) (B D) (classifyingVertex d)) inferInstance
        (higherInduced n (bMap ((Functor.const D).obj d) d) a) (higherInduced n (bMap (𝟭 D) d) a)
    erw [induced_constant d d n a]
    exact (one_mul _).symm

/-- A natural transformation yields change of basepoint along its component. -/
private theorem induced_natTrans {D D' : Type u} [Category.{v} D] [Category.{v} D']
    {F G : D ⥤ D'} (α : F ⟶ G) (d : D) (n : ℕ)
    (a : HigherPi (n+1) (B D) (classifyingVertex d)) :
    P202.Topology.CubeCollar.equiv (Topology.classifyingEdge (α.app d))
        (higherInduced n (bMap F d) a) =
      higherInduced n (bMap G d) a := by
  let f := bMap F d
  let g := bMap G d
  let H : f.map.Homotopy g.map := classifyingHomotopy α
  obtain ⟨a, rfl⟩ := P202.Topology.cubeClass_surjective a
  change P202.Topology.CubeCollar.equiv _ (cubeClass (cubeMap f a)) = cubeClass (cubeMap g a)
  apply P202.Topology.CubeCollar.class_eq_of_moving
  refine {
    toFun := fun p => H (p.1, a p.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (a.val.continuous.comp continuous_snd))
    map_zero_left := fun z => H.apply_zero (a z)
    map_one_left := fun z => H.apply_one (a z)
    boundary := ?_ }
  intro t z hz
  change H (t, a z) = _
  rw [show a z = classifyingVertex d from GenLoop.boundary a z hz]
  exact classifyingHomotopy_vertex α d t

private theorem induced_natTrans_id {D : Type u} [Category.{v} D] {G : D ⥤ D}
    (α : 𝟭 D ⟶ G) (d : D) (n : ℕ) (a : HigherPi (n+1) (B D) (classifyingVertex d)) :
    P202.Topology.CubeCollar.equiv (Topology.classifyingEdge (α.app d)) a =
      higherInduced n (bMap G d) a := by
  have w := induced_natTrans α d n a
  rw [bMap_id, P202.Topology.higherInduced_id] at w
  exact w

private theorem extension_higher_trivial (n : ℕ) :
    Subsingleton (HigherPi (n+1) (B (Extensions A C)) (classifyingVertex (unit h C))) := by
  let d := unit h C
  let m := bMap (productFunctor (C := C) h) (d,d)
  let e := P202.Topology.CubeCollar.equiv (n := n)
    (Topology.classifyingEdge ((diagonal h).app d))
  have hdiag (a : HigherPi (n+1) (B (Extensions A C)) (classifyingVertex d)) :
      e a = higherInduced n m (higherInduced n (bMap (diagonalFunctor _) d) a) := by
    have w := induced_natTrans_id (diagonal h) d n a
    rw [bMap_comp, P202.Topology.higherInduced_comp] at w
    exact w
  have hr (a : HigherPi (n+1) (B (Extensions A C)) (classifyingVertex d)) :
      e a = higherInduced n m (higherInduced n (bMap (firstInsertion d) d) a) := by
    have w := induced_natTrans_id (rightUnitNat h) d n a
    have we : (rightUnitNat h).app d = (diagonal h).app d := rightUnit_app h
    rw [we, bMap_comp, P202.Topology.higherInduced_comp] at w
    exact w
  have hl (a : HigherPi (n+1) (B (Extensions A C)) (classifyingVertex d)) :
      e a = higherInduced n m (higherInduced n (bMap (secondInsertion d) d) a) := by
    have w := induced_natTrans_id (leftUnitNat h) d n a
    have we : (leftUnitNat h).app d = (diagonal h).app d := leftUnit_app h
    rw [we, bMap_comp, P202.Topology.higherInduced_comp] at w
    exact w
  have ht (a : HigherPi (n+1) (B (Extensions A C)) (classifyingVertex d)) : a = 1 := by
    have w := hdiag a
    rw [induced_diagonal] at w
    erw [map_mul (higherInduced n m)] at w
    rw [← hr, ← hl] at w
    apply e.injective
    rw [map_one]
    exact mul_left_cancel (w.symm.trans (mul_one _).symm)
  exact ⟨fun a b => (ht a).trans (ht b).symm⟩

private theorem classifying_joined {D : Type u} [Category.{v} D] (d : D)
    (arrows : ∀ e : D, d ⟶ e) : PathConnectedSpace (B D) := by
  have hjoin (z : B D) : Joined (classifyingVertex d) z := by
    obtain ⟨n, a, t, rfl⟩ := Topology.exists_simplexMap_eq (nerve D) z
    let f : ⦋0⦌ ⟶ n := SimplexCategory.const _ _ 0
    let b := (nerve D).map f.op a
    have hv : TopologyModelSpec.simplexMap a
        (SimplexCategory.toTop.map f (default : SimplexCategory.toTop.obj ⦋0⦌)) =
          vertex b := by
      rw [← TopCat.comp_app, Topology.simplexOperators]
      exact congrArg (TopologyModelSpec.simplexMap b) (Subsingleton.elim _ _) |>.trans rfl
    obtain ⟨e, he⟩ := nerveEquiv.symm.surjective b
    have p : Joined (classifyingVertex d) (vertex b) := by
      rw [← he]
      exact ⟨Topology.classifyingEdge (arrows e)⟩
    apply p.trans
    rw [← hv]
    have : PathConnectedSpace (SimplexCategory.toTop.{max u v}.obj n) := inferInstance
    exact (PathConnectedSpace.joined _ _).map (TopologyModelSpec.simplexMap a).hom.continuous
  exact ⟨⟨classifyingVertex d⟩, fun x y => (hjoin x).symm.trans (hjoin y)⟩

theorem contractible : Contractible.{u,v} := by
  intro E _ _ _ A h C
  let D := Extensions A C
  let X := B D
  let d := unit h C
  let x := classifyingVertex d
  let : PathConnectedSpace X := classifying_joined d (fromUnit h)
  let f : C(X, X) := ContinuousMap.const _ x
  have hw : P202Specs.Topology.IsWeakHomotopyEquivalence f := by
    constructor
    · exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨ZerothHomotopy.mk x, Subsingleton.elim _ _⟩⟩
    · intro n z
      change Function.Bijective (_ : HigherPi (n+1) X z → HigherPi (n+1) X x)
      have : Subsingleton (HigherPi (n+1) X x) := extension_higher_trivial h n
      let e := P202.Topology.CubeCollar.equiv (n := n) (PathConnectedSpace.somePath z x)
      have : Subsingleton (HigherPi (n+1) X z) := ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨1, Subsingleton.elim _ _⟩⟩
  obtain ⟨g, hg, _⟩ := Topology.realizationWhitehead (X := nerve D) (Y := nerve D) f
    ((Topology.whiteheadCompatibility f).mpr hw)
  have hc : g.comp f = ContinuousMap.const _ (g x) := rfl
  rw [hc] at hg
  let p : Path (g x) x := PathConnectedSpace.somePath (X := X) (g x) x
  exact hg.symm.trans ⟨{
    toFun := fun q => p q.1
    continuous_toFun := p.continuous.comp continuous_fst
    map_zero_left := fun _ => p.source
    map_one_left := fun _ => p.target }⟩

end Realization

end KTheoryFoundations.StabilizedExtensionBase
