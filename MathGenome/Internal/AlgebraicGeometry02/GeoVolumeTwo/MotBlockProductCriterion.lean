import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotBlockRetractions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaAssembly
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaRelativeStep
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaDescent
import Mathlib.CategoryTheory.IsoCat
import Mathlib.CategoryTheory.Pi.Basic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockProductCriterion

open CategoryTheory Opposite
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks.Regroup
variable {m n : PointedArity.{u+1}} (X : Listing n)
def support (j : Fin X.count) : Set (Fin n.size) := {i | X.route i = some j}

/-- A tuple of partial quotients from the product of all atoms.
An active empty block is the constant unit. -/
def quotient (s : Set (Fin X.count)) : atoms n ⟶ X where
  run t := {j | j ∈ s ∧ support X j ⊆ t}
  meet a b := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,Set.subset_inter_iff]
    tauto
  equivariant i a := by
    ext j
    change (j ∈ s ∧ support X j ⊆ mask (some i) a) ↔
      (j ∈ s ∧ support X j ⊆ a) ∧ some j ≠ X.route i
    constructor
    · rintro ⟨l,k⟩
      exact ⟨⟨l,fun t h => (k h).1⟩, fun h => (k (show i ∈ support X j from h.symm)).2 rfl⟩
    · rintro ⟨⟨l,k⟩,d⟩
      exact ⟨l,fun t ht => ⟨k ht,fun e => d (by cases Option.some.inj e; exact Eq.symm ht)⟩⟩

lemma quotient_top (s : Set (Fin X.count)) : (quotient X s).run Set.univ = s := by
  ext; simp [quotient]

lemma quotient_unique (f : atoms n ⟶ X) :
    quotient X (f.run Set.univ) = f := by
  let g := quotient X (f.run Set.univ)
  have full : g.run Set.univ = f.run Set.univ := quotient_top _ _
  have step (t : Set (Fin n.size)) (h : g.run t = f.run t) (i : Fin n.size) :
      g.run (t \ {i}) = f.run (t \ {i}) := by
    have e : t \ {i} = mask ((atoms n).route i) t := by
      ext; simp [atoms,mask]
    rw [e,g.equivariant,f.equivariant,h]
  apply Operation.ext
  funext t
  change g.run t = f.run t
  suffices ∀ a : Set (Fin n.size), g.run aᶜ = f.run aᶜ by simpa using this tᶜ
  intro a
  induction a, Set.toFinite a using Set.Finite.induction_on with
  | empty => simpa using full
  | @insert i a _ _ ih =>
    have e : (insert i a)ᶜ = aᶜ \ {i} := by ext; simp; tauto
    rw [e]; exact step _ ih i

def operationEquiv : (atoms n ⟶ X) ≃ Set (Fin X.count) where
  toFun f := f.run Set.univ
  invFun := quotient X
  left_inv := quotient_unique X
  right_inv := quotient_top X

lemma quotient_comp {Y : Listing n} (s : Set (Fin X.count)) (f : X ⟶ Y) :
    quotient X s ≫ f = quotient Y (f.run s) := by
  apply (operationEquiv Y).injective
  change f.run ((quotient X s).run Set.univ) = (quotient Y (f.run s)).run Set.univ
  rw [quotient_top,quotient_top]

def cut (n : PointedArity.{u+1}) (a : Set (Fin n.size)) : atoms n ⟶ atoms n :=
  quotient (atoms n) a

lemma cut_run (a b : Set (Fin n.size)) : (cut n a).run b = a ∩ b := by
  ext i
  change (i ∈ a ∧ support (atoms n) i ⊆ b) ↔ i ∈ a ∩ b
  have e : support (atoms n) i = {i} := by ext; simp [support,atoms]
  rw [e,Set.singleton_subset_iff]
  rfl

lemma cut_comp (n : PointedArity.{u+1}) (a b : Set (Fin n.size)) :
    cut n a ≫ cut n b = cut n (a ∩ b) := by
  erw [cut,quotient_comp,cut_run,Set.inter_comm]
  rfl

lemma cut_id (n : PointedArity.{u+1}) : cut n Set.univ = 𝟙 _ :=
  quotient_unique (atoms n) (𝟙 _)

lemma cut_quotient (a : Set (Fin n.size)) (s : Set (Fin X.count)) :
    cut n a ≫ quotient X s = quotient X {j | j ∈ s ∧ support X j ⊆ a} :=
  quotient_comp (atoms n) a (quotient X s)

def live (s : Set (Fin n.size)) : Set (Fin X.count) := {j | support X j ⊆ s}

@[simp] lemma live_top : live X Set.univ = Set.univ := by ext; simp [live]

lemma live_inter (s t : Set (Fin n.size)) : live X (s ∩ t) = live X s ∩ live X t := by
  ext; simp [live,Set.subset_inter_iff]

variable (a : m ⟶ n)
abbrev groups : Listing m := ⟨n.size,fun i => (a i).bind some⟩

lemma live_comp (s : Set (Fin m.size)) :
    live ((reindex a).obj X) s = live X (live (groups a) s) := by
  ext j
  constructor
  · intro h i hi k hk
    apply h
    change (a k).bind X.route = some j
    change (a k).bind some = some i at hk
    simp at hk
    rw [hk]
    exact hi
  · intro h k hk
    change (a k).bind X.route = some j at hk
    cases e : a k with
    | none => simp [e] at hk
    | some i =>
      rw [e] at hk
      apply h (show i ∈ support X j from hk)
      change (a k).bind some = some i
      rw [e]; rfl

/-- The comma category restricted to the object of atoms. -/
structure Into : Type u where
  bits : Set (Fin X.count)

@[ext] structure SliceMap (P Q : Into X) where
  keep : Set (Fin n.size)
  rule : P.bits = Q.bits ∩ live X keep

instance : Category (Into X) where
  Hom := SliceMap X
  id P := ⟨Set.univ, by simp⟩
  comp f g := ⟨f.keep ∩ g.keep, by
    rw [f.rule,g.rule,live_inter]; ext; simp; tauto⟩
  id_comp f := SliceMap.ext (Set.univ_inter _)
  comp_id f := SliceMap.ext (Set.inter_univ _)
  assoc _ _ _ := SliceMap.ext (Set.inter_assoc _ _ _)

lemma triangle (P Q : Into X) (b : Set (Fin n.size)) :
    cut n b ≫ quotient X Q.bits = quotient X P.bits ↔ P.bits = Q.bits ∩ live X b := by
  erw [cut_quotient, (operationEquiv X).symm.injective.eq_iff]
  exact eq_comm

/-- An operation through the reindexed product of atoms. -/
structure Pair : Type u where
  inner : Into (groups a)
  outer : Into X

@[ext] structure PairMap (P Q : Pair X a) where
  keep : Set (Fin m.size)
  mid : P.outer ⟶ Q.outer
  square : Q.inner.bits ∩ live (groups a) keep = P.inner.bits ∩ mid.keep

instance : Category (Pair X a) where
  Hom := PairMap X a
  id P := ⟨Set.univ,𝟙 _,by change _ = _ ∩ Set.univ; rw [live_top]⟩
  comp {P Q R} f g := ⟨f.keep ∩ g.keep,f.mid ≫ g.mid,by
    change _ = _ ∩ (f.mid.keep ∩ g.mid.keep)
    rw [live_inter,Set.inter_comm (live _ f.keep),← Set.inter_assoc,g.square,
      Set.inter_right_comm, f.square,Set.inter_assoc]⟩
  id_comp f := PairMap.ext (Set.univ_inter _) (Category.id_comp _)
  comp_id f := PairMap.ext (Set.inter_univ _) (Category.comp_id _)
  assoc _ _ _ := PairMap.ext (Set.inter_assoc _ _ _) (Category.assoc _ _ _)

def result (P : Pair X a) : Into ((reindex a).obj X) :=
  ⟨P.outer.bits ∩ live X P.inner.bits⟩

lemma result_rule {P Q : Pair X a} (f : P ⟶ Q) :
    (result X a P).bits = (result X a Q).bits ∩ live ((reindex a).obj X) f.keep := by
  change P.outer.bits ∩ live X P.inner.bits =
    Q.outer.bits ∩ live X Q.inner.bits ∩ live ((reindex a).obj X) f.keep
  rw [live_comp,Set.inter_assoc,← live_inter,f.square,live_inter,f.mid.rule]
  ext; simp; tauto

def flatten : Pair X a ⥤ Into ((reindex a).obj X) where
  obj := result X a
  map f := ⟨f.keep,result_rule X a f⟩
  map_id _ := SliceMap.ext rfl
  map_comp _ _ := SliceMap.ext rfl

lemma composite (P : Pair X a) :
    quotient (groups a) P.inner.bits ≫ (reindex a).map (quotient X P.outer.bits) =
      quotient ((reindex a).obj X) (result X a P).bits :=
  quotient_comp (groups a) _ _

def split : Into ((reindex a).obj X) ⥤ Pair X a where
  obj U := ⟨⟨Set.univ⟩,⟨U.bits⟩⟩
  map f := ⟨f.keep,⟨live (groups a) f.keep,by rw [f.rule, live_comp]; rfl⟩,rfl⟩
  map_id _ := PairMap.ext rfl (SliceMap.ext (live_top (groups a)))
  map_comp f g := PairMap.ext rfl (SliceMap.ext (live_inter (groups a) f.keep g.keep))

lemma reduced {P Q : Pair X a} (f : P ⟶ Q) :
    P.inner.bits ∩ (f.mid.keep ∩ live (groups a) f.keep) = P.inner.bits ∩ f.mid.keep := by
  rw [← Set.inter_assoc, ← f.square,Set.inter_assoc,Set.inter_self]

def normalize : Pair X a ⥤ Pair X a where
  obj P := ⟨P.inner,⟨(result X a P).bits⟩⟩
  map {P Q} f := ⟨f.keep,⟨f.mid.keep ∩ live (groups a) f.keep,by
    change P.outer.bits ∩ live X P.inner.bits =
      Q.outer.bits ∩ live X Q.inner.bits ∩ live X (f.mid.keep ∩ live (groups a) f.keep)
    rw [Set.inter_assoc,← live_inter,Set.inter_comm f.mid.keep,
      ← Set.inter_assoc,f.square,Set.inter_assoc,Set.inter_self,live_inter,f.mid.rule]
    ext; simp; tauto⟩,f.square.trans (reduced X a f).symm⟩
  map_id P := PairMap.ext rfl (SliceMap.ext (by
    change Set.univ ∩ live (groups a) Set.univ = Set.univ
    simp))
  map_comp f g := PairMap.ext rfl (SliceMap.ext (by
    change (f.mid.keep ∩ g.mid.keep) ∩ live (groups a) (f.keep ∩ g.keep) =
      (f.mid.keep ∩ live (groups a) f.keep) ∩ (g.mid.keep ∩ live (groups a) g.keep)
    rw [live_inter]; ext; simp; tauto))

def restore : normalize X a ⟶ 𝟭 _ where
  app P := ⟨Set.univ,⟨P.inner.bits,rfl⟩,by
    change P.inner.bits ∩ live (groups a) Set.univ = P.inner.bits ∩ P.inner.bits
    simp⟩
  naturality {P Q} f := by
    apply PairMap.ext
    · exact (Set.inter_univ _).trans (Set.univ_inter _).symm
    · apply SliceMap.ext
      change (f.mid.keep ∩ live (groups a) f.keep) ∩ Q.inner.bits = P.inner.bits ∩ f.mid.keep
      rw [Set.inter_comm,Set.inter_comm f.mid.keep,← Set.inter_assoc,f.square,
        Set.inter_assoc,Set.inter_self]

def restrict : flatten X a ⋙ split X a ⟶ normalize X a where
  app P := ⟨Set.univ,⟨P.inner.bits,by
    change P.outer.bits ∩ live X P.inner.bits =
      P.outer.bits ∩ live X P.inner.bits ∩ live X P.inner.bits
    rw [Set.inter_assoc,Set.inter_self]⟩,by
    change P.inner.bits ∩ live (groups a) Set.univ = Set.univ ∩ P.inner.bits
    simp⟩
  naturality {P Q} f := by
    apply PairMap.ext
    · exact (Set.inter_univ _).trans (Set.univ_inter _).symm
    · apply SliceMap.ext
      change live (groups a) f.keep ∩ Q.inner.bits =
        P.inner.bits ∩ (f.mid.keep ∩ live (groups a) f.keep)
      rw [Set.inter_comm,f.square,reduced]

abbrev OverResult (U : Into ((reindex a).obj X)) := StructuredArrow U (flatten X a)
variable (U : Into ((reindex a).obj X))

def center : OverResult X a U :=
  StructuredArrow.mk (Y := (split X a).obj U) (show U ⟶ (flatten X a).obj ((split X a).obj U) from
    ⟨Set.univ,by
      change U.bits = (U.bits ∩ live X Set.univ) ∩ live ((reindex a).obj X) Set.univ
      simp; exact (Set.inter_univ _).symm⟩)

def shorten : OverResult X a U ⥤ OverResult X a U where
  obj P := StructuredArrow.mk (Y := (normalize X a).obj P.right)
    (show U ⟶ (flatten X a).obj ((normalize X a).obj P.right) from
      ⟨P.hom.keep,by
        rw [P.hom.rule]
        change (_ ∩ live X P.right.inner.bits) ∩ live ((reindex a).obj X) P.hom.keep =
          (_ ∩ live X P.right.inner.bits ∩ live X P.right.inner.bits) ∩ _
        rw [Set.inter_assoc P.right.outer.bits,Set.inter_self]⟩)
  map {P Q} f := StructuredArrow.homMk ((normalize X a).map f.right) (by
    apply SliceMap.ext
    have e := congrArg SliceMap.keep (StructuredArrow.w f)
    exact e)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

def toOriginal : shorten X a U ⟶ 𝟭 _ where
  app P := StructuredArrow.homMk ((restore X a).app P.right) (by
    apply SliceMap.ext
    exact Set.inter_univ P.hom.keep)
  naturality {P Q} f := StructuredArrow.ext _ _ ((restore X a).naturality f.right)

def fromCenter : (Functor.const _).obj (center X a U) ⟶ shorten X a U where
  app P := StructuredArrow.homMk ((split X a).map P.hom ≫ (restrict X a).app P.right) (by
    apply SliceMap.ext
    change Set.univ ∩ (P.hom.keep ∩ Set.univ) = P.hom.keep
    simp)
  naturality {P Q} f := by
    apply StructuredArrow.ext
    change 𝟙 _ ≫ ((split X a).map Q.hom ≫ (restrict X a).app Q.right) =
      ((split X a).map P.hom ≫ (restrict X a).app P.right) ≫ (normalize X a).map f.right
    rw [Category.id_comp,Category.assoc,← (restrict X a).naturality,
      Functor.comp_map,← Category.assoc,← Functor.map_comp,StructuredArrow.w]

/-- The source diagram in the comma category, with its endomorphisms. -/
def source : Into X ⥤ Listing n where
  obj _ := atoms n
  map f := cut n f.keep
  map_id _ := cut_id n
  map_comp _ _ := (cut_comp n _ _).symm

def legs : source X ⟶ (Functor.const _).obj X where
  app P := quotient X P.bits
  naturality P Q f := by
    erw [Functor.const_obj_map,Category.comp_id]
    exact (triangle X P Q _).mpr f.rule

def outer : Pair X a ⥤ Into X where
  obj P := P.outer
  map f := f.mid

def firstStage : flatten X a ⋙ source ((reindex a).obj X) ⟶
    outer X a ⋙ source X ⋙ reindex a where
  app P := quotient (groups a) P.inner.bits
  naturality P Q f := by
    change cut m f.keep ≫ quotient (groups a) Q.inner.bits =
      quotient (groups a) P.inner.bits ≫ (reindex a).map (cut n f.mid.keep)
    erw [cut_quotient,quotient_comp]
    change quotient (groups a) (Q.inner.bits ∩ live (groups a) f.keep) =
      quotient (groups a) ((cut n f.mid.keep).run P.inner.bits)
    rw [f.square,cut_run,Set.inter_comm]

lemma legs_factor (P : Pair X a) :
    (firstStage X a).app P ≫ (reindex a).map ((legs X).app ((outer X a).obj P)) =
      (legs ((reindex a).obj X)).app ((flatten X a).obj P) :=
  composite X a P

variable (T : Into X)
abbrev Above := CostructuredArrow (outer X a) T

def fiber : Into (groups a) ⥤ Pair X a where
  obj S := ⟨S,T⟩
  map {P Q} f := ⟨f.keep,𝟙 T, by
    change Q.bits ∩ live (groups a) f.keep = P.bits ∩ Set.univ
    rw [Set.inter_univ,f.rule]⟩
  map_id _ := PairMap.ext rfl rfl
  map_comp _ _ := PairMap.ext rfl (Category.id_comp _).symm

def includeFiber : Into (groups a) ⥤ Above X a T where
  obj S := CostructuredArrow.mk (Y := (fiber X a T).obj S)
    (show (outer X a).obj ((fiber X a T).obj S) ⟶ T from 𝟙 T)
  map f := CostructuredArrow.homMk ((fiber X a T).map f) (Category.id_comp (𝟙 T))
  map_id _ := CostructuredArrow.ext _ _ ((fiber X a T).map_id _)
  map_comp _ _ := CostructuredArrow.ext _ _ ((fiber X a T).map_comp _ _)

def push : Above X a T ⥤ Into (groups a) where
  obj P := ⟨P.left.inner.bits ∩ P.hom.keep⟩
  map {P Q} f := ⟨f.left.keep, by
    have h := congrArg SliceMap.keep (CostructuredArrow.w f)
    change f.left.mid.keep ∩ Q.hom.keep = P.hom.keep at h
    change P.left.inner.bits ∩ P.hom.keep =
      Q.left.inner.bits ∩ Q.hom.keep ∩ live (groups a) f.left.keep
    rw [← h,← Set.inter_assoc,Set.inter_right_comm Q.left.inner.bits,f.left.square]⟩
  map_id _ := SliceMap.ext rfl
  map_comp _ _ := SliceMap.ext rfl

def pushUnit : 𝟭 _ ⟶ push X a T ⋙ includeFiber X a T where
  app P := CostructuredArrow.homMk (show P.left ⟶ (fiber X a T).obj ((push X a T).obj P)
    from ⟨Set.univ,P.hom,by
      change P.left.inner.bits ∩ P.hom.keep ∩ live (groups a) Set.univ = _
      rw [live_top, Set.inter_univ]⟩) (Category.comp_id P.hom)
  naturality {P Q} f := by
    apply CostructuredArrow.ext
    apply PairMap.ext
    · exact (Set.inter_univ _).trans (Set.univ_inter _).symm
    · exact (CostructuredArrow.w f).trans (Category.comp_id P.hom).symm

def pushCounit : includeFiber X a T ⋙ push X a T ⟶ 𝟭 _ where
  app S := ⟨Set.univ,by
    change S.bits ∩ Set.univ = S.bits ∩ live (groups a) Set.univ
    rw [live_top]⟩
  naturality _ _ f := SliceMap.ext ((Set.inter_univ f.keep).trans (Set.univ_inter _).symm)

def fiberAdjunction : push X a T ⊣ includeFiber X a T :=
  Adjunction.mkOfUnitCounit {
    unit := pushUnit X a T
    counit := pushCounit X a T
    left_triangle := by
      apply NatTrans.ext
      funext P
      apply SliceMap.ext
      exact (Set.univ_inter _).trans (Set.univ_inter _)
    right_triangle := by
      apply NatTrans.ext
      funext S
      apply CostructuredArrow.ext
      apply PairMap.ext
      · exact (Set.univ_inter _).trans (Set.univ_inter _)
      · apply SliceMap.ext
        exact (Set.univ_inter _).trans (Set.univ_inter _)
  }

lemma fiber_legs (S : Into (groups a)) :
    (firstStage X a).app ((fiber X a T).obj S) = (legs (groups a)).app S := rfl
abbrev atom (i : Fin n.size) : Listing n := ⟨1,fun j => if j = i then some 0 else none⟩

lemma atom_support (i : Fin n.size) (j : Fin (atom (n := n) i).count) :
    support (atom (n := n) i) j = {i} := by
  have e : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  ext t
  by_cases h : t = i <;> simp [support,atom,h]

def project (i : Fin n.size) : atoms n ⟶ atom (n := n) i :=
  quotient _ Set.univ

def axis (i : Fin n.size) : atom (n := n) i ⟶ atoms n where
  run t := {j | j = i ∧ (0 : Fin 1) ∈ t}
  meet a b := by ext; simp; tauto
  equivariant j t := by
    ext k
    change (k = i ∧ (0 : Fin 1) ∈ mask (if j = i then some 0 else none) t) ↔
      (k = i ∧ (0 : Fin 1) ∈ t) ∧ some k ≠ some j
    by_cases h : k = i
    · subst k
      by_cases d : j = i
      · subst j; simp [mask]
      · simp [mask,d,Ne.symm d]
    · simp [h]

lemma project_run (i : Fin n.size) (a : Set (Fin n.size)) (j : Fin 1) :
    j ∈ (project (n := n) i).run a ↔ i ∈ a := by
  change (j ∈ Set.univ ∧ support (atom (n := n) i) j ⊆ a) ↔ _
  rw [atom_support, Set.singleton_subset_iff]
  simp

lemma axis_project (i : Fin n.size) : axis (n := n) i ≫ project i = 𝟙 _ := by
  apply Operation.ext
  funext t
  ext j
  have e : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  exact (project_run (n := n) i _ 0).trans (and_iff_right rfl)


lemma elementary_retract {r : ℕ} (B : Listing (⟨r⟩ : PointedArity.{u+2}))
    (h : elementary r (nerveEquiv.symm B)) :
    ∃ (i : B ⟶ atoms _) (q : atoms _ ⟶ B), i ≫ q = 𝟙 B := by
  rcases h with h | ⟨i,h⟩ | h
  · have e := nerveEquiv.symm.injective h
    subst B
    refine ⟨zero _ _,zero _ _,Operation.ext ?_⟩
    funext s
    ext j
    exact Fin.elim0 j
  · have e := nerveEquiv.symm.injective h
    subst B
    exact ⟨axis i,project i,axis_project i⟩
  · have e := nerveEquiv.symm.injective h
    subst B
    exact ⟨𝟙 _,𝟙 _,Category.id_comp _⟩

def toSlice : Into X ⥤ Over X where
  obj P := Over.mk (quotient X P.bits)
  map {P Q} f := Over.homMk (cut n f.keep) ((triangle X P Q _).mpr f.rule)
  map_id _ := Over.OverMorphism.ext (cut_id n)
  map_comp _ _ := Over.OverMorphism.ext (cut_comp n _ _).symm

variable {X} {B : Listing n} (f : B ⟶ X) (i : B ⟶ atoms n) (q : atoms n ⟶ B)
    (h : i ≫ q = 𝟙 B)
include h

def retractCenter : StructuredArrow (Over.mk f) (toSlice X) :=
  StructuredArrow.mk (Y := (⟨(q ≫ f).run Set.univ⟩ : Into X))
    (Over.homMk i (by
      change i ≫ quotient X ((q ≫ f).run Set.univ) = f
      rw [quotient_unique,← Category.assoc,h,Category.id_comp]))

def contraction : (Functor.const _).obj (retractCenter f i q h) ⟶ 𝟭 _ where
  app P := by
    let g : atoms n ⟶ atoms n := q ≫ P.hom.left
    have e : cut n (g.run Set.univ) = g := quotient_unique _ _
    refine StructuredArrow.homMk (show (retractCenter f i q h).right ⟶ P.right from
      ⟨g.run Set.univ,(triangle X _ _ _).mp ?_⟩) ?_
    · change cut n (g.run Set.univ) ≫ quotient X P.right.bits =
        quotient X ((q ≫ f).run Set.univ)
      rw [e,quotient_unique]
      exact (Category.assoc q P.hom.left _).trans (congrArg (q ≫ ·) (Over.w P.hom))
    · apply Over.OverMorphism.ext
      change i ≫ cut n (g.run Set.univ) = P.hom.left
      rw [e]
      dsimp [g]
      erw [← Category.assoc,h,Category.id_comp]
  naturality {P Q} g := by
    erw [Functor.const_obj_map,Category.id_comp]
    apply StructuredArrow.ext
    apply SliceMap.ext
    change (q ≫ Q.hom.left).run Set.univ =
      (q ≫ P.hom.left).run Set.univ ∩ g.right.keep
    have w := congrArg (fun t => t.left) (StructuredArrow.w g)
    change P.hom.left ≫ cut n g.right.keep = Q.hom.left at w
    erw [← w,← Category.assoc]
    change (cut n g.right.keep).run ((q ≫ P.hom.left).run Set.univ) = _
    exact (cut_run (n := n) g.right.keep ((q ≫ P.hom.left).run Set.univ)).trans (Set.inter_comm _ _)
end GeoVolumeTwo.Mot.Based.Blocks.Regroup

namespace GeoVolumeTwo.Mot.Based.Blocks.Regroup
variable {n : PointedArity.{u+1}} (X : Listing n)

/-- The factor at none records cuts of the unused variables. It has one
object. Each output, even one with empty support, has two possible states. -/
@[ext] structure State (j : Option (Fin X.count)) : Type u where
  active : Prop
  used : active → j ≠ none

def survives (j : Option (Fin X.count)) (s : Set (Fin n.size)) :=
  ∀ i, X.route i = j → i ∈ s

variable {X} {j : Option (Fin X.count)}
@[ext] structure StateMap (P Q : State X j) where
  keep : Set (Fin n.size)
  outside : ∀ i, X.route i ≠ j → i ∈ keep
  rule : P.active ↔ Q.active ∧ survives X j keep

instance : Category (State X j) where
  Hom := StateMap
  id P := ⟨Set.univ,fun _ _ => trivial,iff_self_and.mpr (fun _ _ _ => trivial)⟩
  comp f g := ⟨f.keep ∩ g.keep,fun i h => ⟨f.outside i h,g.outside i h⟩,by
    rw [f.rule,g.rule]
    exact ⟨fun h => ⟨h.1.1,fun i e => ⟨h.2 i e,h.1.2 i e⟩⟩,
      fun h => ⟨⟨h.1,fun i e => (h.2 i e).2⟩,fun i e => (h.2 i e).1⟩⟩⟩
  id_comp f := StateMap.ext (Set.univ_inter _)
  comp_id f := StateMap.ext (Set.inter_univ _)
  assoc f g h := StateMap.ext (Set.inter_assoc _ _ _)

variable (X)
def state (P : Into X) (j : Option (Fin X.count)) : State X j :=
  ⟨∃ b, j = some b ∧ b ∈ P.bits,by rintro ⟨b,rfl,_⟩; simp⟩

lemma state_some (P : Into X) (b : Fin X.count) :
    (state X P (some b)).active ↔ b ∈ P.bits := by simp [state]

def components : Into X ⥤ (∀ j, State X j) where
  obj := state X
  map {P Q} f j := ⟨{i | X.route i = j → i ∈ f.keep},fun _ h e => (h e).elim,by
    cases j with
    | none => simp [state]
    | some b =>
      rw [state_some,state_some,f.rule]
      exact ⟨fun h => ⟨h.1,fun i e _ => h.2 e⟩,
        fun h => ⟨h.1,fun i e => h.2 i e e⟩⟩⟩
  map_id P := by
    funext j
    apply StateMap.ext
    change {i | X.route i = j → i ∈ Set.univ} = Set.univ
    simp
  map_comp f g := by
    funext j
    apply StateMap.ext
    ext i
    exact imp_and

instance components_iso : (components X).IsIso where
  faithful := ⟨by
    intro P Q f g e
    apply SliceMap.ext
    ext i
    have h := Set.ext_iff.mp (congrArg StateMap.keep (congrFun e (X.route i))) i
    exact ⟨fun t => h.mp (fun _ => t) rfl,fun t => h.mpr (fun _ => t) rfl⟩⟩
  full := ⟨by
    intro P Q f
    let s := {i | i ∈ (f (X.route i)).keep}
    have same (i j) (e : X.route i = j) : i ∈ s ↔ i ∈ (f j).keep := by subst j; rfl
    have rule : P.bits = Q.bits ∩ live X s := by
      ext b
      erw [← state_some, (f (some b)).rule]
      change (state X Q (some b)).active ∧ _ ↔ _
      rw [state_some]
      exact ⟨fun h => ⟨h.1,fun i e => (same i _ e).mpr (h.2 i e)⟩,
        fun h => ⟨h.1,fun i e => (same i _ e).mp (h.2 e)⟩⟩
    refine ⟨⟨s,rule⟩,?_⟩
    funext j
    apply StateMap.ext
    ext i
    change (X.route i = j → i ∈ s) ↔ i ∈ (f j).keep
    by_cases e : X.route i = j
    · rw [imp_iff_right e,same i j e]
    · simp [e,(f j).outside i e]⟩
  bijective_obj := by
    constructor
    · rintro ⟨p⟩ ⟨q⟩ e
      congr 1
      ext b
      exact (state_some X ⟨p⟩ b).symm.trans
        ((Iff.of_eq (congrArg State.active (congrFun e (some b)))).trans (state_some X ⟨q⟩ b))
    · intro P
      refine ⟨⟨{b | (P (some b)).active}⟩,?_⟩
      funext j
      apply State.ext
      apply propext
      cases j with
      | some b => exact state_some X _ b
      | none => exact ⟨fun h => ((state X _ none).used h rfl).elim,
          fun h => ((P none).used h rfl).elim⟩

/-- Project to one output of a listing, retaining precisely its labels. -/
abbrev block (b : Fin X.count) : Listing n :=
  ⟨1,fun i => if X.route i = some b then some 0 else none⟩

def projection (b : Fin X.count) : X ⟶ block X b where
  run s := {_t | b ∈ s }
  meet _ _ := rfl
  equivariant i s := by
    ext t
    have ht : t = (0 : Fin 1) := Subsingleton.elim _ _
    subst t
    by_cases h : X.route i = some b
    · simp [mask,block,h]
    · simp [mask,block,h,Ne.symm h]

lemma block_support (b : Fin X.count) (t : Fin (block X b).count) :
    support (block X b) t = support X b := by
  have ht : t = (0 : Fin 1) := Subsingleton.elim _ _
  subst t
  ext i
  simp [support,block]

def onBlock (b : Fin X.count) : Into X ⥤ Into (block X b) where
  obj P := ⟨{_t | b ∈ P.bits}⟩
  map {P Q} f := ⟨f.keep,by
    ext t
    change b ∈ P.bits ↔ b ∈ Q.bits ∧ support (block X b) t ⊆ f.keep
    rw [block_support,f.rule]; rfl⟩
  map_id _ := SliceMap.ext rfl
  map_comp _ _ := SliceMap.ext rfl

lemma projected_leg (b : Fin X.count) (P : Into X) :
    (legs X).app P ≫ projection X b =
      (legs (block X b)).app ((onBlock X b).obj P) :=
  quotient_comp X P.bits (projection X b)

/-- Extend the cut in one factor by identities off the fiber. -/
def inflate (b : Fin X.count) : State X (some b) ⥤ Into (block X b) where
  obj P := ⟨{_t | P.active}⟩
  map {P Q} f := ⟨f.keep,by
    ext t
    change P.active ↔ Q.active ∧ support (block X b) t ⊆ f.keep
    rw [block_support]; exact f.rule⟩
  map_id _ := SliceMap.ext rfl
  map_comp _ _ := SliceMap.ext rfl

def reduceBlock (b : Fin X.count) : Into (block X b) ⥤ State X (some b) where
  obj P := ⟨0 ∈ P.bits,by simp⟩
  map {P Q} f := ⟨{i | X.route i = some b → i ∈ f.keep}, fun _ h e => (h e).elim, by
    change 0 ∈ P.bits ↔ 0 ∈ Q.bits ∧ _
    rw [f.rule]
    change (0 ∈ Q.bits ∧ support (block X b) 0 ⊆ f.keep) ↔ _
    rw [block_support]
    exact ⟨fun h => ⟨h.1,fun i e _ => h.2 e⟩,
      fun h => ⟨h.1,fun i e => h.2 i e e⟩⟩⟩
  map_id _ := by
    apply StateMap.ext
    change {i | X.route i = some b → i ∈ Set.univ} = Set.univ
    simp
  map_comp _ _ := by apply StateMap.ext; ext; exact imp_and

lemma factor_projection (b : Fin X.count) :
    onBlock X b ⋙ reduceBlock X b = components X ⋙ Pi.eval (State X) (some b) := by
  apply Functor.hext
  · intro P
    exact State.ext (propext (state_some X P b).symm)
  · intro P Q f
    have aux {P Q P' Q' : State X (some b)} {f : P ⟶ Q} {g : P' ⟶ Q'}
        (e : P = P') (d : Q = Q') (h : f.keep = g.keep) : HEq f g := by
      subst P' Q'; exact heq_of_eq (StateMap.ext h)
    exact aux (State.ext (propext (state_some X P b).symm))
      (State.ext (propext (state_some X Q b).symm)) rfl

lemma section_block (b : Fin X.count) :
    inflate X b ⋙ reduceBlock X b = 𝟭 _ := by
  apply Functor.hext
  · intro P; rfl
  · intro P Q f
    apply heq_of_eq
    apply StateMap.ext
    ext i
    change (X.route i = some b → i ∈ f.keep) ↔ i ∈ f.keep
    by_cases e : X.route i = some b
    · exact imp_iff_right e
    · simp [e,f.outside i e]

/-- Removing every unused input is natural even though the reverse
composite of the two indexing functors need not be the identity. -/
def prune (b : Fin X.count) :
    𝟭 (Into (block X b)) ⟶ reduceBlock X b ⋙ inflate X b where
  app P := ⟨support X b,by
    ext t
    change t ∈ P.bits ↔ 0 ∈ P.bits ∧ support (block X b) t ⊆ support X b
    rw [block_support,Subsingleton.elim t 0,and_iff_left (Set.Subset.rfl)]⟩
  naturality {P Q} f := by
    apply SliceMap.ext
    ext i
    change (i ∈ f.keep ∧ X.route i = some b) ↔
      X.route i = some b ∧ (X.route i = some b → i ∈ f.keep)
    tauto

open Classical in
/-- Splitting a cut in the indexing category itself. -/
theorem split_cut (s : Set (Fin n.size)) :
    ∃ (D : Listing n) (p : atoms n ⟶ D) (i : D ⟶ atoms n),
      p ≫ i = cut n s ∧ i ≫ p = 𝟙 D := by
  let e := Fintype.equivFin s
  let D : Listing n := ⟨Fintype.card s, fun k => if h : k ∈ s then some (e ⟨k,h⟩) else none⟩
  have route (k : Fin n.size) (h : k ∈ s) : D.route k = some (e ⟨k,h⟩) := by
    simp [D,h]
  have supp (j : s) : support D (e j) = {j.val} := by
    ext k
    change (if h : k ∈ s then some (e ⟨k,h⟩) else none) = some (e j) ↔ k = j.val
    by_cases h : k ∈ s
    · simp [h,Subtype.ext_iff]
    · rw [dite_eq_right h]
      exact iff_of_false (by simp) (by rintro rfl; exact h j.property)
  let i : D ⟶ atoms n := {
    run t := {k | ∃ h : k ∈ s, e ⟨k,h⟩ ∈ t}
    meet t u := by
      ext k
      exact ⟨by rintro ⟨h,a,b⟩; exact ⟨⟨h,a⟩,⟨h,b⟩⟩,
        by rintro ⟨⟨h,a⟩,⟨_,b⟩⟩; exact ⟨h,a,b⟩⟩
    equivariant k t := by
      ext l
      change (∃ h : l ∈ s, e ⟨l,h⟩ ∈ t ∧ some (e ⟨l,h⟩) ≠ D.route k) ↔
        (∃ h : l ∈ s, e ⟨l,h⟩ ∈ t) ∧ some l ≠ some k
      constructor
      · rintro ⟨h,a,b⟩
        refine ⟨⟨h,a⟩,fun d => b ?_⟩
        cases Option.some.inj d
        exact (route k h).symm
      · rintro ⟨⟨h,a⟩,b⟩
        exact ⟨h,a,fun d => b (congrArg some (show l = k from
          (Set.mem_singleton_iff.mp (show k ∈ ({l} : Set _) from by
            rw [← supp ⟨l,h⟩]; exact d.symm)).symm))⟩ }
  refine ⟨D,quotient D Set.univ,i,?_,?_⟩
  · rw [quotient_comp]
    unfold cut
    congr 1
    ext k
    exact ⟨fun h => h.choose,fun h => ⟨h,trivial⟩⟩
  · apply Operation.ext
    funext t
    ext b
    obtain ⟨j,rfl⟩ := e.surjective b
    change (e j ∈ Set.univ ∧ support D (e j) ⊆ i.run t) ↔ e j ∈ t
    rw [supp,Set.singleton_subset_iff,and_iff_right (Set.mem_univ _)]
    exact ⟨by rintro ⟨_,h⟩; exact h,fun h => ⟨j.property,h⟩⟩

variable {D : Listing n} {s : Set (Fin n.size)}
variable (p : atoms n ⟶ D) (i : D ⟶ atoms n) (pi : p ≫ i = cut n s) (ip : i ≫ p = 𝟙 D)
include pi ip

lemma split_absorb : cut n s ≫ p = p ∧ i ≫ cut n s = i := by
  rw [← pi,Category.assoc,ip,Category.comp_id,← Category.assoc,ip,Category.id_comp]
  exact ⟨rfl,rfl⟩

def partDiagram (j : Option (Fin X.count)) : State X j ⥤ Listing n where
  obj _ := D
  map f := i ≫ cut n f.keep ≫ p
  map_id _ := by
    change i ≫ cut n Set.univ ≫ p = _
    rw [cut_id,Category.id_comp,ip]
  map_comp f g := by
    change i ≫ cut n (f.keep ∩ g.keep) ≫ p = _
    rw [Category.assoc,Category.assoc,← Category.assoc p,pi,← Category.assoc (cut n s),
      cut_comp,← Category.assoc (cut n f.keep),cut_comp,Set.inter_left_comm,
      ← cut_comp n s,Category.assoc (cut n s),← Category.assoc i (cut n s),(split_absorb p i pi ip).2]

lemma move_cut (t : Set (Fin n.size)) :
    cut n t ≫ p = p ≫ i ≫ cut n t ≫ p := by
  rw [← Category.assoc p,pi,← Category.assoc,cut_comp,Set.inter_comm,
    ← cut_comp,Category.assoc,(split_absorb p i pi ip).1]

lemma move_cut_back (t : Set (Fin n.size)) :
    (i ≫ cut n t ≫ p) ≫ i = i ≫ cut n t := by
  rw [Category.assoc,Category.assoc,pi,cut_comp,
    Set.inter_comm,← cut_comp,← Category.assoc,(split_absorb p i pi ip).2]

variable (b : Fin X.count) (hs : s = support X b)
include hs
lemma local_cut {P Q : Into (block X b)} (f : P ⟶ Q) :
    cut n f.keep ≫ p = p ≫ (partDiagram X p i pi ip (some b)).map ((reduceBlock X b).map f) := by
  change _ = p ≫ i ≫ cut n {k | X.route k = some b → k ∈ f.keep} ≫ p
  rw [← Category.assoc p,pi,← Category.assoc,cut_comp]
  have e : s ∩ {k | X.route k = some b → k ∈ f.keep} = f.keep ∩ s := by
    rw [hs]; ext k
    change (X.route k = some b ∧ (X.route k = some b → k ∈ f.keep)) ↔ _
    exact ⟨fun h => ⟨h.2 h.1,h.1⟩, fun h => ⟨h.2,fun _ => h.1⟩⟩
  rw [e,← cut_comp,Category.assoc,(split_absorb p i pi ip).1]

def blockMap : source (block X b) ⟶ reduceBlock X b ⋙ partDiagram X p i pi ip (some b) where
  app _ := p
  naturality _ _ f := local_cut X p i pi ip b hs f

def partLegs : partDiagram X p i pi ip (some b) ⟶ (Functor.const _).obj (block X b) where
  app P := i ≫ (legs (block X b)).app ((inflate X b).obj P)
  naturality P Q f := by
    erw [Functor.const_obj_map,Category.comp_id,← Category.assoc,move_cut_back p i pi ip]
    have e := (legs (block X b)).naturality ((inflate X b).map f)
    erw [Functor.const_obj_map,Category.comp_id] at e
    erw [Category.assoc]
    exact congrArg (i ≫ ·) e

lemma block_factor (P : Into (block X b)) :
    (blockMap X p i pi ip b hs).app P ≫ (partLegs X p i pi ip b).app ((reduceBlock X b).obj P) =
      (legs (block X b)).app P := by
  change p ≫ i ≫ quotient (block X b) {_t | 0 ∈ P.bits} = quotient (block X b) P.bits
  rw [← Category.assoc,pi,hs,cut_quotient]
  congr 1
  ext t
  change (0 ∈ P.bits ∧ support (block X b) t ⊆ support X b) ↔ t ∈ P.bits
  rw [block_support,Subsingleton.elim t 0,and_iff_left Set.Subset.rfl]

end GeoVolumeTwo.Mot.Based.Blocks.Regroup
open MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
namespace GeoVolumeTwo.Mot.Based.Blocks.Regroup
open GeoVolumeTwo.MotYonedaFree GeoVolumeTwo.MotMappingCore
open Restriction Restriction.Objects Interchange
variable {A B T : SSet.{u}}

/-- A two-step deformation over the indexing diagram suffices to
restrict colimits. It remains a deformation after any base change. -/
theorem restrict_deformation (r : B ⟶ A) (s : A ⟶ B) (rs : s ≫ r = 𝟙 _)
    (m : B ⟶ B) (H G : B ⊗ Δ[1] ⟶ B)
    (h₁ : ι₁ ≫ H = m) (g₀ : ι₀ ≫ G = m)
    (ends : (ι₀ ≫ H = r ≫ s ∧ ι₁ ≫ G = 𝟙 B) ∨ (ι₀ ≫ H = 𝟙 B ∧ ι₁ ≫ G = r ≫ s))
    (hr : H ≫ r = fst _ _ ≫ r) (gr : G ≫ r = fst _ _ ≫ r)
    {E : SSet.{u}} [E.Quasicategory] (p : A ⟶ E) : RestrictionTest r p := by
  have test : SectionTest.{u} :=
    Transformations.sectionTest (Transformations.simplexTest Transformations.relativeStep)
  refine test r (𝟙 A) r (Category.comp_id _) ?_ p
  intro T a
  let X := fiberProduct a r
  let Y := fiberProduct a (𝟙 A)
  let v : X ⟶ T := first a r
  let w : X ⟶ B := second a r
  have vw : v ≫ a = w ≫ r := (fiberProductSquare _ _).w
  let d : X ⟶ Y := (onFibers r (𝟙 A) r (Category.comp_id _)).app a
  let e : Y ⟶ X := pairOver (first a (𝟙 A)) (second a (𝟙 A) ≫ s)
    (by rw [Category.assoc,rs]; exact (fiberProductSquare _ _).w)
  have ed : e ≫ d = 𝟙 _ := by
    apply over_ext
    · rfl
    · change (second a (𝟙 A) ≫ s) ≫ r = second a (𝟙 A)
      rw [Category.assoc,rs,Category.comp_id]
  let deform (L : B ⊗ Δ[1] ⟶ B) (hl : L ≫ r = fst _ _ ≫ r) : X ⊗ Δ[1] ⟶ X :=
    pairOver (fst _ _ ≫ v) ((w ▷ Δ[1]) ≫ L) (by
      rw [Category.assoc,Category.assoc,hl,vw]; rfl)
  have mid : ι₁ ≫ deform H hr = ι₀ ≫ deform G gr := by
    apply over_ext
    · change ι₁ ≫ fst _ _ ≫ v = ι₀ ≫ fst _ _ ≫ v
      rw [ι₀_fst_assoc,ι₁_fst_assoc]
    · change ι₁ ≫ (w ▷ Δ[1]) ≫ H = ι₀ ≫ (w ▷ Δ[1]) ≫ G
      rw [ι₁_comp_assoc,ι₀_comp_assoc,h₁,g₀]
  change WeakEquivalence d
  apply (testsWeak _).mp
  intro K _
  refine Function.bijective_iff_has_inverse.mpr ⟨pull e K,?_,?_⟩
  · intro z
    induction z using Quot.inductionOn with
    | _ f => exact congrArg (Quot.mk _) (show e ≫ d ≫ f = f by
        rw [← Category.assoc,ed,Category.id_comp])
  · intro z
    induction z using Quot.inductionOn with
    | _ f =>
      have eq : (Quot.mk GeoVolumeTwo.MotMappingCopowers.Step ((ι₀ ≫ deform H hr) ≫ f)) =
          Quot.mk _ ((ι₁ ≫ deform G gr) ≫ f) := by
        refine Eq.trans (b := Quot.mk _ ((ι₀ ≫ deform G gr) ≫ f)) ?_ ?_
        · apply Quot.sound
          exact ⟨deform H hr ≫ f,(Category.assoc _ _ _).symm,
            by rw [← Category.assoc,mid]⟩
        · apply Quot.sound
          exact ⟨deform G gr ≫ f,(Category.assoc _ _ _).symm,(Category.assoc _ _ _).symm⟩
      have left : (ι₀ ≫ deform H hr) ≫ w = w ≫ ι₀ ≫ H := ι₀_comp_assoc _ _
      have right : (ι₁ ≫ deform G gr) ≫ w = w ≫ ι₁ ≫ G := ι₁_comp_assoc _ _
      have l : (ι₀ ≫ deform H hr) ≫ v = v := ι₀_fst_assoc X v
      have k : (ι₁ ≫ deform G gr) ≫ v = v := ι₁_fst_assoc X v
      have de : (d ≫ e) ≫ w = w ≫ r ≫ s := rfl
      rcases ends with ⟨h,g⟩ | ⟨h,g⟩
      · have u : ι₀ ≫ deform H hr = d ≫ e := over_ext l (by
          change _ ≫ w = _ ≫ w; rw [left,h,de])
        have t : ι₁ ≫ deform G gr = 𝟙 X := over_ext k (by
          change _ ≫ w = _ ≫ w; rw [right,g,Category.comp_id,Category.id_comp])
        rw [u,t,Category.id_comp,Category.assoc] at eq
        exact eq
      · have u : ι₁ ≫ deform G gr = d ≫ e := over_ext k (by
          change _ ≫ w = _ ≫ w; rw [right,g,de])
        have t : ι₀ ≫ deform H hr = 𝟙 X := over_ext l (by
          change _ ≫ w = _ ≫ w; rw [left,h,Category.comp_id,Category.id_comp])
        rw [u,t,Category.id_comp,Category.assoc] at eq
        exact eq.symm

variable {C D : Type u} [Category.{0} C] [Category.{0} D] {F G : C ⥤ D}
def prismChain (α : F ⟶ G) {l : SimplexCategoryᵒᵖ} (c : ComposableArrows C l.unop.len)
    (t : Δ[1].obj l) : (nerve D).obj l :=
  let v := (stdSimplex.asOrderHom t).monotone.functor ⋙ ComposableArrows.mk₁ α
  { obj := fun i => (v.obj i).obj (c.obj i)
    map := fun {i j} f => (v.obj i).map (c.map f) ≫ (v.map f).app (c.obj j)
    map_id := by intro i; simp
    map_comp := by
      intro i j k f g
      simp only [Functor.map_comp,NatTrans.comp_app,Category.assoc]
      rw [← Category.assoc ((v.map f).app _),← NatTrans.naturality,Category.assoc] }

def prism (α : F ⟶ G) : nerve C ⊗ Δ[1] ⟶ nerve D where
  app _ := ↾fun x => prismChain α x.1 x.2
  naturality := by intros; rfl

lemma prism_start (α : F ⟶ G) : ι₀ ≫ prism α = nerveMap F := by
  ext l x
  apply Functor.hext
  · intro; rfl
  · intro i j f
    change F.map (x.map f) ≫ 𝟙 _ ≍ F.map (x.map f)
    rw [Category.comp_id]

lemma prism_end (α : F ⟶ G) : ι₁ ≫ prism α = nerveMap G := by
  ext l x
  apply Functor.hext
  · intro; rfl
  · intro i j f
    change G.map (x.map f) ≫ 𝟙 _ ≍ G.map (x.map f)
    rw [Category.comp_id]

variable {m n : PointedArity.{u+1}} (X : Listing n) (a : m ⟶ n)
lemma into_ext {P Q : Into X} (h : P.bits = Q.bits) : P = Q := by
  cases P; cases Q; congr

lemma slice_hext {P Q P' Q' : Into X} (e : P = P') (d : Q = Q')
    {f : P ⟶ Q} {g : P' ⟶ Q'} (h : f.keep = g.keep) : HEq f g := by
  subst P' Q'; exact heq_of_eq (SliceMap.ext h)

lemma split_flat :
    nerveMap (split X a) ≫ nerveMap (flatten X a) = 𝟙 _ := by
  ext l c
  apply Functor.hext
  · intro j
    apply into_ext
    change (c.obj j).bits ∩ live X Set.univ = _
    erw [live_top,Set.inter_univ]
    rfl
  · intro i j f
    apply slice_hext
    case h => rfl
    all_goals
      apply into_ext
      change (c.obj _).bits ∩ live X Set.univ = _
      erw [live_top,Set.inter_univ]
      rfl

lemma prism_over (π : C ⥤ Into X) {R S : C ⥤ C} (α : R ⟶ S)
    (hR : ∀ P, (π.obj (R.obj P)).bits = (π.obj P).bits)
    (hS : ∀ P, (π.obj (S.obj P)).bits = (π.obj P).bits)
    (kR : ∀ {P Q} (f : P ⟶ Q), (π.map (R.map f)).keep = (π.map f).keep)
    (kS : ∀ {P Q} (f : P ⟶ Q), (π.map (S.map f)).keep = (π.map f).keep)
    (kα : ∀ P, (π.map (α.app P)).keep = Set.univ) :
    prism α ≫ nerveMap π = fst _ _ ≫ nerveMap π := by
  ext l c
  let v := (stdSimplex.asOrderHom c.2).monotone.functor ⋙ ComposableArrows.mk₁ α
  have hv (j) : π.obj ((v.obj j).obj (c.1.obj j)) = π.obj (c.1.obj j) := by
    apply into_ext
    dsimp only [v,Functor.comp_obj]
    generalize (stdSimplex.asOrderHom c.2).monotone.functor.obj j = t
    fin_cases t
    · exact hR _
    · exact hS _
  apply Functor.hext hv
  intro i j f
  apply slice_hext _ (hv i) (hv j)
  change (π.map ((v.obj i).map (c.1.map f) ≫ (v.map f).app (c.1.obj j))).keep = (π.map (c.1.map f)).keep
  erw [π.map_comp]
  change (π.map ((v.obj i).map (c.1.map f))).keep ∩ (π.map ((v.map f).app (c.1.obj j))).keep = (π.map (c.1.map f)).keep
  suffices ∀ (b d : Fin 2) (g : b ⟶ d),
      (π.map (((ComposableArrows.mk₁ α).obj b).map (c.1.map f))).keep ∩
      (π.map (((ComposableArrows.mk₁ α).map g).app (c.1.obj j))).keep = (π.map (c.1.map f)).keep from
    this _ _ ((stdSimplex.asOrderHom c.2).monotone.functor.map f)
  intro b d g
  have := leOfHom g
  fin_cases b <;> fin_cases d
  · change (π.map (R.map (c.1.map f))).keep ∩ (π.map (𝟙 _)).keep = _
    erw [π.map_id,kR]
    exact Set.inter_univ _
  · change (π.map (R.map _)).keep ∩ (π.map (α.app _)).keep = _
    erw [kR,kα,Set.inter_univ]
  · contradiction
  · change (π.map (S.map (c.1.map f))).keep ∩ (π.map (𝟙 _)).keep = _
    erw [π.map_id,kS]
    exact Set.inter_univ _

lemma normalize_bits (P : Pair X a) :
    (result X a ((normalize X a).obj P)).bits = (result X a P).bits := by
  change P.outer.bits ∩ live X P.inner.bits ∩ live X P.inner.bits = _
  rw [Set.inter_assoc,Set.inter_self]
  rfl

lemma restore_over :
    prism (restore X a) ≫ nerveMap (flatten X a) = fst _ _ ≫ nerveMap (flatten X a) :=
  prism_over _ (flatten X a) _ (normalize_bits X a) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

lemma restrict_over :
    prism (Regroup.restrict X a) ≫ nerveMap (flatten X a) = fst _ _ ≫ nerveMap (flatten X a) :=
  prism_over _ (flatten X a) _ (fun P => by
    change (result X a P).bits ∩ live X Set.univ = _
    erw [live_top,Set.inter_univ]; rfl) (normalize_bits X a)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Flattening the two-stage operation preserves the colimit test on
mapping spaces, including the empty product. -/
theorem flatten_test {E : SSet.{u}} [E.Quasicategory]
    (p : nerve (Into ((reindex a).obj X)) ⟶ E) :
    RestrictionTest (nerveMap (flatten X a)) p :=
  restrict_deformation _ _ (split_flat X a) (nerveMap (normalize X a))
    (prism (Regroup.restrict X a)) (prism (restore X a))
    (prism_end _) (prism_start _) (.inl ⟨prism_start _,prism_end _⟩)
    (restrict_over X a) (restore_over X a) p

theorem flatten_colimit {E : SSet.{u}} [E.Quasicategory]
    (p : nerve (Listing m) ⟶ E)
    (c : Vertex (Mot.cocones (nerveMap (source ((reindex a).obj X)) ≫ p)))
    (hc : IsColimit _ c) :
    ∃ d : Vertex (Mot.cocones (nerveMap (flatten X a) ≫
        nerveMap (source ((reindex a).obj X)) ≫ p)),
      d.val.1 = c.val.1 ∧ Mot.legs _ d = nerveMap (flatten X a) ≫ Mot.legs _ c ∧
        IsColimit _ d :=
  restrictColimit _ _ (flatten_test X a _) c hc

variable (T₀ : Into X)

lemma fiber_push : nerveMap (includeFiber X a T₀) ≫ nerveMap (push X a T₀) = 𝟙 _ := by
  ext l c
  have h (i) : (push X a T₀).obj ((includeFiber X a T₀).obj (c.obj i)) = c.obj i :=
    into_ext _ (Set.inter_univ _)
  apply Functor.hext h
  intro i j f
  apply slice_hext _ (h i) (h j)
  rfl

lemma push_over :
    prism (pushUnit X a T₀) ≫ nerveMap (push X a T₀) = fst _ _ ≫ nerveMap (push X a T₀) :=
  prism_over _ (push X a T₀) _ (fun _ => rfl) (fun _ => Set.inter_univ _)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem push_test {E : SSet.{u}} [E.Quasicategory]
    (p : nerve (Into (groups a)) ⟶ E) : RestrictionTest (nerveMap (push X a T₀)) p :=
  restrict_deformation _ _ (fiber_push X a T₀) (𝟙 _) (fst _ _) (prism (pushUnit X a T₀))
    (ι₁_fst _) (prism_start _) (.inr ⟨ι₀_fst _,prism_end _⟩)
    rfl (push_over X a T₀) p

lemma pushed_leg (P : Above X a T₀) :
    (firstStage X a).app P.left ≫ (reindex a).map ((source X).map P.hom) =
      (legs (groups a)).app ((push X a T₀).obj P) := by
  change quotient (groups a) P.left.inner.bits ≫ (reindex a).map (cut n P.hom.keep) =
    quotient (groups a) (P.left.inner.bits ∩ P.hom.keep)
  erw [quotient_comp]
  change quotient (groups a) ((cut n P.hom.keep).run P.left.inner.bits) = _
  rw [cut_run,Set.inter_comm]

theorem push_colimit {E : SSet.{u}} [E.Quasicategory]
    (p : nerve (Listing m) ⟶ E)
    (c : Vertex (Mot.cocones (nerveMap (source (groups a)) ≫ p)))
    (hc : IsColimit _ c) :
    ∃ d : Vertex (Mot.cocones (nerveMap (push X a T₀) ≫
        nerveMap (source (groups a)) ≫ p)),
      d.val.1 = c.val.1 ∧ Mot.legs _ d = nerveMap (push X a T₀) ≫ Mot.legs _ c ∧
        IsColimit _ d :=
  restrictColimit _ _ (push_test X a T₀ _) c hc

open MonoidalClosed MappingUniversal Transport Pointwise

def arrowFamily (α : F ⟶ G) : nerve C ⟶ Mapping Δ[1] (nerve D) :=
  curry ((β_ _ _).hom ≫ prism α)

lemma family_source (α : F ⟶ G) :
    arrowFamily α ≫ evalAt _ 1 0 = nerveMap F := by
  rw [← end_uncurry,arrowFamily,uncurry_curry]
  exact prism_start α

lemma family_target (α : F ⟶ G) :
    arrowFamily α ≫ evalAt _ 1 1 = nerveMap G := by
  rw [← end_uncurry,arrowFamily,uncurry_curry]
  exact prism_end α

lemma family_const (Z : D) (α : F ⟶ (Functor.const C).obj Z) :
    arrowFamily α ≫ evalAt _ 1 1 = SSet.const (nerveEquiv.symm Z) := by
  rw [family_target]
  ext l c
  apply Functor.hext
  · intro; rfl
  · intros; rfl

section Comma
variable {r : ℕ} (Y : Listing (⟨r⟩ : PointedArity.{u+2}))

def basicSource : nerve (Into Y) ⟶ (Basic r : SSet) :=
  Subcomplex.lift (nerveMap (source Y)) (B := Basic r) (by
    rintro l _ ⟨c,rfl⟩ t
    exact .inr (.inr (ComposableArrows.ext₀ rfl)))

def atomComma :
    nerve (Into Y) ⟶ elements (Basic r).ι (nerveEquiv.symm Y) :=
  pack (basicSource Y) (arrowFamily (legs Y)) (family_source _)
    (by erw [Comparison.tgt,family_const])

lemma atom_objects :
    atomComma Y ≫ objects (Basic r).ι (nerveEquiv.symm Y) ≫ (Basic r).ι =
      nerveMap (source Y) := rfl

lemma atom_arrows :
    atomComma Y ≫ arrows (Basic r).ι (nerveEquiv.symm Y) = arrowFamily (legs Y) := rfl

variable {E : SSet.{u+1}} [E.Quasicategory]
def AtomColimit (p : K r ⟶ E) : Prop :=
  ∃ c : Vertex (Mot.cocones (nerveMap (source Y) ≫ p)),
    c.val.1 = p.app (op ⦋0⦌) (nerveEquiv.symm Y) ∧
    Mot.legs _ c = arrowFamily (legs Y) ≫ act p ∧ IsColimit _ c

theorem on_atoms (p : K r ⟶ E) (hp : PointwiseExtension (Basic r).ι p)
    (h : RestrictionTest (atomComma Y)
      ((objects (Basic r).ι (nerveEquiv.symm Y) ≫ (Basic r).ι) ≫ p)) :
    AtomColimit Y p := by
  obtain ⟨c,hx,hl,hc⟩ := hp (nerveEquiv.symm Y)
  obtain ⟨d,dx,dl,hd⟩ := restrictColimit _ _ h c hc
  exact ⟨d,dx.trans hx,dl.trans (congrArg (atomComma Y ≫ ·) hl),hd⟩

open GeoVolumeTwo.MotMappingExistence GeoVolumeTwo.MotMappingPointwise
open GeoVolumeTwo.MotMappingPointwise.Family Pointwise.Comparison
open GeoVolumeTwo.Mot.ReductionCompletion

/-- The restriction test also detects colimiting cocones. Compare a
composite triangle downstairs with the restriction of one upstairs. -/
theorem detect_colimit {E : SSet.{u}} [E.Quasicategory]
    (r : B ⟶ A) (f : A ⟶ E) (test : RestrictionTest r f)
    (c : Vertex (Mot.cocones f)) (d : Vertex (Mot.cocones (r ≫ f)))
    (tip : apex (r ≫ f) d = apex f c) (leg : Mot.legs _ d = r ≫ Mot.legs _ c)
    (hd : IsColimit _ d) : IsColimit _ c := by
  let q := (MonoidalClosed.pre r).app E
  have e : d.val.2 = (act q).app _ c.val.2 := by
    rw [← legsName _ d,leg,turnPre,← namedPost,legsName]
  refine (isColimit_iff f c).mpr fun y => ?_
  obtain ⟨g,t,h₂,h₀,h₁⟩ := compositeCocone f c y
  have h := (isColimit_iff _ d).mp hd y
  rw [tip,e,← namedPre r f,← preDiagApp r y] at h
  obtain ⟨_,s,hs,s₂,s₀,s₁⟩ := h
  have := mappingKan (apex f c) y
  have := mappingKan (Named f) ((diagonal A E).app _ y)
  have := mappingKan (q.app _ (Named f)) (q.app _ ((diagonal A E).app _ y))
  refine ⟨g,t,cancelWeak (test y) ?_,h₂,h₀,h₁⟩
  refine comparisonWeak hs s (t ≫ (ihom Δ[2]).map q) s₁ ?_ ?_ ?_
  · rw [postFace,h₁,Category.assoc,Category.assoc g,onMaps_eq]
  · rw [postFace,h₂,const_comp,s₂]
  · rw [postFace,h₀,s₀,Category.assoc,act,act,← Functor.map_comp,preDiag]

theorem of_atoms (p : K r ⟶ E)
    (test : ∀ Z : Listing (⟨r⟩ : PointedArity.{u+2}), RestrictionTest (atomComma Z)
      ((objects (Basic r).ι (nerveEquiv.symm Z) ≫ (Basic r).ι) ≫ p))
    (hp : ∀ Z : Listing (⟨r⟩ : PointedArity.{u+2}), AtomColimit Z p) :
    PointwiseExtension (Basic r).ι p := by
  intro x
  obtain ⟨Z,rfl⟩ := nerveEquiv.symm.surjective x
  let v : Vertex (K r) := nerveEquiv.symm Z
  let j := (Basic r).ι
  have w := endsOf (𝟙 (elements j v))
  rw [Category.id_comp,Category.id_comp,comp_const] at w
  obtain ⟨c,hx,hl⟩ := realizeCocone ((objects j v ≫ j) ≫ p) (p.app _ v)
    (arrows j v ≫ act p) (by rw [src,ev]; exact congrArg (· ≫ p) w.1)
    (by rw [tgt,ev,← const_comp v p]; exact congrArg (· ≫ p) w.2)
  obtain ⟨d,dx,dl,hd⟩ := hp Z
  refine ⟨c,hx,hl,detect_colimit _ _ (test Z) c d (dx.trans hx.symm) ?_ hd⟩
  rw [hl]
  exact dl

end Comma
end GeoVolumeTwo.Mot.Based.Blocks.Regroup
namespace GeoVolumeTwo.Mot.Based.Blocks.Regroup
open MonoidalClosed GeoVolumeTwo.MotMappingCore
variable {C D : Type u} [Category.{0} C] [Category.{0} D] {T : SSet.{u}}

def vAt {l : SimplexCategoryᵒᵖ} (t : T.obj l) (i : Fin (l.unop.len+1)) : Vertex T :=
  T.map (SimplexCategory.const ⦋0⦌ l.unop i).op t

def interval {l : SimplexCategoryᵒᵖ} {i j : Fin (l.unop.len+1)} (f : i ⟶ j) : ⦋1⦌ ⟶ l.unop :=
  SimplexCategory.Hom.mk ⟨fun k => if k = 0 then i else j, by
    intro a b h; have := leOfHom f; dsimp; split_ifs <;> omega⟩

def eAt {l : SimplexCategoryᵒᵖ} (t : T.obj l) {i j : Fin (l.unop.len+1)} (f : i ⟶ j) :
    Edge (vAt (T := T) t i) (vAt t j) :=
  Edge.mk (T.map (interval (l := l) f).op t)
    (by rw [SimplicialObject.δ,← Functor.map_comp_apply]; unfold vAt; congr 2; apply congrArg; apply Quiver.Hom.unop_inj; ext z; fin_cases z; rfl)
    (by rw [SimplicialObject.δ,← Functor.map_comp_apply]; rfl)

def node (p : T ⟶ nerve C) (x : Vertex T) := nerveEquiv (p.app (op ⦋0⦌) x)
def edgeHom (p : T ⟶ nerve C) {x y : Vertex T} (e : Edge x y) : node p x ⟶ node p y :=
  nerve.homEquiv (e.map p)

lemma node_at (p : T ⟶ nerve C) {l : SimplexCategoryᵒᵖ} (t : T.obj l)
    (i : Fin (l.unop.len+1)) : node p (vAt t i) = (p.app l t).obj i :=
  congrArg nerveEquiv (NatTrans.naturality_apply p (SimplexCategory.const ⦋0⦌ l.unop i).op t)

lemma edge_at (p : T ⟶ nerve C) {l : SimplexCategoryᵒᵖ} (t : T.obj l)
    {i j : Fin (l.unop.len+1)} (f : i ⟶ j) :
    edgeHom p (eAt t f) = eqToHom (node_at p t i) ≫ (p.app l t).map f ≫
      eqToHom (node_at p t j).symm := by
  apply nerve.homEquiv.symm.injective
  rw [edgeHom,Equiv.symm_apply_apply]
  apply Edge.ext
  change p.app _ (T.map (interval (l := l) f).op t) = ComposableArrows.mk₁ _
  erw [NatTrans.naturality_apply p,ComposableArrows.mk₁_eqToHom_comp,
    ComposableArrows.mk₁_comp_eqToHom]
  refine ComposableArrows.ext₁ rfl rfl ?_
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  rfl

lemma nerve_ext {p q : T ⟶ nerve C} (h : ∀ x, node p x = node q x)
    (k : ∀ {x y : Vertex T} (e : Edge x y), HEq (edgeHom p e) (edgeHom q e)) : p = q := by
  ext l t
  refine Functor.hext (fun i => (node_at p t i).symm.trans ((h _).trans (node_at q t i))) ?_
  intro i j f
  have e := k (eAt t f)
  rw [edge_at,edge_at] at e
  simp only [eqToHom_comp_heq_iff,heq_eqToHom_comp_iff,comp_eqToHom_heq_iff,heq_comp_eqToHom_iff] at e
  exact e

def prodEdge {U : SSet.{u}} {x y : Vertex T} {z w : Vertex U} (e : Edge x y) (d : Edge z w) :
    Edge (X := T ⊗ U) (x,z) (y,w) :=
  Edge.mk (e.edge,d.edge) (Prod.ext e.src_eq d.src_eq) (Prod.ext e.tgt_eq d.tgt_eq)

def unitEdge : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.const 1 0 _) (stdSimplex.const 1 1 _) :=
  Edge.mk (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    (by apply stdSimplex.ext; intro i; fin_cases i; rfl)
    (by apply stdSimplex.ext; intro i; fin_cases i; rfl)

def vert (H : Δ[1] ⊗ T ⟶ nerve C) (x : Vertex T) :=
  edgeHom H (prodEdge unitEdge (Edge.id x))

lemma square (H : Δ[1] ⊗ T ⟶ nerve C) {x y : Vertex T} (e : Edge x y) :
    edgeHom (MappingCore.atEnd 0 T ≫ H) e ≫ vert H y = edgeHom H (prodEdge unitEdge e) ∧
    vert H x ≫ edgeHom (MappingCore.atEnd 1 T ≫ H) e = edgeHom H (prodEdge unitEdge e) := by
  have a := Edge.CompStruct.idComp (unitEdge.{u})
  have b := Edge.CompStruct.compId e
  have c := Edge.CompStruct.compId (unitEdge.{u})
  have d := Edge.CompStruct.idComp e
  have l : Edge.CompStruct (prodEdge (Edge.id _) e) (prodEdge unitEdge (Edge.id y))
      (prodEdge unitEdge e) :=
    ⟨(a.simplex,b.simplex),Prod.ext a.d₂ b.d₂,Prod.ext a.d₀ b.d₀,Prod.ext a.d₁ b.d₁⟩
  have r : Edge.CompStruct (prodEdge unitEdge (Edge.id x)) (prodEdge (Edge.id _) e)
      (prodEdge unitEdge e) :=
    ⟨(c.simplex,d.simplex),Prod.ext c.d₂ d.d₂,Prod.ext c.d₀ d.d₀,Prod.ext c.d₁ d.d₁⟩
  exact ⟨nerve.homEquiv_comp (l.map H),nerve.homEquiv_comp (r.map H)⟩

structure Cells (p q : T ⟶ nerve C) where
  app : ∀ x, node p x ⟶ node q x
  nat : ∀ {x y} (e : Edge x y), edgeHom p e ≫ app y = app x ≫ edgeHom q e

def rawCells {p q : T ⟶ nerve C} (H : Δ[1] ⊗ T ⟶ nerve C)
    (s : MappingCore.atEnd 0 T ≫ H = p) (t : MappingCore.atEnd 1 T ≫ H = q) : Cells p q := by
  subst p q
  exact ⟨vert H,fun e => (square H e).1.trans (square H e).2.symm⟩

def cells {p q : T ⟶ nerve C} (H : T ⟶ Mapping Δ[1] (nerve C))
    (s : H ≫ evalAt _ 1 0 = p) (t : H ≫ evalAt _ 1 1 = q) : Cells p q :=
  rawCells (uncurry H) ((end_uncurry _ _).trans s) ((end_uncurry _ _).trans t)

def line (H : T ⟶ Mapping Δ[1] (nerve C)) (x : Vertex T) : ComposableArrows C 1 :=
  (uncurry H).app (op ⦋1⦌) (unitEdge.edge,(Edge.id x).edge)

lemma edge_raw (p : T ⟶ nerve C) {x y : Vertex T} (e : Edge x y) :
    ComposableArrows.mk₁ (edgeHom p e) = p.app _ e.edge :=
  (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)

lemma cells_line {p q : T ⟶ nerve C} (H : T ⟶ Mapping Δ[1] (nerve C))
    (s : H ≫ evalAt _ 1 0 = p) (t : H ≫ evalAt _ 1 1 = q) (x : Vertex T) :
    ComposableArrows.mk₁ ((cells H s t).app x) = line H x := by
  suffices ∀ (f g : T ⟶ nerve C) (a : MappingCore.atEnd 0 T ≫ uncurry H = f)
      (b : MappingCore.atEnd 1 T ≫ uncurry H = g),
      ComposableArrows.mk₁ ((rawCells _ a b).app x) = line H x from this _ _ _ _
  rintro _ _ rfl rfl
  exact edge_raw (uncurry H) (prodEdge unitEdge (Edge.id x))

lemma mk_inj {x y : C} {f g : x ⟶ y} (e : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) :
    f = g := by
  have h : nerve.edgeMk f = nerve.edgeMk g := Edge.ext e
  exact (nerve.homEquiv_edgeMk f).symm.trans
    ((congrArg nerve.homEquiv h).trans (nerve.homEquiv_edgeMk g))

lemma mk_heq {x y x' y' : C} {f : x ⟶ y} {g : x' ⟶ y'}
    (e : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : HEq f g := by
  have h : x = x' := congrArg ComposableArrows.left e
  have k : y = y' := congrArg ComposableArrows.right e
  subst x' y'
  exact heq_of_eq (mk_inj e)

lemma mixed {p q : T ⟶ nerve C} (H : Δ[1] ⊗ T ⟶ nerve C)
    (s : MappingCore.atEnd 0 T ≫ H = p) (t : MappingCore.atEnd 1 T ≫ H = q)
    {x y : Vertex T} (e : Edge x y) :
    ComposableArrows.mk₁ (edgeHom p e ≫ (rawCells H s t).app y) =
      H.app _ (unitEdge.edge,e.edge) := by
  subst p q
  exact (congrArg ComposableArrows.mk₁ (square H e).1).trans (edge_raw H _)

lemma path_ext {p q : T ⟶ nerve C} {H G : T ⟶ Mapping Δ[1] (nerve C)}
    (s : H ≫ evalAt _ 1 0 = p) (t : H ≫ evalAt _ 1 1 = q)
    (a : G ≫ evalAt _ 1 0 = p) (b : G ≫ evalAt _ 1 1 = q)
    (eq : ∀ x, line H x = line G x) : H = G := by
  have u : MappingCore.atEnd 0 T ≫ uncurry H = MappingCore.atEnd 0 T ≫ uncurry G := by
    rw [end_uncurry,end_uncurry,s,a]
  have v : MappingCore.atEnd 1 T ≫ uncurry H = MappingCore.atEnd 1 T ≫ uncurry G := by
    rw [end_uncurry,end_uncurry,t,b]
  apply uncurry_injective
  apply nerve_ext
  · rintro ⟨i,x⟩
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · exact congrArg (fun k => node k x) u
    · exact congrArg (fun k => node k x) v
  · intro x y e
    apply mk_heq
    rw [edge_raw,edge_raw]
    obtain ⟨i,z⟩ := e.edge
    have tri : i = stdSimplex.const 1 0 _ ∨ i = stdSimplex.const 1 1 _ ∨ i = unitEdge.edge := by
      by_cases h₁ : stdSimplex.asOrderHom i 1 = 0
      · left; apply stdSimplex.ext; intro j; change stdSimplex.asOrderHom i j = 0
        exact le_antisymm (((stdSimplex.asOrderHom i).monotone (Fin.le_last j)).trans_eq h₁) (Fin.zero_le _)
      right
      by_cases h₀ : stdSimplex.asOrderHom i 0 = 1
      · left; apply stdSimplex.ext; intro j; change stdSimplex.asOrderHom i j = 1
        exact le_antisymm (Fin.le_last _) (h₀ ▸ (stdSimplex.asOrderHom i).monotone (Fin.zero_le j))
      right
      apply stdSimplex.ext; intro j; change stdSimplex.asOrderHom i j = j
      rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) j with rfl|rfl
      · exact (show ∀ k : Fin 2, k ≠ 1 → k = 0 by decide) _ h₀
      · exact (show ∀ k : Fin 2, k ≠ 0 → k = 1 by decide) _ h₁
    rcases tri with rfl|rfl|rfl
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app u _) z
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app v _) z
    · have w (x) : (cells H s t).app x = (cells G a b).app x :=
        mk_inj ((cells_line H s t x).trans ((eq x).trans (cells_line G a b x).symm))
      exact (mixed (uncurry H) ((end_uncurry _ _).trans s) ((end_uncurry _ _).trans t)
        (Edge.mk' z)).symm.trans ((congrArg (fun k => ComposableArrows.mk₁ (edgeHom p (Edge.mk' z) ≫ k))
          (w _)).trans (mixed (uncurry G) _ _ (Edge.mk' z)))

def Cells.chain {p q : T ⟶ nerve C} (α : Cells p q) {l : SimplexCategoryᵒᵖ} (t : T.obj l) :
    (show ComposableArrows C l.unop.len from p.app _ t) ⟶
    (show ComposableArrows C l.unop.len from q.app _ t) where
  app i := eqToHom (node_at p t i).symm ≫ α.app (vAt t i) ≫ eqToHom (node_at q t i)
  naturality i j f := by
    have h := α.nat (eAt t f)
    rw [edge_at,edge_at] at h
    have w := congrArg (fun k => eqToHom (node_at p t i).symm ≫ k ≫ eqToHom (node_at q t j)) h
    simpa only [Category.assoc,eqToHom_trans_assoc,eqToHom_trans,eqToHom_refl,Category.id_comp,
      Category.comp_id] using w

lemma Cells.chain_raw {p q : T ⟶ nerve C} (α : Cells p q) {l : SimplexCategoryᵒᵖ}
    (t : T.obj l) (i : Fin (l.unop.len+1)) :
    ComposableArrows.mk₁ ((α.chain t).app i) = ComposableArrows.mk₁ (α.app (vAt t i)) := by
  change ComposableArrows.mk₁ (eqToHom _ ≫ _ ≫ eqToHom _) = _
  erw [ComposableArrows.mk₁_eqToHom_comp,ComposableArrows.mk₁_comp_eqToHom]

lemma vAt_map {l k : SimplexCategoryᵒᵖ} (f : l ⟶ k) (t : T.obj l)
    (i : Fin (k.unop.len+1)) : vAt (T.map f t) i = vAt t (f.unop i) := by
  unfold vAt
  rw [← Functor.map_comp_apply]
  rfl

lemma vAt_zero (t : Vertex T) (i : Fin 1) : vAt t i = t := by
  unfold vAt
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ i).op (𝟙 _),
    CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]

lemma line_pre {U : SSet.{u}} (f : U ⟶ T) (H : T ⟶ Mapping Δ[1] (nerve C))
    (x : Vertex U) : line (f ≫ H) x = line H (f.app _ x) := by
  unfold line
  rw [uncurry_natural_left]
  change (uncurry H).app _ (unitEdge.edge,f.app _ (U.σ 0 x)) = _
  rw [SimplicialObject.σ,NatTrans.naturality_apply]
  rfl

lemma family_line {F G : C ⥤ D} (α : F ⟶ G) (x : Vertex (nerve C)) :
    line (arrowFamily α) x = ComposableArrows.mk₁ (α.app (nerveEquiv x)) := by
  obtain ⟨z,rfl⟩ := nerveEquiv.symm.surjective x
  unfold line arrowFamily
  rw [uncurry_curry]
  refine ComposableArrows.ext₁ rfl rfl ?_
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  change F.map (𝟙 z) ≫ α.app z = α.app z
  rw [CategoryTheory.Functor.map_id,Category.id_comp]

lemma line_post (H : T ⟶ Mapping Δ[1] (nerve C)) (F : C ⥤ D) (x : Vertex T) :
    line (H ≫ (ihom Δ[1]).map (nerveMap F)) x =
      (nerveMap F).app (op ⦋1⦌) (line H x) := by
  unfold line
  rw [uncurry_natural_right]
  rfl

end GeoVolumeTwo.Mot.Based.Blocks.Regroup
namespace GeoVolumeTwo.Mot.Based.Blocks.Regroup
open MonoidalClosed
open GeoVolumeTwo.MotYonedaFree GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingExistence
open GeoVolumeTwo.MotMappingPointwise GeoVolumeTwo.Mot.ReductionCompletion
open GeoVolumeTwo.MotMappingCopowers hiding turn
open Transport MappingUniversal Pointwise Pointwise.Comparison Family Contraction
variable {J B C : SSet.{u}}
open Border

/-- The evaluation of a cone at its initial vertex is inverse, on
mapping spaces, to composition with the cone. -/
lemma counit_weak [B.Quasicategory] [C.Quasicategory]
    (l : B ⟶ C) (r : C ⟶ B) (lr : l ≫ r = 𝟙 _)
    (h : C ⟶ Arr C) (hs : h ≫ src C = r ≫ l) (ht : h ≫ tgt C = 𝟙 _)
    (b : Vertex B) (c : Vertex C)
    (hb : h.app _ (l.app _ b) = frozen Δ[1] (l.app _ b))
    (hc : (act r).app _ (h.app _ c) = frozen Δ[1] (r.app _ c))
    (g : mappingSpace b (r.app _ c) ⟶ mappingSpace (l.app _ b) c)
    (z : mappingSpace b (r.app _ c) ⟶ Tri C)
    (z₀ : z ≫ edgeRestriction C 0 = SSet.const (h.app _ c))
    (z₂ : z ≫ edgeRestriction C 2 = forgetEndpoints _ _ ≫ act l)
    (z₁ : z ≫ edgeRestriction C 1 = g ≫ forgetEndpoints _ _) : WeakEquivalence g := by
  have := mappingKan b (r.app _ c)
  have := mappingKan (l.app _ b) c
  let p := forgetEndpoints (l.app _ b) c
  let q := forgetEndpoints b (r.app _ c)
  have ps : p ≫ src C = SSet.const (l.app _ b) := (mem (𝟙 _)).1
  have pt : p ≫ tgt C = SSet.const c := (mem (𝟙 _)).2
  have qt : q ≫ tgt B = SSet.const (r.app _ c) := (mem (𝟙 _)).2
  have e : r.app _ (l.app _ b) = b := ConcreteCategory.congr_hom (NatTrans.congr_app lr _) b
  let v := restrictTo (p ≫ act r) (x := b) (y := r.app _ c)
    (by rw [src,ev,ps,const_comp,e]) (by rw [tgt,ev,pt,const_comp])
  refine isoOfInverse g v ?_ ?_
  · refine sameComposite (z ≫ (ihom Δ[2]).map r) (deg 1 q) ?_ (degId 1 q 1 (.inl rfl)) ?_ ?_
    · rw [postFace,z₁,Category.assoc,Category.assoc]; rfl
    · rw [postFace,z₂,actComp,lr,act,CategoryTheory.Functor.map_id,Category.comp_id,
        degId 1 q 2 (.inr rfl)]
    · rw [postFace,z₀,const_comp,hc,deg1 q _ qt]
  · let w := p ≫ act h
    have L : Square.tri w 1 ≫ edgeRestriction C 2 = v ≫ q ≫ act l := by
      unfold w
      rw [Square.left,actComp,hs,← actComp]
      rfl
    have R : Square.tri w 0 ≫ edgeRestriction C 0 = p := by
      unfold w
      rw [Square.right,actComp,ht,act,CategoryTheory.Functor.map_id,Category.comp_id]
    have D : Square.tri w 0 ≫ edgeRestriction C 2 = SSet.const (frozen Δ[1] (l.app _ b)) := by
      unfold w
      rw [Square.bottom,src,ev,ps,const_comp,hb]
    have U : Square.tri w 1 ≫ edgeRestriction C 0 = SSet.const (h.app _ c) := by
      unfold w
      rw [Square.top,tgt,ev,pt,const_comp]
    let d := restrictTo (Square.tri w 0 ≫ edgeRestriction C 1) (x := l.app _ b) (y := c)
      (by rw [(faceEnds _).1,D,const_comp]; exact congrArg SSet.const (Elements.frozenSrc _))
      (by rw [(faceEnds _).2.1,R,pt])
    refine .trans _ d _ (sameComposite (v ≫ z) (Square.tri w 1) ?_ (Square.seam w).symm ?_ ?_)
      (sameComposite (Square.tri w 0) (deg 0 p) rfl (degId 0 p 1 (.inr rfl)) ?_ ?_)
    · rw [Category.assoc,z₁,Category.assoc]
    · rw [Category.assoc,z₂,L]
    · rw [Category.assoc,z₀,comp_const,U]
    · rw [D,deg0 p _ ps]
    · rw [R,degId 0 p 0 (.inl rfl)]

lemma cone_named (f : J ⟶ C) (d : Vertex (cones f)) :
    Named (turn (coneLegs f d)) = d.val.2 := by
  change Named (turn (turn (unname d.val.2))) = _
  rw [turnTwice,namedUnname]

lemma makeCone (f : J ⟶ C) (x : Vertex C) (e : J ⟶ Arr C)
    (s : e ≫ src C = SSet.const x) (t : e ≫ tgt C = f) :
    ∃ d : Vertex (cones f), d.val.1 = x ∧ coneLegs _ d = e := by
  let d : Vertex (cones f) := ⟨(x,Named (turn e)),by
    apply Prod.ext
    · change (diagonal J C).app _ x = (evalAt _ 1 0).app _ (Named (turn e))
      rw [turnEndpoint,show e ≫ evalAt _ 1 0 = _ from s,diagonalNamed]
    · change (fixedDiagram f).app _ x = (evalAt _ 1 1).app _ (Named (turn e))
      rw [turnEndpoint,show e ≫ evalAt _ 1 1 = _ from t]; rfl⟩
  refine ⟨d,rfl,?_⟩
  change turn (unname (Named (turn e))) = e
  rw [unnameNamed,turnTwice]

theorem limit_initial [C.Quasicategory] (j : Vertex J) (η : J ⟶ Arr J)
    (s : η ≫ src J = SSet.const j) (t : η ≫ tgt J = 𝟙 J)
    (f : J ⟶ C) (hj : (η ≫ act f).app _ j = frozen Δ[1] (f.app _ j))
    (d : Vertex (cones f)) (dx : d.val.1 = f.app _ j) (dl : coneLegs _ d = η ≫ act f) :
    IsLimit f d := by
  have w : (induced C η).app _ (Named f) = d.val.2 := by
    rw [inducedAt,← dl,cone_named]
  have u : induced C η ≫ src _ = Diagram.evaluate C j ≫ diagonal J C := by
    rw [src,inducedEnd,show η ≫ evalAt J 1 0 = _ from s,preConst]
  have v : induced C η ≫ tgt _ = 𝟙 _ := by
    rw [tgt,inducedEnd,show η ≫ evalAt J 1 1 = _ from t,pre_id]; rfl
  apply (isLimit_iff _ d).mpr
  intro x
  obtain ⟨a,_⟩ := barIncl 1 d x
  obtain ⟨z,l,r⟩ := Comparison.compose _ _ a.symm
  let p := forgetEndpoints x d.val.1
  have srcp : p ≫ src C = SSet.const x := (mem (𝟙 _)).1
  have left : (z ≫ edgeRestriction _ 1) ≫ src _ = SSet.const ((diagonal J C).app _ x) := by
    rw [(faceEnds z).1,l,src,ev]
    change (p ≫ src C) ≫ _ = _
    rw [srcp,const_comp]; rfl
  have right : (z ≫ edgeRestriction _ 1) ≫ tgt _ = SSet.const (Named f) := by
    rw [(faceEnds z).2.1,r,(barEnds d _).2,const_comp]; rfl
  refine ⟨restrictTo _ left right,z,?_,r,l,rfl⟩
  suffices ∀ (b : Vertex C), b = f.app _ j →
      ∀ (g : mappingSpace x b ⟶ mappingSpace ((diagonal J C).app _ x) (Named f))
        (y : mappingSpace x b ⟶ Tri (Mapping J C)),
        y ≫ edgeRestriction _ 0 = SSet.const d.val.2 →
        y ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ≫ act (diagonal J C) →
        y ≫ edgeRestriction _ 1 = g ≫ forgetEndpoints _ _ → WeakEquivalence g from
    this _ dx _ z r l rfl
  intro b e
  rw [e,← evalNamed j f,← w]
  exact counit_weak _ _ (diagEval C j) (induced C η) u v x (Named f)
    (inducedConstant η x) (evalComponent η j f hj)

abbrev outOf (i : J ⟶ B) (x : Vertex B) := paths (SSet.const (X := J) x) i
abbrev destinations (i : J ⟶ B) (x : Vertex B) : outOf i x ⟶ J := first _ _
abbrev outgoing (i : J ⟶ B) (x : Vertex B) : outOf i x ⟶ Arr B := second _ _

lemma inside (i : J ⟶ B) [Mono i] (hi : FullOnVertices i)
    (b : Vertex J) :
    let x := i.app _ b
    ∃ a : outOf i x ⟶ Arr J, a ≫ act i = outgoing i x ∧
      a ≫ src J = SSet.const b ∧ a ≫ tgt J = destinations i x := by
  let x := i.app _ b
  let K := outOf i x
  let e := outgoing i x
  have l : e ≫ evalAt B 1 0 = SSet.const x := (endsOf (𝟙 K)).1.trans (comp_const _ _)
  have r : e ≫ evalAt B 1 1 = destinations i x ≫ i := (endsOf (𝟙 K)).2
  have cover (z : Vertex (Δ[1] ⊗ K)) : (uncurry e).app _ z ∈ Set.range (i.app _) := by
    obtain ⟨u,v⟩ := z
    obtain ⟨k,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective u
    have p := ConcreteCategory.congr_hom (NatTrans.congr_app (end_uncurry e k) (op ⦋0⦌)) v
    have w : (MappingCore.atEnd k K).app _ v = (stdSimplex.obj₀Equiv.symm k,v) := by
      refine Prod.ext ?_ rfl
      change (SSet.const (X := K) (stdSimplex.const 1 k _)).app _ v = _
      rw [constVertex]
      apply stdSimplex.obj₀Equiv.injective
      rfl
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,w] at p
    rw [p]
    rcases (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) k with rfl|rfl
    · rw [l,constVertex]; exact ⟨b,rfl⟩
    · rw [r]; exact ⟨_,rfl⟩
  obtain ⟨a,w⟩ := hi _ _ cover
  have h : curry a ≫ act i = e := by rw [act,← curry_natural_right,w,curry_uncurry]
  refine ⟨curry a,h,(cancel_mono i).mp ?_,(cancel_mono i).mp ?_⟩
  · rw [src,← ev,h,l,const_comp]
  · rw [tgt,← ev,h,r]

lemma initial_out (i : J ⟶ B) [Mono i] (hi : FullOnVertices i) (b : Vertex J) :
    let x := i.app _ b
    ∃ (k : Vertex (outOf i x)) (η : outOf i x ⟶ Arr (outOf i x)),
      η ≫ src _ = SSet.const k ∧ η ≫ tgt _ = 𝟙 _ ∧
      (destinations i x).app _ k = b ∧
      (η ≫ act (destinations i x)).app _ k = frozen Δ[1] b ∧
      (η ≫ act (destinations i x)) ≫ act i = outgoing i x := by
  let x := i.app _ b
  let K := outOf i x
  let e := outgoing i x
  let p := destinations i x
  let q := SSet.const (X := J) x
  have l : e ≫ src B = SSet.const x := (endsOf (𝟙 K)).1.trans (comp_const _ _)
  obtain ⟨a,ha,sa,ta⟩ := inside i hi b
  obtain ⟨w,w₀,w₁⟩ := Square.glue (deg 0 e) (deg 0 e) rfl
  obtain ⟨η,u,v⟩ := bundle (f := q) (g := i) a w
    (by rw [← Square.left,w₁,deg0 e _ l]; exact (constantArrow a x).symm)
    (by rw [← Square.right,w₀,ha]; exact degId 0 e 0 (.inl rfl))
  have te : (tgt B).app _ (frozen Δ[1] x) = x := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (stillEnd (𝟙 B) 1) (op ⦋0⦌)) x
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,stillVertex] at h
    exact h
  let k : Vertex K := ⟨(b,frozen Δ[1] x),by
    apply Prod.ext
    · change q.app _ b = (src B).app _ (frozen Δ[1] x)
      rw [constVertex,Elements.frozenSrc]
    · exact te.symm⟩
  refine ⟨k,η,?_,?_,rfl,?_,by rw [u,ha]⟩
  · apply over_ext
    · erw [src,← ev,u,sa,const_comp]; rfl
    · erw [src,← ev,v,← Square.bottom,w₀,deg0 e _ l,const_comp]; rfl
  · apply over_ext
    · erw [tgt,← ev,u,ta]; rfl
    · erw [tgt,← ev,v,← Square.top,w₁,degId 0 e 0 (.inl rfl)]; rfl
  · have inj : Mono (act i) := by
      constructor
      intro L f g e
      apply uncurry_injective
      apply (cancel_mono i).mp
      rw [← uncurry_natural_right,← uncurry_natural_right,e]
    apply (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp inj (op ⦋0⦌))
    rw [frozenAct]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (show (η ≫ act p) ≫ act i = e by rw [u,ha]) _) k

def RightAt (i : J ⟶ B) (p : B ⟶ C) (x : Vertex B) :=
  ∃ d : Vertex (cones ((destinations i x ≫ i) ≫ p)), d.val.1 = p.app _ x ∧
    coneLegs _ d = outgoing i x ≫ act p ∧ IsLimit _ d

theorem right_image [C.Quasicategory] (i : J ⟶ B) [Mono i] (hi : FullOnVertices i)
    (p : B ⟶ C) (b : Vertex J) : RightAt i p (i.app _ b) := by
  let x := i.app _ b
  obtain ⟨j,η,s,t,k,l,m⟩ := initial_out i hi b
  let f := (destinations i x ≫ i) ≫ p
  have ef : η ≫ act f = outgoing i x ≫ act p := by
    unfold f
    rw [← actComp,← actComp,m]
  have jx : f.app _ j = p.app _ x := congrArg (fun v => p.app _ (i.app _ v)) k
  obtain ⟨d,dx,dl⟩ := makeCone f (f.app _ j) (η ≫ act f)
    (by rw [src,ev,s,const_comp]) (by rw [tgt,ev,t,Category.id_comp])
  refine ⟨d,dx.trans jx,dl.trans ef,limit_initial j η s t f ?_ d dx dl⟩
  have h : η ≫ act f = (η ≫ act (destinations i x)) ≫ act (i ≫ p) := by
    rw [actComp]; rfl
  rw [h,NatTrans.comp_app,ConcreteCategory.comp_apply,l,frozenAct,jx]
  rfl

lemma small_full (n : ℕ) : FullOnVertices (toBasic.{u} n) := by
  intro T p h
  have incl : Subcomplex.range (p ≫ (Basic n).ι) ≤ smallObjects n := by
    rintro l _ ⟨z,rfl⟩ g
    change (K n).map g ((p.app l z).val) ∈ (star n).obj _
    obtain ⟨y,e⟩ := h (T.map g z)
    rw [NatTrans.naturality_apply] at e
    have k : y.val = (K n).map g ((p.app l z).val) := congrArg Subtype.val e
    rw [← k]
    have hy := y.property (𝟙 _)
    rw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at hy
    exact hy
  exact ⟨Subcomplex.lift _ incl,by ext l z; apply Subtype.ext; rfl⟩

def allInputs (n : ℕ) : Vertex (Basic.{u} n : SSet) :=
  ⟨nerveEquiv.symm (atoms (⟨n⟩ : PointedArity.{u+2})),fun g => by
    rw [Subsingleton.elim g (𝟙 _),CategoryTheory.Functor.map_id]
    exact .inr (.inr rfl)⟩

lemma image_or_all (n : ℕ) (x : Vertex (Basic.{u} n : SSet)) :
    (∃ y, (toBasic n).app _ y = x) ∨ x = allInputs n := by
  have he := x.property (𝟙 _)
  rw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at he
  have incl (h : x.val ∈ (star n).obj _) : ∃ y, (toBasic n).app _ y = x := by
    refine ⟨⟨x.val,?_⟩,Subtype.ext rfl⟩
    intro g
    exact (star n).map g h
  rcases he with h | ⟨i,h⟩ | h
  · exact .inl (incl ⟨none,stdSimplex.const 1 0 _,by rw [h]; rfl⟩)
  · exact .inl (incl ⟨some i,stdSimplex.obj₀Equiv.symm 1,by rw [h]; rfl⟩)
  · exact .inr (Subtype.ext h)

theorem right_iff {C : SSet.{u+1}} [C.Quasicategory] {n : ℕ} (p : (Basic.{u} n : SSet) ⟶ C) :
    RightExtension (toBasic n) p ↔ RightAt (toBasic n) p (allInputs n) := by
  refine ⟨fun h => h _,fun h x => ?_⟩
  rcases image_or_all n x with ⟨b,rfl⟩ | rfl
  · exact right_image _ (small_full n) p b
  · exact h

lemma small_allInputs (n : ℕ) (h : n ≤ 1) :
    ∃ y, (toBasic.{u} n).app _ y = allInputs n := by
  have mem : (allInputs.{u} n).val ∈ (star n).obj _ := by
    interval_cases n
    · have eq : atoms (⟨0⟩ : PointedArity.{u+2}) = nil _ := by
        exact congrArg (Listing.mk 0) (funext fun i => Fin.elim0 i)
      refine ⟨none,stdSimplex.const 1 0 _,?_⟩
      change root 0 = nerveEquiv.symm (atoms (⟨0⟩ : PointedArity.{u+2}))
      rw [eq]; rfl
    · have eq : atoms (⟨1⟩ : PointedArity.{u+2}) = single (inert 1 0) := by
        apply congrArg (Listing.mk 1)
        funext i
        change some i = (if i = (0 : Fin 1) then some 0 else none)
        rw [Subsingleton.elim i 0,ite_eq_left rfl]
      refine ⟨some 0,stdSimplex.obj₀Equiv.symm 1,?_⟩
      change nerveEquiv.symm (single (inert.{u+2} 1 0)) =
        nerveEquiv.symm (atoms (⟨1⟩ : PointedArity.{u+2}))
      rw [eq]
  exact ⟨⟨(allInputs n).val,fun g => (star n).map g mem⟩,Subtype.ext rfl⟩

theorem right_low {C : SSet.{u+1}} [C.Quasicategory] {n : ℕ} (h : n ≤ 1)
    (p : (Basic n : SSet) ⟶ C) : RightExtension (toBasic n) p := by
  obtain ⟨v,e⟩ := small_allInputs.{u} n h
  apply (right_iff p).mpr
  rw [← e]
  exact right_image _ (small_full n) p v

end GeoVolumeTwo.Mot.Based.Blocks.Regroup

namespace GeoVolumeTwo.Mot.Based.Blocks.Regroup
open GeoVolumeTwo.MotKan
open MonoidalClosed
open GeoVolumeTwo.MotYonedaFree GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingExistence
open GeoVolumeTwo.MotMappingPointwise GeoVolumeTwo.Mot.ReductionCompletion
open GeoVolumeTwo.MotMappingCopowers hiding turn
open Transport MappingUniversal Pointwise Pointwise.Comparison Family Contraction Border
variable {J B C : SSet.{u}}
def LimitRestriction (r : B ⟶ J) (f : J ⟶ C) : Prop :=
  ∀ x : Vertex C, WeakEquivalence
    (onMaps ((MonoidalClosed.pre r).app C) ((diagonal J C).app _ x) (Named f))

lemma compareLimits [C.Quasicategory] (r : B ⟶ J) (f : J ⟶ C)
    (test : LimitRestriction r f) (c : Vertex (cones f)) (d : Vertex (cones (r ≫ f)))
    (hx : d.val.1 = c.val.1) (hl : coneLegs _ d = r ≫ coneLegs _ c) :
    IsLimit f c ↔ IsLimit _ d := by
  let q := (MonoidalClosed.pre r).app C
  have he : d.val.2 = (act q).app _ c.val.2 := by
    rw [← cone_named _ d,hl,turnPre,← namedPost,cone_named]
  rw [isLimit_iff,isLimit_iff]
  apply forall_congr'
  intro x
  rw [hx,he,← namedPre r f,← preDiagApp r x]
  have := mappingKan x c.val.1
  have := mappingKan ((diagonal J C).app _ x) (Named f)
  have := mappingKan (q.app _ ((diagonal J C).app _ x)) (q.app _ (Named f))
  constructor
  · rintro ⟨a,t,ha,l,m,n⟩
    refine ⟨a ≫ onMaps q _ _,t ≫ (ihom Δ[2]).map q,?_,?_,?_,?_⟩
    · exact (weakIso _).mpr (((weakIso _).mp ha).comp ((weakIso _).mp (test x)))
    · rw [postFace,l,const_comp]
    · rw [postFace,m,Category.assoc,act,act,← CategoryTheory.Functor.map_comp]
      rw [show diagonal J C ≫ q = diagonal B C from preDiag r C]
    · rw [postFace,n,Category.assoc,Category.assoc a,onMaps_eq]
  rintro ⟨b,s,hb,sl,sm,sn⟩
  obtain ⟨a,_⟩ := barIncl 1 c x
  obtain ⟨t,l,m⟩ := Comparison.compose _ _ a.symm
  let p := forgetEndpoints x c.val.1
  have srcp : p ≫ src C = SSet.const x := (mem (𝟙 _)).1
  have left : (t ≫ edgeRestriction _ 1) ≫ src _ = SSet.const ((diagonal J C).app _ x) := by
    rw [(faceEnds t).1,l,src,ev]
    change (p ≫ src C) ≫ _ = _
    rw [srcp,const_comp]; rfl
  have right : (t ≫ edgeRestriction _ 1) ≫ tgt _ = SSet.const (Named f) := by
    rw [(faceEnds t).2.1,m,(barEnds c _).2,const_comp]; rfl
  let g := restrictTo _ left right
  refine ⟨g,t,?_,m,l,rfl⟩
  apply cancelWeak (test x)
  apply comparisonWeak hb s (t ≫ (ihom Δ[2]).map q) sn
  · erw [postFace]
  · erw [sm,postFace,l,Category.assoc,act,act,← CategoryTheory.Functor.map_comp]
    rw [show diagonal J C ≫ q = diagonal B C from preDiag r C]; rfl
  · erw [sl,postFace,m,const_comp]

end GeoVolumeTwo.Mot.Based.Blocks.Regroup
namespace GeoVolumeTwo.Mot.Based.Blocks.Regroup
open GeoVolumeTwo.MotMappingPointwise GeoVolumeTwo.MotMappingCore MappingUniversal
variable {n : ℕ}
abbrev outputVertex (i : Fin n) : Vertex (smallObjects.{u} n : SSet) :=
  ⟨nerveEquiv.symm (single (inert.{u+2} n i)),fun g =>
    (star n).map g ⟨some i,stdSimplex.obj₀Equiv.symm 1,rfl⟩⟩

def basicEdge (i : Fin n) : (Basic.{u} n : SSet) _⦋1⦌ :=
  ⟨(nerve.edgeMk (projectAtom.{u} i)).edge,by
    intro g
    obtain ⟨j,e⟩ := stdSimplex.obj₀Equiv.symm.surjective
      (stdSimplex.objEquiv.{u+1}.symm g.unop)
    have h := congrArg (fun z => (stdSimplex.objEquiv z).op) e
    rw [Equiv.apply_symm_apply] at h
    change (stdSimplex.objEquiv.{u+1} (stdSimplex.obj₀Equiv.symm j)).op = g at h
    rw [← h]
    fin_cases j
    · exact .inr (.inr rfl)
    · exact .inr (.inl ⟨i,rfl⟩)⟩

open MonoidalClosed
lemma nameEndpoint {A : SSet.{u}} (e : A _⦋1⦌) (j : Fin 2) :
    (evalAt A 1 j).app _ (Named (SSet.yonedaEquiv.symm e)) = A.δ j.rev e := by
  let a := name (SSet.yonedaEquiv.symm e)
  have eq : readSimplex a = e := by
    unfold a; rw [readSimplex,name,uncurry_curry,Iso.inv_hom_id_assoc,Equiv.apply_symm_apply]
  have h := readEnd a ((a ≫ evalAt A 1 j).app _ PUnit.unit) j (by
    ext m x
    exact (NatTrans.naturality_apply (a ≫ evalAt A 1 j)
      (SimplexCategory.const m.unop ⦋0⦌ 0).op PUnit.unit))
  rw [eq] at h
  exact h.symm

def selected (i : Fin n) :
    Vertex (paths (SSet.const (X := (smallObjects n : SSet)) (allInputs.{u} n)) (toBasic n)) :=
  ⟨(outputVertex i,Named (SSet.yonedaEquiv.symm (basicEdge i))),by
    apply Prod.ext
    · change (SSet.const _).app _ _ = (evalAt _ 1 0).app _ _
      rw [constVertex,nameEndpoint]
      apply Subtype.ext; exact (nerve.edgeMk (projectAtom.{u} i)).src_eq.symm
    · change _ = (evalAt _ 1 1).app _ _
      rw [nameEndpoint]
      apply Subtype.ext; exact (nerve.edgeMk (projectAtom.{u} i)).tgt_eq.symm⟩

open GeoVolumeTwo.MotYonedaFree Transport GeoVolumeTwo.Mot.ReductionCompletion
abbrev AllOut (n : ℕ) := outOf (toBasic.{u} n) (allInputs n)
abbrev outDiagram (n : ℕ) := (destinations (toBasic.{u} n) (allInputs n) ≫ toBasic n) ≫ (Basic n).ι
abbrev outArrows (n : ℕ) := outgoing (toBasic.{u} n) (allInputs n) ≫ act (Basic n).ι
def pick (n : ℕ) : productIndex n ⟶ AllOut.{u} n :=
  productFamily fun i => SSet.const (selected i)

lemma discreteExt {D : SSet.{u+1}} {a b : productIndex n ⟶ D}
    (h : ∀ i : Fin n, a.app (op ⦋0⦌) (ULift.up i) = b.app _ (ULift.up i)) : a = b := by
  ext l i
  let g := (SimplexCategory.const l.unop ⦋0⦌ 0).op
  exact (NatTrans.naturality_apply a g (show Vertex (productIndex.{u} n) from i)).trans
    ((congrArg (D.map g) (h i.down)).trans (NatTrans.naturality_apply b g _).symm)

lemma pickDiagram (n : ℕ) : pick.{u} n ≫ outDiagram n = productObjects n := by
  apply discreteExt
  intro i
  change ((outDiagram n).app _ ((SSet.const (X := 𝟙_ SSet) (selected i)).app _ PUnit.unit)) =
    (SSet.const (X := 𝟙_ SSet) (nerveEquiv.symm (single (inert.{u+2} n i)))).app _ PUnit.unit
  erw [constVertex,constVertex]; rfl

lemma pickArrows (n : ℕ) : pick.{u} n ≫ outArrows n = productArrows n := by
  apply discreteExt
  intro i
  change (outArrows n).app _ ((SSet.const (X := 𝟙_ SSet) (selected i)).app _ PUnit.unit) =
    Named (SSet.yonedaEquiv.symm (nerve.edgeMk (projectAtom.{u} i)).edge)
  rw [constVertex]
  change ((ihom Δ[1]).map (Basic n).ι).app _ (Named (SSet.yonedaEquiv.symm (basicEdge.{u} i))) = _
  rw [namedPost]
  apply congrArg Named
  apply SSet.yonedaEquiv.injective
  erw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]

open GeoVolumeTwo.MotMappingPointwise.Border
open Pointwise Pointwise.Comparison
def HasFan {A D : SSet.{u}} (f : A ⟶ D) (e : A ⟶ Arr D) (x : Vertex D) :=
  ∃ c : Vertex (cones f), c.val.1 = x ∧ coneLegs _ c = e ∧ IsLimit _ c

theorem fanRestriction {A B D : SSet.{u}} [D.Quasicategory]
    (r : B ⟶ A) (f : A ⟶ D) (e : A ⟶ Arr D) (x : Vertex D)
    (s : e ≫ src D = SSet.const x) (t : e ≫ tgt D = f)
    (h : LimitRestriction r f) : HasFan f e x ↔ HasFan (r ≫ f) (r ≫ e) x := by
  constructor
  · rintro ⟨c,hx,hl,hc⟩
    obtain ⟨d,k,l⟩ := makeCone (r ≫ f) x (r ≫ e)
      (by rw [Category.assoc,s,comp_const]) (by rw [Category.assoc,t])
    exact ⟨d,k,l,(compareLimits r f h c d (k.trans hx.symm) (by rw [hl,l])).mp hc⟩
  rintro ⟨d,hx,hl,hd⟩
  obtain ⟨c,k,l⟩ := makeCone f x e s t
  exact ⟨c,k,l,(compareLimits r f h c d (hx.trans k.symm) (by rw [hl,l])).mpr hd⟩

theorem rightAt_iff_product {C : SSet.{u+1}} [C.Quasicategory] (p : K n ⟶ C)
    (h : LimitRestriction (pick n) (outDiagram n ≫ p)) :
    RightAt (toBasic n) ((Basic n).ι ≫ p) (allInputs n) ↔ ProductTest n p := by
  let q := (Basic n).ι ≫ p
  let a := outgoing (toBasic n) (allInputs n)
  let x := q.app _ (allInputs n)
  have s : a ≫ src _ = SSet.const (allInputs n) :=
    (endsOf (𝟙 (AllOut n))).1.trans (comp_const _ _)
  have t : a ≫ tgt _ = destinations (toBasic n) (allInputs n) ≫ toBasic n :=
    (endsOf (𝟙 (AllOut n))).2
  change HasFan (outDiagram n ≫ p) (a ≫ act q) x ↔
    HasFan (productObjects n ≫ p) (productArrows n ≫ act p) x
  have e : a ≫ act q = outArrows n ≫ act p := (actComp _ _ _).symm
  rw [fanRestriction (pick n) _ _ _ (by rw [src,ev,s,const_comp])
    (by rw [tgt,ev,t]; rfl) h,e,← Category.assoc,pickDiagram,← Category.assoc,pickArrows]
end GeoVolumeTwo.Mot.Based.Blocks.Regroup

namespace GeoVolumeTwo.Mot.Based.Blocks.Regroup
theorem criterionOfRestriction {C : SSet.{u+1}} [C.Quasicategory] (n : ℕ) (p : K n ⟶ C)
    (h : LimitRestriction (pick n) (outDiagram n ≫ p)) :
    RightExtension (toBasic n) ((Basic n).ι ≫ p) ↔ ProductTest n p :=
  (right_iff _).trans (rightAt_iff_product p h)
end GeoVolumeTwo.Mot.Based.Blocks.Regroup
namespace GeoVolumeTwo.Mot.Based.Blocks.Regroup
open MonoidalClosed
open GeoVolumeTwo.MotKan GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open GeoVolumeTwo.MotYonedaFree Transport MappingUniversal Pointwise Pointwise.Comparison Border
variable {C J T : SSet.{u}}

def EndsTerminal (S : T.Subcomplex) (g : T ⟶ C) :=
  ∀ {l : SimplexCategoryᵒᵖ} (x : T.obj l), x ∉ S.obj l →
    ∀ y, Contractible (mappingSpace y (g.app _ (vAt x (Fin.last _))))

lemma local_terminal {y : Vertex C} (h : ∀ x, Contractible (mappingSpace x y)) (x : Vertex C) :
    Local (toUnit C) x y := by
  intro A S a b s t _ _ _
  have tr : Kan.Trivial (toUnit (mappingSpace x y)) := by
    apply (GeoVolumeTwo.MotKan.boundary _).mp
    intro n
    constructor
    intro p q _
    obtain ⟨l,e⟩ := h x n p
    exact ⟨⟨l,e,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  have : HasLiftingProperty S.ι (toUnit (mappingSpace x y)) :=
    tr _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (restrictTo a s t) S.ι (toUnit _) (toUnit A) :=
    ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨_,(mem sq.lift).1,(mem sq.lift).2,
    by rw [← Category.assoc,sq.fac_left]; rfl,
    uncurry_injective (SemiCartesianMonoidalCategory.toUnit_unique _ _)⟩

lemma lastTime {n : ℕ} (x : (Δ[1] : SSet.{u}) _⦋n+1⦌)
    (h : x ∉ (∂Δ[1]).obj _) :
    vAt x (Fin.last _) = stdSimplex.obj₀Equiv.symm 1 := by
  have sur : Function.Surjective (stdSimplex.asOrderHom x) := Classical.byContradiction h
  obtain ⟨i,e⟩ := sur 1
  apply stdSimplex.ext
  intro k
  exact le_antisymm (Fin.le_last _) (e ▸ (stdSimplex.asOrderHom x).monotone (Fin.le_last i))

lemma extendToTerminal [C.Quasicategory] (S : T.Subcomplex) (f g : T ⟶ C)
    (h : EndsTerminal S g) (a : (S : SSet) ⟶ Arr C)
    (s : a ≫ src C = S.ι ≫ f) (t : a ≫ tgt C = S.ι ≫ g) :
    ∃ z : T ⟶ Arr C, z ≫ src C = f ∧ z ≫ tgt C = g ∧ S.ι ≫ z = a := by
  let L := (∂Δ[1]).unionProd S
  let q := Subcomplex.unionProd.isPushout ∂Δ[1] S
  have e : (∂Δ[1].ι ▷ (S : SSet)) ≫ uncurry a = bd ◁ S.ι ≫ uncurry (pairEnds f g) := by
    rw [← uncurry_pre_app,← uncurry_natural_left,pairPre,(pairIff _ _ a).mpr ⟨s,t⟩]
  let d := q.desc _ _ e
  have l : Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ d = uncurry a := q.inl_desc _ _ _
  have r : Subcomplex.unionProd.ι₂ ∂Δ[1] S ≫ d = uncurry (pairEnds f g) := q.inr_desc _ _ _
  have all (x : Vertex (Δ[1] ⊗ T)) : x ∈ L.obj _ :=
    Or.inr ⟨by rw [boundary_obj_eq_univ 0 1]; trivial,Set.mem_univ _⟩
  let v (x : Vertex (Δ[1] ⊗ T)) := d.app _ ⟨x,all x⟩
  have vr (x : Vertex T) : v (stdSimplex.obj₀Equiv.symm 1,x) = g.app _ x := by
    rw [pairEnds,uncurry_curry] at r
    exact ConcreteCategory.congr_hom (NatTrans.congr_app r (op ⦋0⦌))
      ((((GeoVolumeTwo.MotKan.ins T 1).app _ x).2,x) : Vertex (bd ⊗ T))
  have := unitKan.{u}
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  obtain ⟨z,_,m,_⟩ := relativeLift (toUnit C) (toUnit _) L d
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) v (fun _ => rfl) (fun _ => rfl) (by
      intro n x hx
      have ht := lastTime x.1 (fun e => hx (.inr ⟨e,Set.mem_univ _⟩))
      change Local _ _ (v (vAt x.1 (Fin.last _),vAt x.2 (Fin.last _)))
      rw [ht,vr]
      exact local_terminal (h x.2 (fun e => hx (.inl ⟨Set.mem_univ _,e⟩))) _)
  have en := (pairIff f g (curry z)).mp (uncurry_injective (by
    rw [uncurry_pre_app,uncurry_curry,← Subcomplex.unionProd.ι₂_ι,Category.assoc,m,r]))
  exact ⟨_,en.1,en.2,uncurry_injective (by
    rw [uncurry_natural_left,uncurry_curry,← Subcomplex.unionProd.ι₁_ι,Category.assoc,m,l])⟩

lemma extendSquareTerminal [C.Quasicategory] {I U : SSet.{u}} (r : I ⟶ J) [Mono r]
    (j : U ⟶ T) [Mono j] (g : J ⟶ C) (x : Vertex C)
    (h : EndsTerminal (Subcomplex.range r) g)
    (a : J ⊗ U ⟶ Arr C) (b : I ⊗ T ⟶ Arr C)
    (sa : a ≫ src C = SSet.const x) (ta : a ≫ tgt C = fst _ _ ≫ g)
    (sb : b ≫ src C = SSet.const x) (tb : b ≫ tgt C = fst _ _ ≫ r ≫ g)
    (w : (r ▷ U) ≫ a = (I ◁ j) ≫ b) :
    ∃ z : J ⊗ T ⟶ Arr C, z ≫ src C = SSet.const x ∧ z ≫ tgt C = fst _ _ ≫ g ∧
      (J ◁ j) ≫ z = a ∧ (r ▷ T) ≫ z = b := by
  let R := Subcomplex.range r
  let S := Subcomplex.range j
  let e := asIso (Subcomplex.toRange r)
  let d := asIso (Subcomplex.toRange j)
  have er : e.inv ≫ r = R.ι := by rw [← cancel_epi e.hom,Iso.hom_inv_id_assoc]; rfl
  have dj : d.inv ≫ j = S.ι := by rw [← cancel_epi d.hom,Iso.hom_inv_id_assoc]; rfl
  let A := (J ◁ d.inv) ≫ a
  let B := (e.inv ▷ T) ≫ b
  have k : (R.ι ▷ (S : SSet)) ≫ A = ((R : SSet) ◁ S.ι) ≫ B := by
    rw [← er,← dj]
    exact congrArg (((e.inv ⊗ₘ d.inv)) ≫ ·) w
  let q := Subcomplex.unionProd.isPushout R S
  let c := q.desc _ _ k
  have l : Subcomplex.unionProd.ι₁ R S ≫ c = A := q.inl_desc _ _ _
  have m : Subcomplex.unionProd.ι₂ R S ≫ c = B := q.inr_desc _ _ _
  have ht : EndsTerminal (R.unionProd S) (fst J T ≫ g) := by
    intro i y hy
    exact h y.1 fun v => hy (.inr ⟨v,Set.mem_univ _⟩)
  obtain ⟨z,zs,zt,u⟩ := extendToTerminal _ (SSet.const x) _ ht c
    (q.hom_ext (by rw [← Category.assoc,l]; unfold A; rw [Category.assoc,sa,comp_const,comp_const,comp_const])
      (by rw [← Category.assoc,m]; unfold B; rw [Category.assoc,sb,comp_const,comp_const,comp_const]))
    (q.hom_ext (by rw [← Category.assoc,l]; unfold A; rw [Category.assoc,ta,Subcomplex.unionProd.ι₁_ι_assoc,
      whiskerLeft_fst_assoc,whiskerLeft_fst_assoc])
      (by rw [← Category.assoc,m]; unfold B; rw [Category.assoc,tb,Subcomplex.unionProd.ι₂_ι_assoc,
        whiskerRight_fst_assoc,whiskerRight_fst_assoc,← Category.assoc e.inv,er]))
  refine ⟨z,zs,zt,?_,?_⟩
  · rw [← Subcomplex.toRange_ι j,whiskerLeft_comp,Category.assoc,← Subcomplex.unionProd.ι₁_ι,
      Category.assoc,u,l]; unfold A; rw [← Category.assoc,← whiskerLeft_comp]
    change (J ◁ (d.hom ≫ d.inv)) ≫ a = _
    simp
  · rw [← Subcomplex.toRange_ι r,comp_whiskerRight,Category.assoc,← Subcomplex.unionProd.ι₂_ι,
      Category.assoc,u,m]; unfold B; rw [← Category.assoc,← comp_whiskerRight]
    change ((e.hom ≫ e.inv) ▷ T) ≫ b = _
    simp

lemma fanFixed (g : J ⟶ C) (T : SSet.{u}) :
    uncurry (SSet.const (X := T) (Named g)) = fst J T ≫ g := by
  rw [constName,uncurry_natural_left,name,uncurry_curry]; rfl

theorem limitRestrictionOfTerminal [C.Quasicategory] {I : SSet.{u}}
    (r : I ⟶ J) [Mono r] (g : J ⟶ C) (h : EndsTerminal (Subcomplex.range r) g) :
    LimitRestriction r g := by
  intro x
  let q := (MonoidalClosed.pre r).app C
  let X := (diagonal J C).app _ x
  let Y := Named g
  have := mappingKan X Y
  have := mappingKan (q.app _ X) (q.app _ Y)
  apply (weakIso _).mpr
  apply trivialIso
  apply (GeoVolumeTwo.MotKan.boundary _).mp
  intro n
  constructor
  intro a b sq
  let A := a ≫ forgetEndpoints _ _
  let B := b ≫ forgetEndpoints _ _
  have s : A ≫ src _ = SSet.const X := (mem a).1
  have t : A ≫ tgt _ = SSet.const Y := (mem a).2
  have u : B ≫ src _ = SSet.const ((diagonal I C).app _ x) := by
    rw [← preDiagApp r x]; exact (mem b).1
  have v : B ≫ tgt _ = SSet.const (Named (r ≫ g)) := by
    rw [← namedPre r g]; exact (mem b).2
  have k : A ≫ act q = ∂Δ[n].ι ≫ B := by
    unfold A B
    rw [Category.assoc,← onMaps_eq,← Category.assoc]
    exact (sq.w =≫ forgetEndpoints _ _).trans (Category.assoc ..)
  obtain ⟨z,zs,zt,l,m⟩ := extendSquareTerminal r ∂Δ[n].ι g x h (swap A) (swap B)
    ((swappedEnd A 0 x).mpr s)
    ((swapEnd A 1).trans ((congrArg uncurry t).trans (fanFixed g _)))
    ((swappedEnd B 0 x).mpr u)
    ((swapEnd B 1).trans ((congrArg uncurry v).trans (fanFixed (r ≫ g) _)))
    (by rw [← swapPre,← swapLeft]; exact congrArg swap k)
  obtain ⟨w,hw⟩ := swapSurj z
  let d := restrictTo w (x := X) (y := Y)
    ((swappedEnd w 0 x).mp (by rw [hw]; exact zs))
    (uncurry_injective (by rw [tgt,← swapEnd,hw]; exact zt.trans (fanFixed g _).symm))
  refine ⟨⟨d,mapExt (swapInj ?_),mapExt (swapInj ?_)⟩⟩
  · rw [Category.assoc,swapLeft]
    change (_ ◁ _) ≫ swap w = _
    rw [hw]; exact l
  · rw [Category.assoc,onMaps_eq,← Category.assoc,swapPre]
    change (_ ▷ _) ≫ swap w = _
    rw [hw]; exact m

open GeoVolumeTwo.MotMappingCopowers hiding turn
open Contraction
lemma weakOfSection {A B D : SSet.{u}} [A.KanComplex] [B.KanComplex] [D.KanComplex]
    (p : A ⟶ B) (g : B ⟶ A) (v : A ⟶ D)
    (pg : GeoVolumeTwo.MotMappingCopowers.Rel (p ≫ g) (𝟙 A))
    (gv : WeakEquivalence (g ≫ v)) : WeakEquivalence v := by
  obtain ⟨i,r,l⟩ := GeoVolumeTwo.MotMappingCopowers.inverse _ gv
  apply isoOfInverse v (i ≫ g)
  · have z := post (preRel p (.rel _ _ l)) g
    simp only [Category.comp_id,Category.assoc] at z
    have k := post pg (v ≫ i ≫ g)
    simp only [Category.id_comp,Category.assoc] at k
    exact .trans _ _ _ (.symm _ _ k) (.trans _ _ _ (.symm _ _ z) pg)
  · rw [Category.assoc]; exact .symm _ _ (.rel _ _ r)

set_option maxHeartbeats 220000 in
lemma weakOfDeformation {D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (q : C ⟶ D) (F : C ⟶ C) (h : C ⟶ Arr C)
    (s : h ≫ src C = F) (t : h ≫ tgt C = 𝟙 C)
    (x y z : Vertex C) (fx : F.app _ x = x) (fy : F.app _ y = z)
    (hx : h.app _ x = frozen Δ[1] x) (hy : (act q).app _ (h.app _ y) = frozen Δ[1] (q.app _ y))
    (w : WeakEquivalence (onMaps q x z)) : WeakEquivalence (onMaps q x y) := by
  have := mappingKan x y
  have := mappingKan x z
  have := mappingKan (q.app _ x) (q.app _ y)
  have := mappingKan (q.app _ x) (q.app _ z)
  let a := forgetEndpoints x y
  let b := forgetEndpoints x z
  have sa : a ≫ src C = SSet.const x := (mem (𝟙 _)).1
  have ta : a ≫ tgt C = SSet.const y := (mem (𝟙 _)).2
  have sb : b ≫ src C = SSet.const x := (mem (𝟙 _)).1
  have tb : b ≫ tgt C = SSet.const z := (mem (𝟙 _)).2
  have hs : (src C).app _ (h.app _ y) = z :=
    by rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,s,fy]
  have ht : (tgt C).app _ (h.app _ y) = y := by
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,t]; rfl
  let p := restrictTo (a ≫ act F) (x := x) (y := z)
    (by rw [src,ev,sa,const_comp,fx]) (by rw [tgt,ev,ta,const_comp,fy])
  obtain ⟨u,l,r⟩ := Comparison.compose b (SSet.const (h.app _ y)) (by rw [tb,const_comp,hs])
  let g := restrictTo (u ≫ edgeRestriction C 1) (x := x) (y := y)
    (by rw [(faceEnds u).1,l,sb]) (by rw [(faceEnds u).2.1,r,const_comp,ht])
  apply weakOfSection p g
  · let H := a ≫ act h
    have L : Square.tri H 1 ≫ edgeRestriction C 2 = a ≫ act F := by
      unfold H; rw [Square.left,actComp,s]
    have R : Square.tri H 0 ≫ edgeRestriction C 0 = a := by
      unfold H; rw [Square.right,actComp,t,act,CategoryTheory.Functor.map_id,Category.comp_id]
    have M : Square.tri H 0 ≫ edgeRestriction C 2 = SSet.const (frozen Δ[1] x) := by
      unfold H; rw [Square.bottom,src,ev,sa,const_comp,hx]
    let d := restrictTo (Square.tri H 0 ≫ edgeRestriction C 1) (x := x) (y := y)
      (by rw [(faceEnds _).1,M,const_comp]; exact congrArg SSet.const (Elements.frozenSrc _))
      (by rw [(faceEnds _).2.1,R,ta])
    refine .trans _ d _ (sameComposite (p ≫ u) (Square.tri H 1) ?_ (Square.seam H).symm ?_ ?_)
      (sameComposite (Square.tri H 0) (deg 0 a) rfl (degId 0 a 1 (.inr rfl)) ?_ ?_)
    · rw [Category.assoc]; rfl
    · rw [Category.assoc,l,L]; rfl
    · unfold H; rw [Category.assoc,r,comp_const,Square.top,tgt,ev,ta,const_comp]
    · rw [M,deg0 a _ sa]
    · rw [R,degId 0 a 0 (.inl rfl)]
  · have e : q.app _ z = q.app _ y := by
      have k := ConcreteCategory.congr_hom (NatTrans.congr_app
        (ev (𝟙 (Arr C)) q 0) _) (h.app _ y)
      change (src D).app _ ((act q).app _ (h.app _ y)) = q.app _ ((src C).app _ (h.app _ y)) at k
      rw [hy,Elements.frozenSrc,hs] at k
      exact k.symm
    suffices ∀ (t : Vertex D), t = q.app _ y → ∀ v : mappingSpace x z ⟶ mappingSpace (q.app _ x) t,
        WeakEquivalence v → v ≫ forgetEndpoints _ _ = b ≫ act q → WeakEquivalence (g ≫ onMaps q x y) from
      this _ e _ w rfl
    rintro _ rfl v w ve
    apply comparisonWeak w (deg 1 (b ≫ act q)) (u ≫ (ihom Δ[2]).map q)
    · rw [degId 1 _ 1 (.inl rfl),ve]
    · rw [postFace,Category.assoc g,onMaps_eq,← Category.assoc g]; rfl
    · rw [degId 1 _ 2 (.inr rfl),postFace,l]
    · rw [postFace,r,const_comp,hy,deg1 _ _ (by rw [tgt,ev,tb,const_comp,e])]

open Family
lemma limitRestrictionDeform [C.Quasicategory] {I : SSet.{u}}
    (r : I ⟶ J) [Mono r] (g : J ⟶ C) (F : J ⟶ J) (η : J ⟶ Arr J)
    (s : η ≫ src J = F) (t : η ≫ tgt J = 𝟙 _)
    (k : r ≫ η = still r)
    (h : EndsTerminal (Subcomplex.range r) (F ≫ g)) : LimitRestriction r g := by
  intro x
  apply weakOfDeformation ((MonoidalClosed.pre r).app C) ((MonoidalClosed.pre F).app C)
    (induced C η) _ _ _ _ (Named (F ≫ g)) (preDiagApp F x) (namedPre F g)
    (inducedConstant η x) _ (limitRestrictionOfTerminal r _ h x)
  · rw [src,inducedEnd,show η ≫ evalAt _ 1 0 = _ from s]
  · rw [tgt,inducedEnd,show η ≫ evalAt _ 1 1 = _ from t,pre_id]; rfl
  · rw [act,inducedAt,namedPost,← turnPre,← Category.assoc,k,stillPost,frozen,diagonalNamed,namedPre]
    apply congrArg Named
    apply uncurry_injective
    rw [turn,uncurry_curry,still,uncurry_curry,fanFixed]
    rfl
end GeoVolumeTwo.Mot.Based.Blocks.Regroup
namespace GeoVolumeTwo.Mot.Based.Blocks.Regroup
open MonoidalClosed
open GeoVolumeTwo.MotKan GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open GeoVolumeTwo.MotYonedaFree Transport MappingUniversal Pointwise Pointwise.Comparison Border
open Words Contraction
variable {n : ℕ}
abbrev sourceList (n : ℕ) : L.{u} n := atoms _
structure Tip (n : ℕ) where
  obj : L.{u} n
  ok : good obj
  start : sourceList n ⟶ obj

instance : Category.{0} (Tip.{u} n) where
  Hom P Q := {f : P.obj ⟶ Q.obj // P.start ≫ f = Q.start}
  id P := ⟨𝟙 _,Category.comp_id _⟩
  comp f g := ⟨f.val ≫ g.val,by rw [← Category.assoc,f.property,g.property]⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc ..)

abbrev tipObj (n : ℕ) : Tip.{u} n ⥤ L n where
  obj P := P.obj
  map f := f.val

def tipLeg (n : ℕ) : (Functor.const (Tip.{u} n)).obj (sourceList n) ⟶ tipObj n where
  app P := P.start
  naturality _ _ f := (Category.id_comp _).trans f.property.symm

lemma tip_ext {P Q : Tip.{u} n} (m : P.obj = Q.obj)
    (s : ComposableArrows.mk₁ P.start = ComposableArrows.mk₁ Q.start) : P = Q := by
  cases P; cases Q
  dsimp at m s
  subst_vars
  cases mk_inj s
  rfl

lemma tip_map_ext {P Q R S : Tip.{u} n} (p : P = R) (q : Q = S)
    {f : P ⟶ Q} {g : R ⟶ S} (h : HEq f.val g.val) : HEq f g := by
  subst R S
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

lemma outSource (n : ℕ) : outArrows.{u} n ≫ evalAt _ 1 0 =
    SSet.const (nerveEquiv.symm (sourceList n)) := by
  have h : outgoing (toBasic.{u} n) (allInputs n) ≫ src _ = SSet.const (allInputs n) :=
    (endsOf (𝟙 (AllOut n))).1.trans (comp_const _ _)
  unfold outArrows
  rw [ev,h,const_comp]; rfl

lemma outTarget (n : ℕ) : outArrows.{u} n ≫ evalAt _ 1 1 = outDiagram n := by
  unfold outArrows
  rw [ev]
  exact congrArg (· ≫ (Basic n).ι) (endsOf (𝟙 (AllOut n))).2

def outgoingCells (n : ℕ) := cells (outArrows.{u} n) (outSource n) (outTarget n)

abbrev outChain {l : SimplexCategoryᵒᵖ} (x : (AllOut.{u} n).obj l) :
    Chain.{u} n l.unop.len := (outDiagram n).app l x

def tipChain {l : SimplexCategoryᵒᵖ} (x : (AllOut.{u} n).obj l) :
    ComposableArrows (Tip.{u} n) l.unop.len where
  obj i := ⟨(outChain x).obj i,vertices x.val.1 i,((outgoingCells n).chain x).app i⟩
  map {i j} f := ⟨(outChain x).map f,by
    have h := ((outgoingCells n).chain x).naturality f
    exact h.symm.trans (Category.id_comp _)⟩
  map_id i := Subtype.ext ((outChain x).map_id i)
  map_comp f g := Subtype.ext ((outChain x).map_comp f g)

def encode (n : ℕ) : AllOut.{u} n ⟶ nerve (Tip n) where
  app _ := ↾tipChain
  naturality := by
    intro l k f
    apply ConcreteCategory.hom_ext
    intro x
    let z := (AllOut n).map f x
    have m : outChain z = (nerve _).map f (outChain x) :=
      NatTrans.naturality_apply (outDiagram n) f x
    let w : ComposableArrows (Tip.{u} n) k.unop.len := (nerve _).map f (tipChain x)
    have h (i) : (tipChain z).obj i = w.obj i := by
      apply tip_ext
      · exact Functor.congr_obj m i
      · exact (((outgoingCells n).chain_raw z i).trans
          (by rw [show vAt z i = _ from vAt_map f x i]; exact ((outgoingCells n).chain_raw x _).symm))
    refine Functor.hext h ?_
    intro i j g
    apply tip_map_ext (h i) (h j)
    exact (show ∀ (p q : Chain.{u} n k.unop.len),
        p = q → HEq (p.map g) (q.map g) from by rintro _ _ rfl; rfl) _ _ m
end GeoVolumeTwo.Mot.Based.Blocks.Regroup
namespace GeoVolumeTwo.Mot.Based.Blocks.Regroup
open MonoidalClosed
open GeoVolumeTwo.MotKan GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open GeoVolumeTwo.MotYonedaFree Transport MappingUniversal Pointwise Pointwise.Comparison Border
open Words Contraction
variable {n : ℕ}
def tipSmall (n : ℕ) : nerve (Tip.{u} n) ⟶ (smallObjects n : SSet) :=
  Subcomplex.lift (nerveMap (tipObj n)) (B := smallObjects n) (by
    rintro l _ ⟨c,rfl⟩ g
    let Z := c.obj (g.unop 0)
    have e : (K n).map g ((nerveMap (tipObj n)).app l c) = nerveEquiv.symm Z.obj :=
      ComposableArrows.ext₀ rfl
    rw [e]
    rcases Z.ok with h | ⟨i,h⟩
    · exact ⟨none,stdSimplex.const 1 0 _,by rw [h]; rfl⟩
    · exact ⟨some i,stdSimplex.obj₀Equiv.symm 1,by rw [h]; rfl⟩)

lemma tipSource (n : ℕ) : arrowFamily (tipLeg.{u} n) ≫ src _ =
    SSet.const (nerveEquiv.symm (sourceList n)) := by
  rw [src,family_source]
  ext l c
  apply Functor.hext
  · intro; rfl
  · intros; rfl

lemma tipLift (n : ℕ) : ∃ d : nerve (Tip.{u} n) ⟶ AllOut n,
    d ≫ destinations (toBasic n) (allInputs n) = tipSmall n ∧
    d ≫ outArrows n = arrowFamily (tipLeg n) := by
  let a := arrowFamily (tipLeg.{u} n)
  let b := tipSmall.{u} n ≫ toBasic n
  have t : a ≫ tgt _ = b ≫ (Basic n).ι := family_target _
  have s : a ≫ src _ = SSet.const (allInputs n).val := tipSource n
  have ok (z : Vertex (Δ[1] ⊗ nerve (Tip.{u} n))) :
      elementary n ((uncurry a).app _ z) := by
    obtain ⟨i,x⟩ := z
    obtain ⟨j,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (end_uncurry a j) (op ⦋0⦌)) x
    have w : (MappingCore.atEnd j _).app _ x = (stdSimplex.obj₀Equiv.symm j,x) := by
      refine Prod.ext ?_ rfl
      change (SSet.const (X := nerve (Tip.{u} n)) (stdSimplex.const 1 j _)).app _ x = _
      rw [constVertex]
      apply stdSimplex.obj₀Equiv.injective
      rfl
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,w] at e
    rw [e]
    fin_cases j
    · erw [show a ≫ evalAt _ 1 0 = _ from s,constVertex]
      exact .inr (.inr rfl)
    · erw [show a ≫ evalAt _ 1 1 = _ from t]
      exact onPart (b.app _ x)
  let p := Subcomplex.lift (uncurry a) (B := Basic n) (by
    rintro l _ ⟨x,rfl⟩ g
    erw [← NatTrans.naturality_apply (uncurry a)]
    exact ok _)
  have e : curry p ≫ act (Basic n).ι = a := by
    change curry p ≫ (ihom Δ[1]).map (Basic n).ι = a
    erw [← curry_natural_right,Subcomplex.lift_ι,curry_uncurry]
  have l : curry p ≫ src _ = tipSmall n ≫ SSet.const (allInputs n) := by
    apply (cancel_mono (Basic n).ι).mp
    erw [src,← ev,e]
  have k : curry p ≫ tgt _ = b := by
    apply (cancel_mono (Basic n).ι).mp
    erw [tgt,← ev,e]
  exact ⟨pack (tipSmall n) (curry p) l k,rfl,e⟩

def decode (n : ℕ) := (tipLift.{u} n).choose

lemma encode_line (x : Vertex (AllOut.{u} n)) :
    ComposableArrows.mk₁ (node (encode n) x).start = line (outArrows n) x := by
  refine (((outgoingCells n).chain_raw x 0).trans ?_)
  rw [vAt_zero]
  exact cells_line _ _ _ _

lemma decode_encode (n : ℕ) : encode.{u} n ≫ decode n = 𝟙 _ := by
  have h : (encode.{u} n ≫ decode n) ≫ destinations (toBasic n) (allInputs n) =
      destinations (toBasic n) (allInputs n) := by
    rw [Category.assoc,show decode n ≫ _ = _ from (tipLift n).choose_spec.1]
    ext l x; apply Subtype.ext; rfl
  apply over_ext h
  have inj : Mono (act (Basic.{u} n).ι) := by
    constructor
    intro L f g e
    apply uncurry_injective
    apply (cancel_mono (Basic n).ι).mp
    rw [← uncurry_natural_right,← uncurry_natural_right,e]
  apply (cancel_mono (act (Basic n).ι)).mp
  change ((encode n ≫ decode n) ≫ outgoing _ _) ≫ act _ = outgoing _ _ ≫ act _
  rw [Category.assoc]
  change (encode n ≫ decode n) ≫ outArrows n = outArrows n
  apply path_ext _ _ (outSource n) (outTarget n)
  · intro x
    erw [Category.assoc,show decode n ≫ outArrows n = _ from (tipLift n).choose_spec.2,
      line_pre,family_line]
    exact encode_line x
  · exact (Category.assoc ..).trans ((congrArg ((encode n ≫ decode n) ≫ ·) (outSource n)).trans (comp_const _ _))
  · refine (Category.assoc ..).trans ((congrArg ((encode n ≫ decode n) ≫ ·) (outTarget n)).trans ?_)
    rw [outDiagram,← Category.assoc,← Category.assoc,h]

namespace Tip
def bottom (n : ℕ) : Tip.{u} n := ⟨O n,.inl rfl,zero _ _⟩
def active (P : Tip.{u} n) := P.start ≠ zero _ _
variable {P Q : Tip.{u} n}

lemma flat (f : P ⟶ Q) (h : active Q) : ∃ e : P = Q, f = eqToHom e := by
  rcases dichotomy P.ok Q.ok f.val with k|⟨e,k⟩
  · exact (h (f.property.symm.trans (by rw [k]; exact Operation.ext rfl))).elim
  have w := f.property
  rw [k] at w
  have m : P = Q := tip_ext e (by rw [← w]; erw [ComposableArrows.mk₁_comp_eqToHom])
  subst Q
  exact ⟨rfl,Subtype.ext k⟩

lemma uniqueLive (h : active P) (a b : P ⟶ Q) : a = b := by
  by_cases e : active Q
  · obtain ⟨rfl,rfl⟩ := flat a e
    obtain ⟨_,rfl⟩ := flat b e
    rfl
  have aux (f : P ⟶ Q) : f.val = zero _ _ := by
    rcases dichotomy P.ok Q.ok f.val with k|⟨m,k⟩
    · exact k
    have w := f.property
    rw [k] at w
    have l : P = Q := tip_ext m (by rw [← w]; erw [ComposableArrows.mk₁_comp_eqToHom])
    subst Q
    exact (e h).elim
  exact Subtype.ext ((aux a).trans (aux b).symm)

lemma uniqueRoot (a b : bottom n ⟶ Q) : a = b := by
  have aux (f : bottom n ⟶ Q) : f.val = zero _ _ := by
    rcases dichotomy (bottom n).ok Q.ok f.val with k|⟨m,k⟩
    · exact k
    rcases Q.ok with e|⟨i,e⟩
    · apply Operation.ext
      funext s
      ext j
      have w : Q.obj.count = 0 := congrArg Listing.count e
      exact False.elim (by have := j.isLt; omega)
    · have : 0 = 1 := congrArg Listing.count (m.trans e)
      contradiction
  exact Subtype.ext ((aux a).trans (aux b).symm)

def down (P : Tip.{u} n) : P ⟶ bottom n :=
  ⟨zero _ _,Operation.ext rfl⟩

open Classical in
def shrink (P : Tip.{u} n) := if active P then P else bottom n

lemma uniqueShrink (a b : shrink P ⟶ Q) : a = b := by
  revert a b
  by_cases h : active P
  · rw [show shrink P = P by simp [shrink,h]]
    exact uniqueLive h
  rw [show shrink P = bottom n by simp [shrink,h]]
  exact uniqueRoot

def shMap (f : P ⟶ Q) : shrink P ⟶ shrink Q := by
  by_cases h : active Q
  · exact eqToHom (congrArg shrink (flat f h).choose)
  rw [show shrink Q = bottom n by simp [shrink,h]]
  exact down _

def collapseZeros (n : ℕ) : Tip.{u} n ⥤ Tip n where
  obj := shrink
  map f := shMap f
  map_id _ := uniqueShrink _ _
  map_comp _ _ := uniqueShrink _ _

def back (P : Tip.{u} n) : shrink P ⟶ P := by
  unfold shrink
  split
  · exact 𝟙 _
  · exact ⟨zero _ _,(show (bottom n).start ≫ zero _ P.obj = zero _ _ from
      Operation.ext rfl).trans (not_not.mp ‹¬ active P›).symm⟩

def restore (n : ℕ) : collapseZeros.{u} n ⟶ 𝟭 _ where
  app := back
  naturality _ _ _ := uniqueShrink _ _

def liveTip (i : Fin n) : Tip.{u} n := ⟨V i,.inr ⟨i,rfl⟩,projectAtom i⟩

lemma live_active (i : Fin n) : active (liveTip.{u} i) := by
  intro e
  have h : (0 : Fin 1) ∈ (projectAtom.{u} i).run Set.univ := Set.mem_univ i
  change projectAtom.{u} i = zero _ _ at e
  rw [e] at h
  exact h

lemma active_iff (P : Tip.{u} n) : active P ↔ ∃ i : Fin n, P = liveTip i := by
  constructor
  · rcases P with ⟨X,h,f⟩
    intro l
    change f ≠ zero _ _ at l
    rcases h with rfl|⟨i,rfl⟩
    · apply False.elim; apply l; apply Operation.ext; funext s; ext j; exact Fin.elim0 j
    have h : f.run Set.univ ≠ ∅ := fun k => l ((operationEquiv _).injective k)
    obtain ⟨j,hj⟩ := Set.nonempty_iff_ne_empty.mpr h
    have w : f = projectAtom i := by
      apply (operationEquiv _).injective
      ext k
      change k ∈ f.run Set.univ ↔ i ∈ (Set.univ : Set (Fin n))
      rw [show k = j from @Subsingleton.elim (Fin 1) _ k j]
      exact iff_of_true hj (Set.mem_univ _)
    subst f
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩; exact live_active i

lemma live_inj {i j : Fin n} (e : liveTip.{u} i = liveTip j) : i = j := by
  have k : V.{u} i = V j := congrArg Tip.obj e
  have h := congrArg (fun X : L.{u} n => X.route i |>.isSome) k
  by_contra w
  simp [V,single,inert,w] at h

end Tip

lemma activeChain {l : SimplexCategoryᵒᵖ} (c : (nerve (Tip.{u} n)).obj l)
    (h : Tip.active (c.obj (Fin.last _))) :
    ∃ i : Fin n, c = (SSet.const (X := 𝟙_ SSet) (nerveEquiv.symm (Tip.liveTip i))).app l PUnit.unit := by
  obtain ⟨i,e⟩ := (Tip.active_iff _).mp h
  have eq (k : Fin (l.unop.len+1)) : c.obj k = Tip.liveTip i :=
    (Tip.flat (c.map (homOfLE (Fin.le_last k))) h).choose.trans e
  refine ⟨i,Functor.hext eq ?_⟩
  intro j k f
  have hk : Tip.active (c.obj k) := (Tip.active_iff _).mpr ⟨i,eq k⟩
  obtain ⟨m,r⟩ := Tip.flat (c.map f) hk
  rw [r]
  exact (show ∀ X Y Z : Tip.{u} n, ∀ (h : X = Y), X = Z → HEq (eqToHom h) (𝟙 Z) from
    by rintro _ _ _ rfl rfl; rfl) _ _ _ m (eq j)
end GeoVolumeTwo.Mot.Based.Blocks.Regroup
namespace GeoVolumeTwo.Mot.Based.Blocks.Regroup
open MonoidalClosed
open GeoVolumeTwo.MotKan GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open GeoVolumeTwo.MotYonedaFree Transport MappingUniversal Pointwise Pointwise.Comparison Border
open Words Contraction
variable {n : ℕ}


lemma selected_encode (i : Fin n) : node (encode.{u} n) (selected i) = Tip.liveTip i := by
  apply tip_ext
  · rfl
  refine (encode_line (selected i)).trans ?_
  have e : SSet.const (X := 𝟙_ SSet) (selected.{u} i) ≫ outArrows n =
      SSet.const (Named (SSet.yonedaEquiv.symm (nerve.edgeMk (projectAtom.{u} i)).edge)) := by
    rw [const_comp]
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app (pickArrows.{u} n) (op ⦋0⦌)) (show Vertex (productIndex.{u} n) from ULift.up i)
    change (outArrows n).app _ ((SSet.const (X := 𝟙_ SSet) (selected i)).app _ PUnit.unit) =
      Named (SSet.yonedaEquiv.symm (nerve.edgeMk (projectAtom.{u} i)).edge) at k
    rw [constVertex] at k
    exact congrArg SSet.const k
  have k := line_pre (SSet.const (X := 𝟙_ SSet) (selected.{u} i)) (outArrows n) PUnit.unit
  erw [e,constVertex] at k
  erw [← k,line,fanFixed]
  exact SSet.yonedaEquiv.apply_symm_apply (show (K.{u} n) _⦋1⦌ from (nerve.edgeMk (projectAtom.{u} i)).edge)

lemma pick_vertex (i : Fin n) : (pick.{u} n).app (op ⦋0⦌) (ULift.up i) = selected i :=
  constVertex (A := 𝟙_ SSet) (selected i) PUnit.unit

instance pickMono (n : ℕ) : Mono (pick.{u} n) := by
  rw [NatTrans.mono_iff_mono_app]
  intro l
  rw [mono_iff_injective]
  intro x y e
  let f := (SimplexCategory.const ⦋0⦌ l.unop 0).op
  have k := congrArg ((AllOut n).map f) e
  rw [← NatTrans.naturality_apply,← NatTrans.naturality_apply] at k
  change (pick n).app _ (ULift.up x.down) = (pick n).app _ (ULift.up y.down) at k
  rw [pick_vertex,pick_vertex] at k
  apply ULift.ext
  apply Tip.live_inj.{u}
  rw [← selected_encode,← selected_encode,k]

lemma encode_pick (l : SimplexCategoryᵒᵖ) (i : Fin n) :
    (encode.{u} n).app l ((pick n).app l (ULift.up i)) =
    (SSet.const (X := 𝟙_ SSet) (nerveEquiv.symm (Tip.liveTip i))).app l PUnit.unit := by
  have e : (encode.{u} n).app (op ⦋0⦌) (selected i) = nerveEquiv.symm (Tip.liveTip i) :=
    (nerveEquiv.eq_symm_apply).mpr (selected_encode i)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((const_comp (X := 𝟙_ SSet) (selected i) (encode n)).trans (congrArg SSet.const e)) l) PUnit.unit

lemma active_path {A : SSet.{u+1}} {p q : A ⟶ nerve (Tip.{u} n)}
    (e : ∀ x, node p x = node q x) (h : ∀ x, Tip.active (node q x)) : p = q := by
  apply nerve_ext e
  intro x y f
  obtain ⟨a,r⟩ := Tip.flat (edgeHom p f) (by rw [e]; exact h y)
  obtain ⟨b,s⟩ := Tip.flat (edgeHom q f) (h y)
  rw [r,s]
  exact (show ∀ X Y Z W : Tip.{u} n, ∀ (a : X = Y) (b : Z = W), X = Z →
      HEq (eqToHom a) (eqToHom b) from by rintro _ _ _ _ rfl rfl rfl; rfl) _ _ _ _ a b (e x)

lemma fixed_tip (n : ℕ) : (pick.{u} n ≫ encode n) ≫ arrowFamily (Tip.restore n) =
    still (pick n ≫ encode n) := by
  apply uncurry_injective
  rw [arrowFamily,uncurry_natural_left,uncurry_curry,still,uncurry_curry]
  have h (x : Vertex (productIndex.{u} n)) :
      node (pick n ≫ encode n) x = Tip.liveTip x.down := by
    change node (encode n) ((pick n).app _ (ULift.up x.down)) = _
    rw [pick_vertex,selected_encode]
  apply active_path
  · rintro ⟨i,x⟩
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · change Tip.shrink (node (pick n ≫ encode n) x) = node (pick n ≫ encode n) x
      rw [h]; simp [Tip.shrink,Tip.live_active]
    · rfl
  · rintro ⟨i,x⟩
    change Tip.active (node (pick n ≫ encode n) x)
    rw [h]; exact Tip.live_active _

def normalizeComma (n : ℕ) : AllOut.{u} n ⟶ AllOut n :=
  encode n ≫ nerveMap (Tip.collapseZeros n) ≫ decode n

def restoreFamily (n : ℕ) : AllOut.{u} n ⟶ Arr (AllOut n) :=
  (encode n ≫ arrowFamily (Tip.restore n)) ≫ act (decode n)

lemma normalize_last {l : SimplexCategoryᵒᵖ} (x : (AllOut.{u} n).obj l)
    (h : x ∉ (Subcomplex.range (pick n)).obj _) :
    (normalizeComma n ≫ outDiagram n).app _ (vAt x (Fin.last _)) = root n := by
  let c := (encode n).app l x
  have inactive : ¬ Tip.active (c.obj (Fin.last _)) := by
    intro ha
    obtain ⟨i,e⟩ := activeChain c ha
    apply h
    refine ⟨ULift.up i,?_⟩
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app (decode_encode.{u} n) l)
    exact (k _).symm.trans ((congrArg ((decode n).app l) ((encode_pick l i).trans e.symm)).trans (k x))
  have d : decode.{u} n ≫ outDiagram n = nerveMap (tipObj n) := by
    unfold outDiagram
    rw [← Category.assoc,← Category.assoc,show decode n ≫ _ = _ from (tipLift n).choose_spec.1]
    rfl
  have eq : Tip.shrink (node (encode n) (vAt x (Fin.last _))) = Tip.bottom n := by
    rw [node_at]; exact ite_eq_right inactive
  rw [normalizeComma,Category.assoc,Category.assoc,d]
  apply nerveEquiv.injective
  exact congrArg Tip.obj eq

set_option maxHeartbeats 400000 in
lemma projectionRestriction {C : SSet.{u+1}} [C.Quasicategory] (p : K n ⟶ C)
    (ht : Terminal (p.app _ (root n))) :
    LimitRestriction (pick n) (outDiagram n ≫ p) := by
  apply limitRestrictionDeform _ _ (normalizeComma n) (restoreFamily n)
  · exact (ev (encode n ≫ arrowFamily (Tip.restore n)) (decode n) 0).trans
      (congrArg (fun z => encode n ≫ z ≫ decode n) (family_source (Tip.restore n)))
  · exact (ev (encode n ≫ arrowFamily (Tip.restore n)) (decode n) 1).trans
      ((congrArg (fun z => encode n ≫ z ≫ decode n) (family_target (Tip.restore n))).trans
        (decode_encode n))
  · unfold restoreFamily
    rw [← Category.assoc,← Category.assoc,fixed_tip,stillPost,Category.assoc,decode_encode,Category.comp_id]
  · intro l x h
    rw [← Category.assoc,NatTrans.comp_app,ConcreteCategory.comp_apply,normalize_last x h]
    exact ht

end GeoVolumeTwo.Mot.Based.Blocks.Regroup

namespace GeoVolumeTwo.Mot.Based.Blocks
theorem productCriterion {C : SSet.{u+1}} [C.Quasicategory] (n : ℕ) (p : K n ⟶ C)
    (ht : Terminal (p.app _ (root n))) :
    RightExtension (toBasic n) ((Basic n).ι ≫ p) ↔ ProductTest n p :=
  Regroup.criterionOfRestriction n p (Regroup.projectionRestriction p ht)
end GeoVolumeTwo.Mot.Based.Blocks

namespace GeoVolumeTwo.MotBlockProductCriterion

/-- Implementation export of the shared discrete product cone test. -/
abbrev ProductTest := @GeoVolumeTwo.Mot.Based.Blocks.ProductTest.{u}

end GeoVolumeTwo.MotBlockProductCriterion
