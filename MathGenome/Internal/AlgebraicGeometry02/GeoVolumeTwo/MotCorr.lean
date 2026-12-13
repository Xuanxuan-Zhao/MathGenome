import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotProduct
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCorr

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.ChowCycleSpecs
open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open Specs.SchemeFoundations.FlatPullbackOnChow (PreservesRelations quotientPull)
open Specs.SchemeFoundations.ChowFirstChernAction (cycleClass)
open scoped TensorProduct AlgebraicGeometry

universe u
noncomputable section
namespace GeoVolumeTwo.MotCorr
open MotProduct

variable {k : Type u} [Field k]

theorem emptyChow (X : Scheme.{u}) [IsNoetherian X] (h : IsEmpty X) (i : ℤ) :
    Subsingleton (ChowQ X i) := by
  have hz (a : ChowQ X i) : a = 0 := by
    induction a using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [ha, hb, add_zero]
    | tmul q a =>
      obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence X i) a
      have hc : c = 0 := by ext x; exact isEmptyElim x.val
      rw [hc, map_zero]
      exact TensorProduct.tmul_zero _ _
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

section Completion
variable {D : Operations k}

theorem splitProjector (A : Motive D) (e : Hom A A)
    (he : D.comp e.val e.val = e.val) : Split A e.val := by
  have h := e.property.1
  have g := e.property.2
  have l : D.comp A.p (A.p - e.val) = A.p - e.val := by rw [map_sub, A.idem, h]
  have r : D.comp (A.p - e.val) A.p = A.p - e.val := by
    rw [map_sub, LinearMap.sub_apply, A.idem, g]
  have u : D.comp e.val (A.p - e.val) = 0 := by rw [map_sub, g, he, sub_self]
  have v : D.comp (A.p - e.val) e.val = 0 := by
    rw [map_sub, LinearMap.sub_apply, h, he, sub_self]
  have hf : D.comp (A.p - e.val) (A.p - e.val) = A.p - e.val := by
    rw [map_sub (D.comp (A.p - e.val)), r, v, sub_zero]
  refine ⟨he, hf, ⟨e.val, he, g⟩, ⟨e.val, h, he⟩,
    ⟨A.p - e.val, hf, r⟩, ⟨A.p - e.val, l, hf⟩,
    rfl, rfl, rfl, rfl, he, hf, u, v, ?_⟩
  change D.comp e.val e.val + D.comp (A.p - e.val) (A.p - e.val) = A.p
  rw [he, hf, add_sub_cancel]

def zeroHom (A B : Motive D) : Hom A B :=
  ⟨0, map_zero _, by rw [map_zero, LinearMap.zero_apply]⟩

theorem completion (H : Laws D) : Completion D where
  corner A B x := by
    constructor
    · intro h
      exact ⟨x, by rw [h.1, h.2]⟩
    · rintro ⟨y, rfl⟩
      constructor
      · rw [← H.assoc, ← H.assoc, A.idem]
      · rw [H.assoc _ B.p B.p, B.idem]
  identity A := ⟨A.idem, A.idem⟩
  closed A B C x y := by
    constructor
    · rw [← H.assoc, x.property.1]
    · rw [H.assoc, y.property.2]
  split := splitProjector
  zero A B h := by
    have l := emptyChow (pair A.variety B.variety)
      (Function.isEmpty (pullback.fst A.variety.p B.variety.p)) (B.variety.dim - (B.twist - A.twist))
    have r := emptyChow (pair B.variety A.variety)
      (Function.isEmpty (pullback.snd B.variety.p A.variety.p)) (A.variety.dim - (A.twist - B.twist))
    exact ⟨⟨⟨⟨zeroHom A B⟩, fun _ => Subtype.ext (l.elim _ _)⟩,
      ⟨⟨zeroHom B A⟩, fun _ => Subtype.ext (r.elim _ _)⟩⟩⟩
end Completion

open SchemeFoundations.ProjectiveMorphismCalculus
open SchemeFoundations.FlatCycleFunctoriality
open private genericDimensionOverFieldExtension pureRelativeDimension_baseChange from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperFlatChowBaseChange
open private flat_generalizing pointDim_add_fiber from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

instance proper (X : Variety k) : IsProper X.p :=
  isProper_of_classicallyProjective _ X.projective

theorem relative (X : Variety k) : PureRelativeDimension X.p X.dim := by
  intro y z hz
  let L := (Spec (.of k)).residueField y
  let i := (Spec (.of k)).fromSpecResidueField y
  let : Algebra k L := (Spec.preimage i).hom.toAlgebra
  have sq : IsPullback (X.p.fiberι y) (X.p.fiberToSpecResidueField y) X.p
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
    change IsPullback _ _ _ (Spec.map (Spec.preimage i))
    rw [Spec.map_preimage]
    exact IsPullback.of_hasPullback _ _
  have hi : Flat i := by
    rw [← Spec.map_preimage i]
    apply HasRingHomProperty.Spec_iff.mpr
    exact inferInstanceAs (Module.Flat k L)
  have : Flat (X.p.fiberι y) := inferInstanceAs (Flat (pullback.fst X.p i))
  rw [genericDimensionOverFieldExtension k L X.p _ _ sq z hz]
  exact X.pure _ (genericMapsToGeneric _ (flat_generalizing _) _ hz)

theorem relFst (X Y : Variety k) : PureRelativeDimension (pullback.fst X.p Y.p) Y.dim :=
  pureRelativeDimension_baseChange (IsPullback.of_hasPullback _ _).flip _ (relative Y)

theorem relSnd (X Y : Variety k) : PureRelativeDimension (pullback.snd X.p Y.p) X.dim :=
  pureRelativeDimension_baseChange (IsPullback.of_hasPullback _ _) _ (relative X)

theorem products (k : Type u) [Field k] : Products k where
  proj X Y := classicallyProjective_comp _ _
    (classicallyProjective_baseChange (IsPullback.of_hasPullback _ _).flip Y.projective) X.projective
  pure X Y := by
    intro z hz
    let f := pullback.fst X.p Y.p
    exact pointDim_add_fiber X.p f z
      (X.pure _ (genericMapsToGeneric f (flat_generalizing _) _ hz))
      (relFst X Y _ _ (asFiber_generic f z hz))

theorem closedGraph {X Y : Variety k} (f : Mor X Y) : IsClosedImmersion (graph f) := by
  have : IsClosedImmersion (graph f ≫ pullback.snd Y.p X.p) := by
    rw [show graph f ≫ pullback.snd Y.p X.p = 𝟙 _ from pullback.lift_snd _ _ _]
    infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.snd Y.p X.p)

abbrev XY (X Y : Variety k) := prod (products k) X Y

theorem sq12 (X Y Z : Variety k) :
    IsPullback (pullback.snd X.p (base Y Z)) (p12 X Y Z)
      (pullback.fst Y.p Z.p) (pullback.snd X.p Y.p) := by
  have h := IsPullback.of_bot' (IsPullback.of_hasPullback X.p (base Y Z)).flip
    (IsPullback.of_hasPullback X.p Y.p).flip
  convert h using 1
  apply pullback.hom_ext <;> simp [p12]

theorem sq13 (X Y Z : Variety k) :
    IsPullback (pullback.snd X.p (base Y Z)) (p13 X Y Z)
      (pullback.snd Y.p Z.p) (pullback.snd X.p Z.p) := by
  have h : IsPullback (pullback.snd X.p (base Y Z)) (pullback.fst X.p (base Y Z))
      (pullback.snd Y.p Z.p ≫ Z.p) X.p := by
    rw [← pullback.condition]
    exact (IsPullback.of_hasPullback _ _).flip
  have u := IsPullback.of_bot' h (IsPullback.of_hasPullback X.p Z.p).flip
  convert u using 1
  apply pullback.hom_ext <;> simp [p13]

instance flat12 (X Y Z : Variety k) : Flat (p12 X Y Z) :=
  MorphismProperty.of_isPullback (sq12 X Y Z) inferInstance
instance proper12 (X Y Z : Variety k) : IsProper (p12 X Y Z) :=
  MorphismProperty.of_isPullback (sq12 X Y Z) inferInstance
instance proper13 (X Y Z : Variety k) : IsProper (p13 X Y Z) :=
  MorphismProperty.of_isPullback (sq13 X Y Z) inferInstance

theorem rel12 (X Y Z : Variety k) : PureRelativeDimension (p12 X Y Z) Z.dim :=
  pureRelativeDimension_baseChange (sq12 X Y Z) _ (relFst Y Z)

section
variable {X Y Z : Variety k}
def push (f : X.space ⟶ Y.space) [IsProper f] (i : ℤ) :
    Chow X.space i →+ Chow Y.space i :=
  (GeoVolumeTwo.Cycles.chowPushExists Y.p f i).exists.choose

theorem lifts (f : X.space ⟶ Y.space) [IsProper f] (i : ℤ) :
    LiftsProperPush f i (push (X := X) (Y := Y) f i) :=
  (GeoVolumeTwo.Cycles.chowPushExists Y.p f i).exists.choose_spec

theorem preserves (f : X.space ⟶ Y.space) [Flat f] [IsProper f] {e : ℕ}
    (h : PureRelativeDimension f e) (i : ℤ) : PreservesRelations f i e h :=
  SchemeFoundations.FlatPullbackOnChow.preservesRelations Y.p f e h i

end

def regrade (S : Scheme.{u}) [IsNoetherian S] {i j : ℤ} (h : i = j) :
    ChowQ S i →ₗ[ℚ] ChowQ S j := h ▸ LinearMap.id

theorem regrade_heq {S : Scheme.{u}} [IsNoetherian S] {i j : ℤ}
    (h : i = j) (x : ChowQ S i) : HEq (regrade S h x) x := by subst j; rfl

def composition {X Y Z : Variety k} {m n l : ℤ} :
    Arrow X Y m n →ₗ[ℚ] Arrow Y Z n l →ₗ[ℚ] Arrow X Z m l := by
  let T := XY X (XY Y Z)
  letI : IsNoetherian (pullback X.p (base Y Z)) := T.noeth
  let i : ℤ := Y.dim - (n - m)
  let j : ℤ := Z.dim - (l - n)
  let a := rationalMap (quotientPull (p12 X Y Z) i _ (rel12 X Y Z)
    (preserves (X := T) (Y := XY X Y) _ (rel12 X Y Z) i))
  let b := rationalMap (quotientPull (pullback.snd X.p (base Y Z)) j _ (relSnd X (XY Y Z))
    (preserves (X := T) (Y := XY Y Z) _ (relSnd X (XY Y Z)) j))
  let d := i + Z.dim + (j + X.dim) - (T.dim : ℤ)
  let c := rationalMap (push (X := T) (Y := XY X Z) (p13 X Y Z) d)
  have hd : d = (Z.dim : ℤ) - (l - m) := by
    change i + Z.dim + (j + X.dim) - ((X.dim + (Y.dim + Z.dim) : ℕ) : ℤ) = _
    dsimp [i,j]
    omega
  let r := (regrade (pair X Z) hd).comp c
  exact LinearMap.mk₂ ℚ (fun x y => r (multiplication T _ _ (a x) (b y)))
    (by intros; simp only [map_add, LinearMap.add_apply])
    (by intros; simp only [map_smul, LinearMap.smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul])

def transposeGraph {X Y : Variety k} (f : Mor X Y) (m : ℤ) : Arrow Y X m m :=
  letI := closedGraph f
  regrade (pair Y X) (by omega : (X.dim : ℤ) = X.dim - (m-m))
    ((1 : ℚ) ⊗ₜ[ℤ] cycleClass _ (closedCycle X.dim (graph f)))

def operations (k : Type u) [Field k] : Operations k :=
  ⟨@composition k _, @transposeGraph k _⟩

theorem graphFormula (k : Type u) [Field k] : GraphFormula (operations k) := by
  intro X Y f
  exact ⟨closedGraph f, fun m => regrade_heq (by omega : (X.dim : ℤ) = X.dim - (m-m)) _⟩

theorem formula (k : Type u) [Field k] :
    Formula (operations k) (products k) multiplication := by
  intro X Y Z
  let T := XY X (XY Y Z)
  refine ⟨flat12 X Y Z, proper13 X Y Z, rel12 X Y Z, relSnd X (XY Y Z),
    preserves (X := T) (Y := XY X Y) _ (rel12 X Y Z),
    preserves (X := T) (Y := XY Y Z) _ (relSnd X (XY Y Z)),
    push (X := T) (Y := XY X Z) (p13 X Y Z), lifts (X := T) (Y := XY X Z) _, ?_⟩
  intro m n l x y
  exact regrade_heq (S := pair X Z) (by change (Y.dim : ℤ) - (n-m) + Z.dim + ((Z.dim : ℤ) - (l-n) + X.dim) - ((X.dim + (Y.dim + Z.dim) : ℕ) : ℤ) = (Z.dim : ℤ) - (l-m); omega) _

theorem good : Good multiplication.{u} :=
  fun V => ⟨laws V, fun _ _ _ _ => extension V, MotProduct.projection V⟩

abbrev Total (X : Variety k) := Σ i : ℤ, ChowQ X.space i

variable {X Y Z W : Variety k}

instance morProper (f : Mor X Y) : IsProper f.val := by
  have : IsProper (f.val ≫ Y.p) := f.property.symm ▸ proper X
  exact IsProper.of_comp _ Y.p

structure Proj (X Y : Variety k) where
  map : Mor X Y
  e : ℕ
  dim : X.dim = Y.dim + e
  flat : Flat map.val
  rel : PureRelativeDimension map.val e

attribute [instance] Proj.flat

def send (f : Mor X Y) (a : Total X) : Total Y :=
  ⟨a.1, rationalMap (push (X := X) (Y := Y) f.val a.1) a.2⟩

def takeBack (f : Proj X Y) (a : Total Y) : Total X :=
  ⟨a.1 + f.e, rationalMap (quotientPull _ _ _ f.rel
    (preserves (X := X) (Y := Y) _ f.rel _)) a.2⟩

def mul (a b : Total X) : Total X :=
  ⟨_, multiplication X _ _ a.2 b.2⟩

def fundamental (X : Variety k) : Total X :=
  ⟨X.dim, (1 : ℚ) ⊗ₜ[ℤ] cycleClass _ (closedCycle X.dim (𝟙 X.space))⟩

theorem comm (a b : Total X) : mul a b = mul b a :=
  Sigma.ext (by dsimp [mul]; omega) ((laws X).comm _ _ _ _)

theorem assoc (a b c : Total X) : mul (mul a b) c = mul a (mul b c) :=
  Sigma.ext (by dsimp [mul]; omega) ((laws X).assoc _ _ _ _ _ _)

theorem unit (a : Total X) : mul (fundamental X) a = a :=
  Sigma.ext (by dsimp [mul, fundamental]; omega) ((laws X).unit _ _)

theorem send_seq (f : Mor X Y) (g : Mor Y Z) (a : Total X) :
    send g (send f a) = send (seq f g) a := by
  have h := SchemeFoundations.ProperPushforwardOnChow.chowPushComp Z.p f.val g.val a.1 _ _
    (lifts (X := X) (Y := Y) f.val _) (lifts (X := Y) (Y := Z) g.val _)
  have eq := push_unique h (lifts (X := X) (Y := Z) (seq f g).val _)
  dsimp only [send]
  rw [← eq]
  exact Sigma.ext rfl (heq_of_eq (DFunLike.congr_fun (GeoVolumeTwo.Cycles.rationalMap_comp
    (push (X := Y) (Y := Z) g.val a.1) (push (X := X) (Y := Y) f.val a.1)).symm a.2))

theorem send_id (a : Total X) : send (ident X) a = a := by
  obtain ⟨i,x⟩ := a
  have eq := push_unique (lifts (X := X) (Y := X) (ident X).val i)
    (SchemeFoundations.ProperPushforwardOnChow.chowPushId _ _)
  dsimp only [send]
  rw [eq]
  congr 1
  induction x using TensorProduct.inductionOn with
  | tmul q a => rfl
  | add x y hx hy => rw [map_add, hx, hy]

theorem baseChange (f : Mor X Y) (g : Proj Z Y) (u : Proj W X) (v : Mor W Z)
    (he : g.e = u.e) (sq : IsPullback u.map.val v.val f.val g.map.val) (a : Total X) :
    takeBack g (send f a) = send v (takeBack u a) := by
  obtain ⟨h,H⟩ := base_change Y.p f.val g.map.val u.map.val v.val sq _ g.rel
  obtain ⟨P,Q,A,B,hp,hq,_,e⟩ := H a.1
  rw [push_unique hp (lifts (X := X) (Y := Y) f.val _),
    push_unique hq (lifts (X := W) (Y := Z) v.val _)] at e
  cases u with
  | mk m d hd hf hr =>
    dsimp only at he
    subst d
    exact Sigma.ext rfl (heq_of_eq (DFunLike.congr_fun e a.2))

theorem pull_mul (f : Proj X Y) (a b : Total Y) :
    takeBack f (mul a b) = mul (takeBack f a) (takeBack f b) := by
  have h := MotProduct.projection X Y _ f.map.property _ f.rel f.dim
    _ _ a.2 b.2 0 (preserves (X := X) (Y := Y) _ f.rel)
    _ (lifts (X := X) (Y := Y) f.map.val)
  exact Sigma.ext (by have := f.dim; dsimp [mul,takeBack]; omega) h.1

theorem push_mul (f : Proj X Y) (a : Total Y) (b : Total X) :
    send f.map (mul (takeBack f a) b) = mul a (send f.map b) := by
  have h := MotProduct.projection X Y _ f.map.property _ f.rel f.dim
    _ _ a.2 0 b.2 (preserves (X := X) (Y := Y) _ f.rel)
    _ (lifts (X := X) (Y := Y) f.map.val)
  exact Sigma.ext (by have := f.dim; dsimp [mul,send,takeBack]; omega) h.2.1

theorem section_mul (f : Proj X Y) (s : Mor Y X) [IsClosedImmersion s.val]
    (hs : s.val ≫ f.map.val = 𝟙 _) (a b : Total Y) :
    mul (takeBack f a) (send s b) = send s (mul a b) := by
  have h := MotProduct.projection X Y _ f.map.property _ f.rel f.dim
    _ _ a.2 b.2 0 (preserves (X := X) (Y := Y) _ f.rel)
    _ (lifts (X := X) (Y := Y) f.map.val)
  exact Sigma.ext (by have := f.dim; dsimp [mul,send,takeBack]; omega)
    (h.2.2 s.val hs _ (lifts (X := Y) (Y := X) s.val))

open private properPush_closedCycle from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GraphCycleOnClopenBlocks

def cycle (X : Variety k) (i : ℤ) (a : Cycles X.space i) : Total X :=
  ⟨i, (1 : ℚ) ⊗ₜ[ℤ] cycleClass _ a⟩

theorem send_fundamental (s : Mor X Y) [IsClosedImmersion s.val] :
    send s (fundamental X) = cycle Y X.dim (closedCycle X.dim s.val) := by
  have h := DFunLike.congr_fun (lifts (X := X) (Y := Y) s.val X.dim)
    (closedCycle X.dim (𝟙 X.space))
  change push (X := X) (Y := Y) s.val X.dim (cycleClass _ _) = cycleClass _ (properPush s.val _ (closedCycle _ (𝟙 X.space))) at h
  simp only [properPush_closedCycle, Category.id_comp] at h
  exact Sigma.ext rfl (heq_of_eq (congrArg (fun a : Chow Y.space X.dim =>
    (1 : ℚ) ⊗ₜ[ℤ] a) h))

theorem take_fundamental (f : Proj X Y) :
    takeBack f (fundamental Y) = fundamental X := by
  have bound : topologicalKrullDim (⊥ : Y.space.IdealSheafData).subscheme ≤ dimBound Y.dim := by
    let i := (⊥ : Y.space.IdealSheafData).subschemeι
    have : IsIso i := by unfold i; infer_instance
    have e : topologicalKrullDim (⊥ : Y.space.IdealSheafData).subscheme = topologicalKrullDim Y.space :=
      i.homeomorph.isHomeomorph.topologicalKrullDim_eq _
    simpa [e,dimBound] using pure_bound Y.pure
  have h := fundamentalCyclePullback Y.p f.map.val _ f.rel _ _ bound
  have h2 := h.trans (congrArg (fun I : X.space.IdealSheafData => closedCycle ((Y.dim : ℤ) + f.e) I.subschemeι) (Scheme.IdealSheafData.comap_bot f.map.val))
  rw [← whole_cycle, ← whole_cycle] at h2
  change cycle X ((Y.dim : ℤ) + f.e) (flatPull _ _ _ f.rel (closedCycle _ (𝟙 Y.space))) = _
  rw [h2]
  change cycle X _ _ = cycle X X.dim (closedCycle _ (𝟙 X.space))
  rw [f.dim, Nat.cast_add]

def together (f : Proj X Y) (g : Proj Y Z) : Proj X Z :=
  ⟨seq f.map g.map, g.e + f.e, by have := g.dim; have := f.dim; omega,
    inferInstanceAs (Flat (f.map.val ≫ g.map.val)),
    pureRelativeDimensionComp _ _ _ _ f.rel g.rel⟩

theorem proj_ext {f g : Proj X Y} (h : f.map.val = g.map.val) : f = g := by
  have he : f.e = g.e := by have := f.dim; have := g.dim; omega
  cases f
  cases g
  cases Subtype.ext h
  cases he
  rfl

theorem class_heq {S : Scheme.{u}} [IsNoetherian S] {i j : ℤ} (e : i = j)
    {a : Cycles S i} {b : Cycles S j} (h : HEq a b) :
    HEq (cycleClass i a) (cycleClass j b) := by
  subst j
  rw [eq_of_heq h]

theorem sum_heq {S : Scheme.{u}} [IsNoetherian S] {i j : ℤ} (e : i = j)
    {a b : ChowQ S i} {c d : ChowQ S j} (h : HEq a c) (g : HEq b d) : HEq (a+b) (c+d) := by
  subst j
  rw [eq_of_heq h, eq_of_heq g]

theorem take_seq (f : Proj X Y) (g : Proj Y Z) (a : Total Z) :
    takeBack f (takeBack g a) = takeBack (together f g) a := by
  obtain ⟨i,x⟩ := a
  have e : i + (g.e : ℤ) + f.e = i + ((together f g).e : ℤ) := by dsimp [together]; omega
  refine Sigma.ext e ?_
  let F := rationalMap (quotientPull _ (i + g.e) _ f.rel (preserves (X := X) (Y := Y) _ f.rel _))
  let G := rationalMap (quotientPull _ i _ g.rel (preserves (X := Y) (Y := Z) _ g.rel _))
  let H := rationalMap (quotientPull _ i _ (together f g).rel (preserves (X := X) (Y := Z) _ (together f g).rel _))
  change HEq (F (G x)) (H x)
  induction x using TensorProduct.inductionOn with
  | tmul q x =>
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (RationalEquivalence Z.space i) x
    have h := cyclePullbackComp Z.p _ _ _ _ f.rel g.rel (together f g).rel i c
    exact rational_heq (X := X.space) e (class_heq e
      ((heq_of_eq h.symm).trans (cast_heq _ _))) q
  | add x y hx hy =>
    rw [map_add, map_add, map_add]
    exact sum_heq e hx hy

def first (X Y : Variety k) : Proj (XY X Y) X :=
  ⟨⟨pullback.fst _ _, rfl⟩, Y.dim, rfl, by dsimp; infer_instance, relFst X Y⟩

def second (X Y : Variety k) : Proj (XY X Y) Y :=
  ⟨⟨pullback.snd _ _, pullback.condition.symm⟩, X.dim, Nat.add_comm _ _,
    by dsimp; infer_instance, relSnd X Y⟩

def lift (X : Variety k) (f : Mor Y Z) : Mor (XY X Y) (XY X Z) :=
  ⟨pullback.lift (pullback.fst X.p Y.p) (pullback.snd X.p Y.p ≫ f.val)
    (by rw [Category.assoc, f.property, pullback.condition]), by
      change _ ≫ pullback.fst X.p Z.p ≫ X.p = _
      rw [pullback.lift_fst_assoc]⟩

theorem liftSquare (X : Variety k) (f : Mor Y Z) :
    IsPullback (pullback.snd X.p Y.p) (lift X f).val f.val (pullback.snd X.p Z.p) := by
  have h : IsPullback (pullback.snd X.p Y.p) (pullback.fst X.p Y.p) (f.val ≫ Z.p) X.p := by
    rw [f.property]; exact (IsPullback.of_hasPullback _ _).flip
  have u := IsPullback.of_bot' h (IsPullback.of_hasPullback X.p Z.p).flip
  convert u using 1
  apply pullback.hom_ext <;> simp [lift]

def along (X : Variety k) (f : Proj Y Z) : Proj (XY X Y) (XY X Z) :=
  ⟨lift X f.map, f.e, by
    change X.dim + Y.dim = X.dim + Z.dim + f.e
    rw [f.dim, Nat.add_assoc],
    MorphismProperty.of_isPullback (liftSquare X f.map) f.flat,
    pureRelativeDimension_baseChange (liftSquare X f.map) _ f.rel⟩

def join (a : Total (XY X Y)) (b : Total (XY Y Z)) : Total (XY X Z) :=
  send (lift X (second Y Z).map)
    (mul (takeBack (along X (first Y Z)) a) (takeBack (second X (XY Y Z)) b))

def tag {m n : ℤ} (a : Arrow X Y m n) : Total (XY X Y) :=
  ⟨Y.dim - (n-m), a⟩

theorem tag_inj {m n : ℤ} {a b : Arrow X Y m n} (h : tag a = tag b) : a = b :=
  eq_of_heq (Sigma.mk.inj h).2

theorem tag_comp {m n l : ℤ} (a : Arrow X Y m n) (b : Arrow Y Z n l) :
    tag ((operations k).comp a b) = join (tag a) (tag b) := by
  refine Sigma.ext ?_ ?_
  · change (Z.dim : ℤ) - (l-m) = (Y.dim : ℤ) - (n-m) + Z.dim +
      ((Z.dim : ℤ) - (l-n) + X.dim) - ((X.dim + (Y.dim + Z.dim) : ℕ) : ℤ)
    omega
  · exact regrade_heq (S := pair X Z) (by change (Y.dim : ℤ) - (n-m) + Z.dim + ((Z.dim : ℤ) - (l-n) + X.dim) - ((X.dim + (Y.dim + Z.dim) : ℕ) : ℤ) = (Z.dim : ℤ) - (l-m); omega) _

def gr (f : Mor X Y) : Mor X (XY Y X) :=
  ⟨graph f, by change _ ≫ pullback.fst Y.p X.p ≫ Y.p = _; rw [pullback.lift_fst_assoc, f.property]⟩

instance grClosed (f : Mor X Y) : IsClosedImmersion (gr f).val := closedGraph f

theorem tag_trans (f : Mor X Y) (m : ℤ) :
    tag ((operations k).trans f m) = send (gr f) (fundamental X) := by
  rw [send_fundamental]
  exact Sigma.ext (by change (X.dim : ℤ) - (m-m) = X.dim; omega)
    ((graphFormula k X Y f).choose_spec m)

def insertGraph (f : Mor Y X) (Z : Variety k) : Mor (XY Y Z) (XY X (XY Y Z)) :=
  gr (seq (first Y Z).map f)

theorem insertSquare (f : Mor Y X) (Z : Variety k) :
    IsPullback (first Y Z).map.val (insertGraph f Z).val (gr f).val (along X (first Y Z)).map.val := by
  have hj : (first Y Z).map.val ≫ (gr f).val =
      (insertGraph f Z).val ≫ (along X (first Y Z)).map.val := by
    apply pullback.hom_ext <;> simp [insertGraph, gr, graph, along, lift]
  apply IsPullback.of_isLimit' ⟨hj⟩
  apply PullbackCone.IsLimit.mk _ (fun c => c.snd ≫ pullback.snd X.p (base Y Z))
  · intro c
    have h := congrArg (fun a => a ≫ pullback.snd X.p Y.p) c.condition
    simpa [gr, graph, along, lift] using h.symm
  · intro c
    apply pullback.hom_ext
    · have h := congrArg (fun a => a ≫ pullback.fst X.p Y.p) c.condition
      have g := congrArg (fun a => a ≫ pullback.snd X.p Y.p) c.condition
      simp [gr, graph, along, lift] at h g
      simp [insertGraph, gr, graph, ← h, g]
    · simp [insertGraph, gr, graph]
  · intro c a ha hb
    simpa [insertGraph, gr, graph] using congrArg (fun b => b ≫ pullback.snd X.p (base Y Z)) hb

theorem sectionProduct (p : Proj X Y) (s : Mor Y X)
    (hs : s.val ≫ p.map.val = 𝟙 _) (a : Total Y) :
    mul (takeBack p a) (send s (fundamental Y)) = send s a := by
  have : IsClosedImmersion (s.val ≫ p.map.val) := by rw [hs]; infer_instance
  have : IsClosedImmersion s.val := IsClosedImmersion.of_comp _ p.map.val
  rw [section_mul p s hs, comm a, unit]

theorem graph_join (f : Mor Y X) (a : Total (XY Y Z)) :
    join (send (gr f) (fundamental Y)) a =
    send (seq (insertGraph f Z) (lift X (second Y Z).map)) a := by
  unfold join
  rw [baseChange (gr f) (along X (first Y Z)) (first Y Z) (insertGraph f Z)
    rfl (insertSquare f Z), take_fundamental, comm,
    sectionProduct _ _ (by simp [insertGraph, gr, graph, second]), send_seq]

theorem join_graph (a : Total (XY X Y)) :
    join a (send (gr (ident Y)) (fundamental Y)) = a := by
  unfold join
  rw [baseChange (gr (ident Y)) (second X (XY Y Y)) (second X Y) (lift X (gr (ident Y)))
    rfl (liftSquare X (gr (ident Y))) , take_fundamental]
  have h : (lift X (gr (ident Y))).val ≫ (along X (first Y Y)).map.val = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [lift, gr, graph, along, first]
  have g : seq (lift X (gr (ident Y))) (lift X (second Y Y).map) = ident (XY X Y) := by
    apply Subtype.ext
    apply pullback.hom_ext <;> simp [lift, gr, graph, second]
  rw [sectionProduct _ _ h, send_seq, g, send_id]

theorem liftPullback (X : Variety k) {U : Variety k}
    {a : Mor U Y} {b : Mor U Z} {c : Mor Y W} {d : Mor Z W}
    (sq : IsPullback a.val b.val c.val d.val) :
    IsPullback (lift X a).val (lift X b).val (lift X c).val (lift X d).val := by
  have H : IsPullback ((lift X a).val ≫ pullback.snd X.p Y.p) (lift X b).val
      c.val ((lift X d).val ≫ pullback.snd X.p W.p) := by
    simpa only [lift, pullback.lift_snd] using (liftSquare X b).paste_horiz sq
  apply H.of_right _ (liftSquare X c)
  apply pullback.hom_ext <;> simp [lift, sq.w]

theorem push_mul_right (f : Proj X Y) (a : Total Y) (b : Total X) :
    mul (send f.map b) a = send f.map (mul b (takeBack f a)) := by
  rw [comm b, push_mul, comm]

set_option maxHeartbeats 1600000 in
theorem join_assoc (a : Total (XY X Y)) (b : Total (XY Y Z)) (c : Total (XY Z W)) :
    join (join a b) c = join a (join b c) := by
  let u := along X (along Y (first Z W))
  let v := along X (second Y (XY Z W))
  let w := along X (along Y (second Z W))
  let r := second X (XY Y (XY Z W))
  have sq : IsPullback u.map.val v.map.val (lift X (second Y Z).map).val
      (along X (first Z W)).map.val :=
    liftPullback X (a := (along Y (first Z W)).map) (b := (second Y (XY Z W)).map)
      (c := (second Y Z).map) (d := (first Z W).map) (liftSquare Y (first Z W).map).flip
  have ea : together u (along X (first Y Z)) = together w (along X (first Y W)) := by
    apply proj_ext
    apply pullback.hom_ext <;> simp [u,w,together,seq,along,lift,first,second]
  have eb : together u (second X (XY Y Z)) = together r (along Y (first Z W)) := by
    apply proj_ext
    exact (liftSquare X (along Y (first Z W)).map).w.symm
  have ec : together v (second X (XY Z W)) = together r (second Y (XY Z W)) := by
    apply proj_ext
    exact (liftSquare X (second Y (XY Z W)).map).w.symm
  have es : seq v.map (lift X (second Z W).map) = seq w.map (lift X (second Y W).map) := by
    apply Subtype.ext
    apply pullback.hom_ext <;> simp [v,w,along,lift,second]
  unfold join
  rw [baseChange _ _ u v.map rfl sq,
    baseChange (lift Y (second Z W).map) (second X (XY Y W)) r w.map rfl
      (liftSquare X (lift Y (second Z W).map)),
    push_mul_right v, ← push_mul w, send_seq, send_seq, es, pull_mul, pull_mul,
    take_seq, take_seq, take_seq, take_seq, take_seq, take_seq, ea, eb, ec, assoc]

theorem join_left (a : Total (XY X Y)) :
    join (send (gr (ident X)) (fundamental X)) a = a := by
  have h : seq (insertGraph (ident X) Y) (lift X (second X Y).map) = ident (XY X Y) := by
    apply Subtype.ext
    apply pullback.hom_ext <;> simp [insertGraph, lift, gr, graph, first, second]
  rw [graph_join, h, send_id]

theorem graph_seq (f : Mor X Y) (g : Mor Y Z) :
    join (send (gr g) (fundamental Y)) (send (gr f) (fundamental X)) =
      send (gr (seq f g)) (fundamental X) := by
  have h : seq (gr f) (seq (insertGraph g X) (lift Z (second Y X).map)) = gr (seq f g) := by
    apply Subtype.ext
    apply pullback.hom_ext <;> simp [insertGraph, lift, gr, graph, first, second]
  rw [graph_join, send_seq, h]

theorem categoryLaws (k : Type u) [Field k] : Laws (operations k) where
  assoc a b c := by
    apply tag_inj
    rw [tag_comp, tag_comp, tag_comp, tag_comp, join_assoc]
  left a := by
    apply tag_inj
    rw [tag_comp, tag_trans, join_left]
  right a := by
    apply tag_inj
    rw [tag_comp, tag_trans, join_graph]
  functorial f g m := by
    apply tag_inj
    rw [tag_comp, tag_trans, tag_trans, tag_trans, graph_seq]

theorem correspondence : Specs.GeoVolumeTwo.MotCorr.correspondenceType.{u} :=
  ⟨multiplication, good, fun k _ =>
    ⟨fun X => emptyChow X.space, products k, operations k, formula k, graphFormula k,
      categoryLaws k, completion (categoryLaws k)⟩⟩


/-- The dimension grading on the product is equivalent to codimension dim X + r. -/
theorem grade (X Y : Variety k) (r : ℤ) :
    (Y.dim : ℤ) - r = ((XY X Y).dim : ℤ) - (X.dim + r) := by
  change _ = ((X.dim + Y.dim : ℕ) : ℤ) - _
  omega

/-- Use successive twists 0, r, r+s to express composition in arbitrary degrees. -/
def gradedComp (X Y Z : Variety k) (r s : ℤ) :
    Corr X Y r →ₗ[ℚ] Corr Y Z s →ₗ[ℚ] Corr X Z (r+s) := by
  suffices ∀ (i j t : ℤ), i = r - 0 → j = r+s-r → t = r+s-0 →
      Corr X Y i →ₗ[ℚ] Corr Y Z j →ₗ[ℚ] Corr X Z t from
    this r s (r+s) (by omega) (by omega) (by omega)
  rintro _ _ _ rfl rfl rfl
  exact @composition k _ X Y Z 0 r (r+s)

structure Source (k : Type u) [Field k] where
  variety : Variety k

structure DegreeZero (k : Type u) [Field k] where
  variety : Variety k

instance : Category.{u} (Source k) where
  Hom A B := Mor A.variety B.variety
  id A := ident A.variety
  comp f g := seq f g
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

instance : Category.{u} (DegreeZero k) where
  Hom A B := Arrow A.variety B.variety 0 0
  id A := (operations k).trans (ident A.variety) 0
  comp f g := (operations k).comp f g
  id_comp f := (categoryLaws k).left f
  comp_id f := (categoryLaws k).right f
  assoc f g h := (categoryLaws k).assoc f g h

def graphFunctor (k : Type u) [Field k] : (Source k)ᵒᵖ ⥤ DegreeZero k where
  obj A := ⟨A.unop.variety⟩
  map {A B} f := (operations k).trans (X := B.unop.variety) (Y := A.unop.variety) f.unop 0
  map_id _ := rfl
  map_comp {A B C} f g := ((categoryLaws k).functorial (X := C.unop.variety)
    (Y := B.unop.variety) (Z := A.unop.variety) g.unop f.unop 0).symm

instance : Category.{u} (Motive (operations k)) where
  Hom A B := Hom A B
  id A := ⟨A.p, A.idem, A.idem⟩
  comp f g := ⟨(operations k).comp f.val g.val,
    (completion (categoryLaws k)).closed _ _ _ f g⟩
  id_comp f := Subtype.ext f.property.1
  comp_id f := Subtype.ext f.property.2
  assoc f g h := Subtype.ext ((categoryLaws k).assoc f.val g.val h.val)

def fullMotive (X : Variety k) (m : ℤ) : Motive (operations k) :=
  ⟨X, m, (operations k).trans (ident X) m, (categoryLaws k).left _⟩

theorem emptyZero (X : Variety k) (h : IsEmpty X.space) (m : ℤ) :
    IsZero (fullMotive X m) where
  unique_to A := ((completion (categoryLaws k)).zero (fullMotive X m) A h).map Prod.fst
  unique_from A := ((completion (categoryLaws k)).zero (fullMotive X m) A h).map Prod.snd

end GeoVolumeTwo.MotCorr
