import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CobarGeometric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CobarCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CobarWindow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CobarChainPage

noncomputable section
open CategoryTheory MonoidalCategory
universe u
namespace IndexGeometry.TOP05.CobarGeometric
open TheoriesSpec AdamsSpec TowerSpec CobarSpec Multiplication Products Cobar
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F F.U} {V : Data D}
  {I : Identification V} {J : Degrees P} {U : Symbols V}
  {M N : Layers V.cpl V.cpl V.cpl}

lemma unique (h : WordProduct.Realizes I J M) (k : WordProduct.Realizes I J N) : M = N := by
  funext p r n l a b ha hb
  ext x y
  subst b
  cases p with
  | negSucc p =>
    have e : x = 0 := @Subsingleton.elim (ULift.{u} (Fin 1)) _ _ _
    rw [e,map_zero,map_zero]
  | ofNat p =>
    cases r with
    | negSucc r =>
      have e : y = 0 := @Subsingleton.elim (ULift.{u} (Fin 1)) _ _ _
      rw [e,map_zero,map_zero]
    | ofNat r =>
      have e : a = ((p+r:ℕ):ℤ) := ha.trans (Nat.cast_add p r).symm
      subst a
      obtain ⟨f,hf,_⟩ := wordRepresentative F I J p n x
      obtain ⟨g,hg,_⟩ := wordRepresentative F I J r l y
      apply (I.iso (p+r) (n+l)).injective
      exact Subtype.ext ((h p r n l x y f g hf hg).trans (k p r n l x y f g hf hg).symm)

variable (B : Pairing V V V J (localMul F) U U U)

lemma origin (h : WordProduct.Realizes I J M) (n l : ℤ) (x : V.cpl.E 0 n) (y : V.cpl.E 0 l) :
    B.raw 0 0 n l 0 (n+l) (by omega) rfl x y = M 0 0 n l 0 (n+l) (by omega) rfl x y := by
  obtain ⟨f,hf,_⟩ := wordRepresentative F I J 0 n x
  obtain ⟨g,hg,_⟩ := wordRepresentative F I J 0 l y
  apply (I.iso 0 (n+l)).injective
  apply Subtype.ext
  have e := h 0 0 n l x y f g hf hg
  simp only [Nat.cast_zero,mul_zero,sign,Even.zero,ite_true] at e
  exact (productAtOrigin I B n l x y f g hf hg).trans e.symm

open Preadditive Limits

section
variable [Preadditive Ho.{u}]

/-- The stage component of a homotopy is invisible one level lower. -/
def Killed (D : Resolution F F.U) {A : Ho.{u}} : (s : ℕ) → (A ⟶ stage F F.U s) → Prop
  | 0, f => f = 0
  | s+1, f => f ≫ step F F.U s (D.localStage s) = 0

lemma Killed.overInput {A : Ho.{u}} {s : ℕ} {f : A ⟶ stage F F.U s}
    (h : Killed D s f) : f ≫ toInput D s = 0 := by
  cases s with
  | zero => rw [show f = 0 from h,zero_comp]
  | succ s =>
    change f ≫ step F F.U s (D.localStage s) = 0 at h
    rw [toInput,← Category.assoc,h,zero_comp]

lemma Killed.leftStep {A : Ho.{u}} {s a : ℕ} {f : A ⟶ stage F F.U s}
    (h : Killed D s f) (e : s = a+1) :
    f ≫ eqToHom (congrArg (stage F F.U) e) ≫ step F F.U a (D.localStage _) = 0 := by
  subst s
  rw [eqToHom_refl,Category.id_comp]
  exact h

abbrev Projection (F : Fiber P R) (p r : ℕ) : smash P (stage F F.U p) (stage F F.U r) ⟶
    smash P (layer F F.U p) (layer F F.U r) :=
  letI := P.derived
  insert P R (stage F F.U p) ⊗ₘ insert P R (stage F F.U r)

variable (t : ∀ p r, smash P (layer F F.U p) (layer F F.U r) ⟶ stage F F.U (p+r))
  (ht : ∀ p r, Killed D (p+r) (t p r))
  (hz : ∀ p, step F F.U p (D.localStage p) ≫ insert P R (stage F F.U p) = 0)
  (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
  (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)


lemma Killed.boundary [∀ j : ℤ, (homotopy.{u} j).Additive]
    {A : Ho.{u}} {s : ℕ} {f : A ⟶ stage F F.U s}
    (h : Killed D s f) (V : Data D) (n : ℤ) (x : group A (-n)) :
    Couples.B V.cpl 1 s n
      ((homotopy (-n)).map (f ≫ insert P R (stage F F.U s)) x) := by
  cases s with
  | zero =>
    rw [show f = 0 from h,zero_comp,Functor.map_zero]
    refine ⟨0,?_,map_zero _⟩
    change Couples.Down V.cpl n (-1) 0 0 0
    have a := Couples.Down.step (a := -1) (Couples.Down.refl (C := V.cpl) (n := n) 0 0)
    rw [map_zero] at a
    exact a
  | succ s =>
    let y : V.cpl.D (s+1:ℕ) n := (homotopy (-n)).map f x
    have z : Couples.i V.cpl s n y = 0 := by
      change (homotopy (-n)).map (step F F.U s (D.localStage s)) ((homotopy (-n)).map f x) = 0
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp,
        show f ≫ step F F.U s (D.localStage s) = 0 from h,Functor.map_zero]
      rfl
    refine ⟨y,?_,?_⟩
    · rw [show ((s+1:ℕ):ℤ)-(1:ℕ) = (s:ℤ) by omega,← z]
      exact Couples.Down.step (Couples.Down.refl _ _)
    · rw [Functor.map_comp,ConcreteCategory.comp_apply]
      rfl

include ht in
lemma sameClasses [∀ j : ℤ, (homotopy.{u} j).Additive]
    (q : ∀ p r, smash P (layer F F.U p) (layer F F.U r) ⟶ layer F F.U (p+r))
    (ev : letI := P.derived
          ∀ (p r : ℕ) (n l : ℤ) (f : J.S (-n) ⟶ layer F F.U p) (g : J.S (-l) ⟶ layer F F.U r),
            M p r n l (p+r : ℕ) (n+l) (by omega) rfl
              ((homotopy _).map f (J.a _)) ((homotopy _).map g (J.a _)) =
              (homotopy _).map ((f ⊗ₘ g) ≫ q p r) (J.test n l))
    (residual : letI := P.derived
          ∀ (p r : ℕ) (n l : ℤ) (f : J.S (-n) ⟶ layer F F.U p) (g : J.S (-l) ⟶ layer F F.U r),
            Couples.Z V.cpl 1 p n ((homotopy _).map f (J.a _)) →
            Couples.Z V.cpl 1 r l ((homotopy _).map g (J.a _)) →
            (f ⊗ₘ g) ≫ (B.layerMap p r - q p r) =
              (f ⊗ₘ g) ≫ t p r ≫ insert P R (stage F F.U (p+r))) :
    ∀ p r n l a b ha hb x y, Couples.Z V.cpl 1 p n x → Couples.Z V.cpl 1 r l y →
      Couples.B V.cpl 1 a b (B.raw p r n l a b ha hb x y - M p r n l a b ha hb x y) := by
  let := P.derived
  intro p r n l a b ha hb x y hx hy
  subst b
  cases p with
  | negSucc p =>
    have e : x = 0 := @Subsingleton.elim (ULift.{u} (Fin 1)) _ _ _
    rw [e,map_zero,map_zero,sub_self]
    exact Couples.Bzero
  | ofNat p =>
    cases r with
    | negSucc r =>
      have e : y = 0 := @Subsingleton.elim (ULift.{u} (Fin 1)) _ _ _
      rw [e,map_zero,map_zero,sub_self]
      exact Couples.Bzero
    | ofNat r =>
      have e : a = ((p+r:ℕ):ℤ) := ha.trans (Nat.cast_add p r).symm
      subst a
      obtain ⟨f,rfl⟩ := (J.universal (-n) (layer F F.U p)).surjective x
      obtain ⟨g,rfl⟩ := (J.universal (-l) (layer F F.U r)).surjective y
      have v := (ht p r).boundary V (n+l) ((homotopy _).map (f ⊗ₘ g) (J.test n l))
      erw [← ConcreteCategory.comp_apply,← Functor.map_comp,← residual p r n l f g hx hy,
          comp_sub,Functor.map_sub] at v
      erw [B.onLayers p r n l f g,ev p r n l f g]
      exact v

include ht hz al ar in
lemma adjustStages
    (q : ∀ p r, smash P (layer F F.U p) (layer F F.U r) ⟶ layer F F.U (p+r))
    (sq : ∀ p r, Projection F p r ≫ (B.layerMap p r - q p r) =
      Projection F p r ≫ t p r ≫ insert P R (stage F F.U (p+r))) :
    ∀ (_ : q 0 0 = B.layerMap 0 0),
      ∃ T : TowerRealizationSpec.Pair D D D (localMul F), T.q = q := by
  intro first
  let := P.derived
  have l (p r : ℕ) : step F F.U p (D.localStage p) ▷ stage F F.U r ≫ Projection F p r = 0 := by
    unfold Projection
    rw [MonoidalCategory.tensorHom_def,← comp_whiskerRight_assoc,hz]
    rw [show (0 : stage F F.U (p+1) ⟶ layer F F.U p) ▷ stage F F.U r = 0 from
      (tensorRight _).map_zero _ _,zero_comp]
  have k (p r : ℕ) : stage F F.U p ◁ step F F.U r (D.localStage r) ≫ Projection F p r = 0 := by
    unfold Projection
    rw [MonoidalCategory.tensorHom_def',← whiskerLeft_comp_assoc,hz]
    rw [show stage F F.U p ◁ (0 : stage F F.U (r+1) ⟶ layer F F.U r) = 0 from
      (tensorLeft _).map_zero _ _,zero_comp]
  refine ⟨{
    q := q
    w := fun p r => B.w p r - Projection F p r ≫ t p r
    «over» := ?_
    left := ?_
    right := ?_
    square := ?_
    initial := first.trans B.first },rfl⟩
  · intro p r
    rw [sub_comp,B.over,Category.assoc,(ht p r).overInput,comp_zero,sub_zero]
  · intro p r
    dsimp only [TowerRealizationSpec.down]
    rw [comp_sub,← Category.assoc,l,zero_comp,sub_zero,B.left,sub_comp,Category.assoc,
      (ht (p+1) r).leftStep (Nat.succ_add p r),comp_zero,sub_zero]
  · intro p r
    dsimp only [TowerRealizationSpec.down]
    have e : t p (r+1) ≫ step F F.U (p+r) (D.localStage _) = 0 := ht p (r+1)
    rw [comp_sub,← Category.assoc,k,zero_comp,sub_zero,B.right,sub_comp,Category.assoc,
      e,comp_zero,sub_zero]
  · intro p r
    have e := sq p r
    rw [comp_sub] at e
    change Projection F p r ≫ q p r = _
    rw [sub_comp,Category.assoc,← B.square,← e,sub_sub_cancel]
end
namespace Cochain
section
variable {C : Type*} [Category* C] [Preadditive C]

/-- The input complex becomes contractible after applying L in positive
degrees. Only a right inverse to the unit on each output object is needed. -/
structure SplitSource (A : ℕ → C) (d : ∀ n, A n ⟶ A (n+1)) (L : C ⥤ C) where
  s : ∀ n, L.obj (A (n+1)) ⟶ L.obj (A n)
  split : ∀ n, s n ≫ L.map (d n) + L.map (d (n+1)) ≫ s (n+1) = 𝟙 _

variable {A T : ℕ → C} {d : ∀ n, A n ⟶ A (n+1)} {L : C ⥤ C} [L.Additive]
  (S : SplitSource A d L) (η : 𝟭 C ⟶ L)
  (ρ : ∀ n, L.obj (T n) ⟶ T n) (unit : ∀ n, η.app (T n) ≫ ρ n = 𝟙 _)
  (δ : ∀ n, T n ⟶ T (n+1)) (f : ∀ n, A n ⟶ T n)

def homotopy : ∀ n, A (n+1) ⟶ T n
  | 0 => 0
  | n+1 => η.app _ ≫ S.s (n+1) ≫
      L.map (f (n+1) - homotopy n ≫ δ n) ≫ ρ (n+1)

include unit in
lemma factorResidual (n : ℕ) (v : A (n+1) ⟶ T (n+1)) (h : d n ≫ v = 0) :
    d (n+1) ≫ η.app _ ≫ S.s (n+1) ≫ L.map v ≫ ρ (n+1) = v := by
  have a : L.map (d (n+1)) ≫ S.s (n+1) ≫ L.map v = L.map v := by
    have e := congrArg (fun g => g ≫ L.map v) (S.split n)
    rwa [add_comp,Category.assoc,← L.map_comp,h,L.map_zero,comp_zero,
      zero_add,Category.assoc,Category.id_comp] at e
  rw [← Category.assoc,show d (n+1) ≫ η.app _ = _ from η.naturality (d (n+1)),
    Category.assoc,← Category.assoc (S.s _),← Category.assoc (L.map _),
    a,← Category.assoc,← η.naturality,Category.assoc,unit,Category.comp_id]
  rfl

include unit in
lemma compare (z : f 0 = 0) (chain : ∀ n, d n ≫ f (n+1) = f n ≫ δ n)
    (sq : ∀ n, δ n ≫ δ (n+1) = 0) (n : ℕ) :
    f (n+1) = homotopy S η ρ δ f n ≫ δ n +
      d (n+1) ≫ homotopy S η ρ δ f (n+1) := by
  induction n with
  | zero =>
    simp only [homotopy,zero_comp,zero_add,sub_zero]
    exact (factorResidual S η ρ unit 0 _ (by rw [chain,z,zero_comp])).symm
  | succ n ih =>
    have h : d (n+1) ≫ (f (n+2) - homotopy S η ρ δ f (n+1) ≫ δ (n+1)) = 0 := by
      rw [comp_sub,chain,ih,add_comp,Category.assoc,sq,comp_zero,zero_add,
        Category.assoc,sub_self]
    rw [homotopy.eq_2 S η ρ δ f (n+1),factorResidual S η ρ unit (n+1) _ h,add_sub_cancel]
end

section
variable {C : Type*} [Category* C] [Preadditive C]
  {L : C ⥤ C} {X A : ℕ → C}
  {i : ∀ n, X n ⟶ A n} {b : ∀ n, A n ⟶ X (n+1)}
  {r : ∀ n, L.obj (A n) ⟶ L.obj (X n)}

/-- Contract a resolution from splittings of its individual triangles. -/
def ofTriangles (Q : ∀ n, Complement (L.map (i n)) (r n) (L.map (b n))) :
    SplitSource A (fun n => b n ≫ i (n+1)) L where
  s n := r (n+1) ≫ (Q n).s
  split n := by
    rw [L.map_comp,L.map_comp,Category.assoc,← Category.assoc (Q n).s,
        (Q n).sb,Category.id_comp,Category.assoc,← Category.assoc (L.map (i _)),
        (Q (n+2)).ir,Category.id_comp,(Q (n+1)).sum]
end

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  {E X A Z : C} {i : X ⟶ A} {b : A ⟶ Z} {r : E ⊗ A ⟶ E ⊗ X}

def shiftedRetraction (r : E ⊗ A ⟶ E ⊗ X) (Y : C) :
    E ⊗ A ⊗ Y ⟶ E ⊗ X ⊗ Y :=
  (α_ E A Y).inv ≫ r ▷ Y ≫ (α_ E X Y).hom

def tensorSplit (Q : Complement (E ◁ i) r (E ◁ b))
    (Y : C) [(tensorRight Y).Additive] :
    Complement (E ◁ (i ▷ Y)) (shiftedRetraction r Y) (E ◁ (b ▷ Y)) := by
  refine (Q.map (tensorRight Y)).transport (α_ E X Y).symm (α_ E A Y).symm
    (α_ E Z Y).symm ?_ ?_ ?_
  · exact associator_inv_naturality_middle E i Y
  · rw [shiftedRetraction,Category.assoc,Category.assoc,Iso.symm_hom,Iso.hom_inv_id,Category.comp_id]
    rfl
  · exact associator_inv_naturality_middle E b Y
end

section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X T : Ho.{u}} {D : Resolution F X} {V : Data D}
  [Preadditive Ho.{u}] (W : Boundaries V T)
  (S : ℕ → Ho.{u}) (e : ∀ n, smash P T (S n) ≅ S (n+1))

def suspendedEdge (n : ℕ) :
    smash P (layer F X n) (S n) ⟶ smash P (stage F X (n+1)) (S (n+1)) :=
  letI := P.derived
  (W.a n) ▷ S n ≫ (α_ (stage F X (n+1)) T (S n)).hom ≫ stage F X (n+1) ◁ (e n).hom

def suspendedInsert (F : Fiber P R) (X : Ho.{u}) (S : ℕ → Ho.{u}) (n : ℕ) :=
  right P (insert P R (stage F X n)) (S n)

lemma splitEdge (n : ℕ) : letI := P.derived
    Nonempty (Complement (E ◁ insert P R (stage F X n))
      (foldAt P E R (stage F X n) 0 (Fin.last 0)) (E ◁ W.a n)) := by
  let := P.derived
  have Q := (W.split n).move (α_ E (stage F X (n+1)) T)
  change Complement (E ◁ insert P R (stage F X n)) _
    ((E ◁ W.a n ≫ (α_ E (stage F X (n+1)) T).inv) ≫ (α_ E (stage F X (n+1)) T).hom) at Q
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id] at Q
  exact ⟨Q⟩

def contraction (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive) :
    letI := P.derived
    SplitSource (fun n => smash P (layer F X n) (S n))
      (fun n => suspendedEdge W S e n ≫ suspendedInsert F X S (n+1)) (tensorLeft E) := by
  letI := P.derived
  have Q (n : ℕ) : Nonempty (Complement (E ◁ suspendedInsert F X S n)
      (shiftedRetraction (E := E) (X := stage F X n) (A := layer F X n)
        (foldAt P E R (stage F X n) 0 (Fin.last 0)) (S n))
      (E ◁ suspendedEdge W S e n)) := by
    let := ar (S n)
    let z := (α_ (stage F X (n+1)) T (S n)) ≪≫ (tensorLeft (stage F X (n+1))).mapIso (e n)
    have h := (tensorSplit (splitEdge W n).some (S n)).move ((tensorLeft E).mapIso z)
    unfold suspendedEdge
    rw [whiskerLeft_comp]
    exact ⟨h⟩
  exact ofTriangles (X := fun n => smash P (stage F X n) (S n))
    (b := suspendedEdge W S e) (i := suspendedInsert F X S)
    (r := fun n => shiftedRetraction (E := E) (X := stage F X n) (A := layer F X n)
      (foldAt P E R (stage F X n) 0 (Fin.last 0)) (S n)) (fun n => (Q n).some)
end
end Cochain
section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X T : Ho.{u}} {D : Resolution F X} {V : Data D}
  [Preadditive Ho.{u}] (W : Boundaries V T)

def layerDifferential (p : ℕ) :
    layer F X p ⟶ smash P (layer F X (p+1)) T :=
  W.a p ≫ right P (insert P R (stage F X (p+1))) T

lemma cycleDifferential [∀ j : ℤ, (homotopy.{u} j).Additive] (J : Degrees P)
    (p : ℕ) (n : ℤ) (f : J.S (-n) ⟶ layer F X p)
    (h : Couples.Z V.cpl 1 p n ((homotopy _).map f (J.a _))) :
    f ≫ layerDifferential W p = 0 := by
  obtain ⟨y,hy⟩ := h
  have k := hy.split (b := (p:ℤ)+1) (by omega)
  have z := (Couples.ij _).mpr ⟨_,k.diag⟩
  apply (J.universal (-n) _).injective
  dsimp only
  let H := W.down (-n) (-(n+1)) (by omega)
  apply (H.e _).injective
  erw [Functor.map_zero,layerDifferential,Functor.map_comp,Functor.map_comp,
    ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,H.natural]
  change _ = H.e _ 0
  rw [map_zero]
  unfold H
  rw [W.realizes]
  exact z
end

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  {A B X Y X' Y' Z : C}

lemma restrictHomotopy (f : A ⟶ X) (g : B ⟶ Y)
    (d : X ⟶ X') (e : Y ⟶ Y') (l : X' ⊗ Y ⟶ Z) (r : X ⊗ Y' ⟶ Z)
    [(tensorRight Y).Additive] [(tensorLeft X).Additive]
    (v t : X ⊗ Y ⟶ Z) (h : v = t + d ▷ Y ≫ l + X ◁ e ≫ r)
    (hf : f ≫ d = 0) (hg : g ≫ e = 0) :
    (f ⊗ₘ g) ≫ v = (f ⊗ₘ g) ≫ t := by
  have x : (f ⊗ₘ g) ≫ d ▷ Y ≫ l = 0 := by
    rw [MonoidalCategory.tensorHom_def',Category.assoc,← comp_whiskerRight_assoc,hf,
      show (0 : A ⟶ X') ▷ Y = 0 from (tensorRight Y).map_zero _ _,zero_comp,comp_zero]
  have y : (f ⊗ₘ g) ≫ X ◁ e ≫ r = 0 := by
    rw [MonoidalCategory.tensorHom_def,Category.assoc,← whiskerLeft_comp_assoc,hg,
      show X ◁ (0 : B ⟶ Y') = 0 from (tensorLeft X).map_zero _ _,zero_comp,comp_zero]
  rw [h,comp_add,comp_add,x,y,add_zero,add_zero]
end
namespace Cochain
section
variable {C : Type*} [Category* C] [Preadditive C]

/-- Signed horizontal and vertical arrows of the total source. -/
structure Grid (A : ℕ → ℕ → C) where
  x : ∀ p r, A p r ⟶ A (p+1) r
  y : ∀ p r, A p r ⟶ A p (r+1)

namespace Grid
variable {A : ℕ → ℕ → C} (G : Grid A)

/-- Only the zeroth column needs a vertical contraction. -/
structure Split where
  s : ∀ p r, A (p+1) r ⟶ A p r
  t : ∀ r, A 0 (r+1) ⟶ A 0 r
  row : ∀ p r, s p r ≫ G.x p r + G.x (p+1) r ≫ s (p+1) r = 𝟙 _
  col : ∀ r, t r ≫ G.y 0 r + G.y 0 (r+1) ≫ t (r+1) = 𝟙 _
  slide : ∀ p r, G.y (p+1) r ≫ s p (r+1) = -(s p r ≫ G.y p r)
  square : ∀ r, G.x 0 r ≫ G.y 1 r = -(G.y 0 r ≫ G.x 0 (r+1))
  zero : ∀ r, G.x 0 r ≫ G.x 1 r = 0

abbrev Family (A : ℕ → ℕ → C) (Z : C) := ∀ p r, A p r ⟶ Z

def pre {Z : C} (v : Family A Z) : Family A Z :=
  fun p r => G.x p r ≫ v (p+1) r + G.y p r ≫ v p (r+1)

variable {G} (S : G.Split) {Z : C} (v : Family A Z)
def Split.rem (r : ℕ) : A 0 r ⟶ Z := v 0 r - G.x 0 r ≫ S.s 0 r ≫ v 0 r

def Split.lift : Family A Z
  | 0, 0 => 0
  | 0, r+1 => S.t r ≫ S.rem v r
  | p+1, r => S.s p r ≫ v p r

lemma Split.closed (r : ℕ) (h : G.pre v 0 r = 0) :
    G.y 0 r ≫ S.rem v (r+1) = 0 := by
  have e : G.y 0 r ≫ v 0 (r+1) = -(G.x 0 r ≫ v 1 r) :=
    eq_neg_of_add_eq_zero_right h
  have w : G.x 0 r ≫ S.s 0 r ≫ G.x 0 r = G.x 0 r := by
    rw [eq_sub_iff_add_eq.mpr (S.row 0 r),comp_sub,Category.comp_id,← Category.assoc,
      S.zero,zero_comp,sub_zero]
  rw [Split.rem,comp_sub,← Category.assoc (G.y _ _),← neg_eq_iff_eq_neg.mpr (S.square r)]
  rw [neg_comp,Category.assoc,← Category.assoc (G.y 1 r),S.slide,neg_comp,Category.assoc,comp_neg,neg_neg,
    e,comp_neg,comp_neg,← Category.assoc (S.s _ _),← Category.assoc (G.x _ _),w,sub_self]

lemma Split.factor (n : ℕ) (h : ∀ p r, p+r = n → G.pre v p r = 0) :
    ∀ p r, p+r = n+1 → G.pre (S.lift v) p r = v p r := by
  intro p r e
  cases p with
  | zero =>
    cases r with
    | zero => omega
    | succ r =>
      have a := S.closed v r (h 0 r (by omega))
      have b := congrArg (fun f => f ≫ S.rem v (r+1)) (S.col r)
      rw [add_comp,Category.assoc,a,comp_zero,zero_add,Category.assoc,Category.id_comp] at b
      rw [pre,Split.lift,Split.lift,b,Split.rem,add_sub_cancel]
  | succ p =>
    have a : G.y p r ≫ v p (r+1) = -(G.x p r ≫ v (p+1) r) :=
      eq_neg_of_add_eq_zero_right (h p r (by omega))
    have b := congrArg (fun f => f ≫ v (p+1) r) (S.row p r)
    rw [add_comp,Category.assoc,Category.assoc,Category.id_comp] at b
    rw [pre,Split.lift,Split.lift,← Category.assoc (G.y _ _),S.slide,neg_comp,
      Category.assoc,a,comp_neg,neg_neg,add_comm (G.x (p+1) r ≫ _),b]

variable (G) (L : C ⥤ C) [L.Additive]
def map : Grid (fun p r => L.obj (A p r)) where
  x p r := L.map (G.x p r)
  y p r := L.map (G.y p r)

variable {G L} (K : (G.map L).Split) (η : 𝟭 C ⟶ L)

def primitive (ρ : L.obj Z ⟶ Z) : Family A Z :=
  fun p r => η.app _ ≫ K.lift (fun i j => L.map (v i j)) p r ≫ ρ

lemma exact (ρ : L.obj Z ⟶ Z) (unit : η.app Z ≫ ρ = 𝟙 _)
    (n : ℕ) (h : ∀ p r, p+r = n → G.pre v p r = 0)
    (p r : ℕ) (e : p+r = n+1) : G.pre (primitive v K η ρ) p r = v p r := by
  have a := K.factor (fun i j => L.map (v i j)) n (by
    intro i j w
    change L.map (G.x i j) ≫ _ + L.map (G.y i j) ≫ _ = _
    have eq := h i j w
    unfold pre at eq
    rw [← L.map_comp,← L.map_comp,← L.map_add,eq,L.map_zero]) p r e
  have nat {B D : C} (u : B ⟶ D) (k : L.obj D ⟶ L.obj Z) :
      u ≫ η.app D ≫ k ≫ ρ = η.app B ≫ (L.map u ≫ k) ≫ ρ := by
    rw [← Category.assoc,show u ≫ η.app D = _ from η.naturality u,Category.assoc,Category.assoc]
  unfold pre primitive
  rw [nat,nat,← comp_add,← add_comp]
  unfold pre at a
  dsimp only [map] at a
  erw [a,← Category.assoc,← η.naturality,Category.assoc,unit,Category.comp_id]
  rfl

variable {T : ℕ → C} (ρ : ∀ n, L.obj (T n) ⟶ T n)
    (δ : ∀ n, T n ⟶ T (n+1)) (f : ∀ n, Family A (T n))

def correction : ∀ n, Family A (T n)
  | 0 => fun _ _ => 0
  | n+1 => primitive (fun p r => f (n+1) p r - correction n p r ≫ δ n) K η (ρ (n+1))

/-- A comparison homotopy on the tensor grid. The equation on f is
required only on its own diagonal, so no transports enter the recursion. -/
lemma comparison (unit : ∀ n, η.app (T n) ≫ ρ n = 𝟙 _)
    (sq : ∀ n, δ n ≫ δ (n+1) = 0) (z : f 0 0 0 = 0)
    (chain : ∀ n p r, p+r = n → G.pre (f (n+1)) p r = f n p r ≫ δ n)
    (n : ℕ) : ∀ p r, p+r = n+1 →
      f (n+1) p r = correction K η ρ δ f n p r ≫ δ n +
        G.pre (correction K η ρ δ f (n+1)) p r := by
  induction n with
  | zero =>
    intro p r e
    simp only [correction,zero_comp,zero_add,sub_zero]
    refine (exact _ K η _ (unit 1) 0 ?_ p r e).symm
    intro i j h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    rw [chain 0 0 0 rfl,z,zero_comp]
  | succ n ih =>
    intro p r e
    let u := correction K η ρ δ f (n+1)
    have a : ∀ i j, i+j = n+1 →
        G.pre (fun i j => f (n+2) i j - u i j ≫ δ (n+1)) i j = 0 := by
      intro i j hij
      have b := chain (n+1) i j hij
      rw [ih i j hij,add_comp,Category.assoc,sq,comp_zero,zero_add] at b
      unfold pre at *
      rw [comp_sub,comp_sub,sub_add_sub_comm,b,add_comp,Category.assoc,Category.assoc,sub_self]
    rw [correction.eq_2 K η ρ δ f (n+1),exact _ K η _ (unit _) _ a p r e,add_sub_cancel]
end Grid
section
variable {A : ℕ → C} {d : ∀ n, A n ⟶ A (n+1)} {L : C ⥤ C}
  (S : SplitSource A d L)

lemma SplitSource.move (F : C ⥤ C) [F.Additive] {B : ℕ → C}
    (b : ∀ n, B n ⟶ B (n+1)) (e : ∀ n, B n ≅ F.obj (L.obj (A n)))
    (nat : ∀ n, b n ≫ (e (n+1)).hom = (e n).hom ≫ F.map (L.map (d n))) (n : ℕ) :
    ((e (n+1)).hom ≫ F.map (S.s n) ≫ (e n).inv) ≫ b n +
      b (n+1) ≫ (e (n+2)).hom ≫ F.map (S.s (n+1)) ≫ (e (n+1)).inv = 𝟙 _ := by
  apply (cancel_mono (e (n+1)).hom).mp
  rw [add_comp,Category.assoc,Category.assoc,Category.assoc,nat,
    Iso.inv_hom_id_assoc,Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id,
    Category.comp_id,← Category.assoc (b _),nat,Category.assoc,
    ← comp_add,← F.map_comp,← F.map_comp,← F.map_add,S.split,F.map_id,
    Category.comp_id,Category.id_comp]
end

section
open BraidedCategory
variable [MonoidalCategory C] [BraidedCategory C]
  {A : ℕ → C} (d : ∀ n, A n ⟶ A (n+1)) {E : C}

def tensorGrid : Grid (fun p r => A p ⊗ A r) where
  x p r := (-1:ℤ)^r • (d p ▷ A r)
  y p r := A p ◁ d r

variable {d} (S : SplitSource A d (tensorLeft E))

def along (n : ℕ) (Y : C) : E ⊗ A (n+1) ⊗ Y ⟶ E ⊗ A n ⊗ Y :=
  (α_ E (A (n+1)) Y).inv ≫ (S.s n) ▷ Y ≫ (α_ E (A n) Y).hom

omit [BraidedCategory C] in
lemma alongNat (n : ℕ) {X Y : C} (g : X ⟶ Y) :
    E ◁ (A (n+1) ◁ g) ≫ along S n Y = along S n X ≫ E ◁ (A n ◁ g) := by
  erw [along,along,associator_inv_naturality_right_assoc,whisker_exchange_assoc,
    Category.assoc,Category.assoc,← associator_naturality_right]
  rfl

def acrossIso (Y : C) (n : ℕ) :
    E ⊗ Y ⊗ A n ≅ (E ⊗ A n) ⊗ Y :=
  (tensorLeft E).mapIso (β_ Y (A n)) ≪≫ (α_ E (A n) Y).symm

omit [Preadditive C] in
lemma acrossNat (Y : C) (n : ℕ) :
    E ◁ (Y ◁ d n) ≫ (acrossIso (E := E) (A := A) Y (n+1)).hom =
      (acrossIso (E := E) (A := A) Y n).hom ≫ (E ◁ d n) ▷ Y := by
  change E ◁ (Y ◁ d n) ≫ E ◁ (β_ Y (A (n+1))).hom ≫ (α_ _ _ _).inv =
    (E ◁ (β_ Y (A n)).hom ≫ (α_ _ _ _).inv) ≫ _
  rw [← whiskerLeft_comp_assoc,braiding_naturality_right,whiskerLeft_comp,
    Category.assoc,associator_inv_naturality_middle,Category.assoc]

omit [MonoidalCategory C] [BraidedCategory C] in
lemma signCancel {X Y Z : C} (n : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((-1:ℤ)^n • f) ≫ ((-1:ℤ)^n • g) = f ≫ g := by
  rw [zsmul_comp,comp_zsmul,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

variable [(tensorLeft E).Additive] [∀ Y : C, (tensorRight Y).Additive]
omit [BraidedCategory C] [(tensorLeft E).Additive] in
lemma alongSplit (Y : C) (n : ℕ) :
    along S n Y ≫ E ◁ (d n ▷ Y) + E ◁ (d (n+1) ▷ Y) ≫ along S (n+1) Y = 𝟙 _ :=
  S.move (tensorRight Y) (B := fun i => E ⊗ A i ⊗ Y) (fun i => E ◁ (d i ▷ Y))
    (fun i => (α_ E (A i) Y).symm) (fun i => associator_inv_naturality_middle E (d i) Y) n

def tensorContraction (sq : ∀ n, d n ≫ d (n+1) = 0) :
    ((tensorGrid d).map (tensorLeft E)).Split where
  s p r := (-1:ℤ)^r • along S p (A r)
  t r := (acrossIso (A := A) (E := E) (A 0) (r+1)).hom ≫
    (tensorRight (A 0)).map (S.s r) ≫ (acrossIso (A := A) (E := E) (A 0) r).inv
  row p r := by
    dsimp only [tensorGrid,Grid.map]
    rw [Functor.map_zsmul,Functor.map_zsmul,signCancel,signCancel]
    exact alongSplit S _ _
  col r :=
    S.move (tensorRight (A 0)) (B := fun i => E ⊗ A 0 ⊗ A i)
      (fun i => E ◁ (A 0 ◁ d i)) (acrossIso (A 0)) (acrossNat (A 0)) r
  slide p r := by
    change E ◁ (A (p+1) ◁ d r) ≫ _ = -(_ ≫ E ◁ (A p ◁ d r))
    rw [pow_succ,mul_neg_one,neg_smul,comp_neg,comp_zsmul,alongNat,zsmul_comp]
  square r := by
    dsimp only [Grid.map,tensorGrid]
    rw [← Functor.map_comp,← Functor.map_comp,pow_succ,mul_neg_one,neg_smul,
      comp_neg,comp_zsmul,zsmul_comp,whisker_exchange,Functor.map_neg,neg_neg]
  zero r := by
    dsimp only [Grid.map,tensorGrid]
    rw [← Functor.map_comp,signCancel,← comp_whiskerRight,sq,
      show (0 : A 0 ⟶ A 2) ▷ A r = 0 from (tensorRight (A r)).map_zero _ _,Functor.map_zero]
end

section
variable [MonoidalCategory C] {A : ℕ → C} (d : ∀ n, A n ⟶ A (n+1))

abbrev Operation (A : ℕ → C) := ∀ n, Grid.Family (fun p r => A p ⊗ A r) (A n)

def Chain (f : Operation A) : Prop :=
  ∀ n p r, p+r = n → (tensorGrid d).pre (f (n+1)) p r = f n p r ≫ d n

lemma Chain.sub {d : ∀ n, A n ⟶ A (n+1)} {f g : Operation A}
    (hf : Chain d f) (hg : Chain d g) : Chain d (fun n p r => f n p r - g n p r) := by
  intro n p r e
  rw [Grid.pre,comp_sub,comp_sub,sub_add_sub_comm,sub_comp,← hf n p r e,← hg n p r e]
  rfl

/-- On every positive diagonal, the difference of two chain products
agreeing at zero is an output boundary plus two input differentials. -/
def Homotopic (f g : Operation A) : Prop :=
  ∃ h : Operation A, ∀ n p r, p+r = n+1 →
    f (n+1) p r - g (n+1) p r =
      h n p r ≫ d n +
      (d p ▷ A r ≫ ((-1:ℤ)^r • h (n+1) (p+1) r) + A p ◁ d r ≫ h (n+1) p (r+1))

variable {d} [BraidedCategory C] {E : C} [(tensorLeft E).Additive]
    [∀ Y : C, (tensorRight Y).Additive]

theorem compareTensor (S : SplitSource A d (tensorLeft E))
    (η : 𝟭 C ⟶ tensorLeft E) (ρ : ∀ n, E ⊗ A n ⟶ A n)
    (unit : ∀ n, η.app (A n) ≫ ρ n = 𝟙 _)
    (sq : ∀ n, d n ≫ d (n+1) = 0)
    {f g : Operation A} (hf : Chain d f) (hg : Chain d g)
    (zero : f 0 0 0 = g 0 0 0) : Homotopic d f g := by
  let w : Operation A := fun n p r => f n p r - g n p r
  let K := tensorContraction S sq
  refine ⟨Grid.correction K η ρ d w, ?_⟩
  intro n p r e
  have a := Grid.comparison K η ρ d w unit sq (sub_eq_zero.mpr zero)
    (hf.sub hg) n p r e
  dsimp only [Grid.pre,tensorGrid] at a
  rw [comp_zsmul]
  rw [zsmul_comp] at a
  exact a
end

section
variable [MonoidalCategory C] {A B : ℕ → C} {d : ∀ n, A n ⟶ A (n+1)}
  {b : ∀ n, B n ⟶ B (n+1)} (i : ∀ n, A n ⟶ B n) (j : ∀ n, B n ⟶ A n)

def transfer (f : Operation B) : Operation A :=
  fun n p r => (i p ⊗ₘ i r) ≫ f n p r ≫ j n

lemma transferChain (hi : ∀ n, i n ≫ b n = d n ≫ i (n+1))
    (hj : ∀ n, b n ≫ j (n+1) = j n ≫ d n) {f : Operation B} (hf : Chain b f) :
    Chain d (transfer i j f) := by
  intro n p r e
  have l : d p ▷ A r ≫ (i (p+1) ⊗ₘ i r) = (i p ⊗ₘ i r) ≫ b p ▷ B r := by
    rw [MonoidalCategory.tensorHom_def,← comp_whiskerRight_assoc,← hi,
      MonoidalCategory.tensorHom_def,comp_whiskerRight,Category.assoc,Category.assoc,
      whisker_exchange]
  have k : A p ◁ d r ≫ (i p ⊗ₘ i (r+1)) = (i p ⊗ₘ i r) ≫ B p ◁ b r := by
    rw [MonoidalCategory.tensorHom_def',← whiskerLeft_comp_assoc,← hi,
      MonoidalCategory.tensorHom_def',whiskerLeft_comp,Category.assoc,Category.assoc,
      whisker_exchange]
  have u := hf n p r e
  dsimp only [Grid.pre,tensorGrid,transfer] at u ⊢
  rw [Category.assoc,Category.assoc,← hj,← Category.assoc (f _ _ _),← u,
    add_comp,comp_add,zsmul_comp,zsmul_comp,
    ← Category.assoc (d p ▷ _),l,← Category.assoc (A p ◁ _),k]
  simp only [Category.assoc,zsmul_comp,comp_zsmul]
end
end

section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {X T : Ho.{u}} {D : Resolution F X} {V : Data D}
  [Preadditive Ho.{u}] (W : Boundaries V T)
  (S : ℕ → Ho.{u}) (e : ∀ n, smash P T (S n) ≅ S (n+1))

def suspendedLayer (F : Fiber P R) (X : Ho.{u}) (S : ℕ → Ho.{u}) (n : ℕ) :=
  smash P (layer F X n) (S n)

def suspendedD (n : ℕ) : suspendedLayer F X S n ⟶ suspendedLayer F X S (n+1) :=
  suspendedEdge W S e n ≫ suspendedInsert F X S (n+1)

lemma suspendedSquare (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)
    (zero : ∀ n, insert P R (stage F X n) ≫ W.a n = 0) (n : ℕ) :
    suspendedD W S e n ≫ suspendedD W S e (n+1) = 0 := by
  let := P.derived
  have z : suspendedInsert F X S (n+1) ≫ suspendedEdge W S e (n+1) = 0 := by
    unfold suspendedInsert right suspendedEdge
    rw [← comp_whiskerRight_assoc,zero]
    have h : (0 : stage F X (n+1) ⟶ smash P (stage F X (n+2)) T) ▷ S (n+1) = 0 :=
      (tensorRight _).map_zero _ _
    rw [h,zero_comp]
  rw [suspendedD,suspendedD,Category.assoc,← Category.assoc (suspendedInsert _ _ _ _),
    z,zero_comp,comp_zero]

def unitMap (P : Presentation.{u}) (E : Ho.{u}) (R : StableRing P E) :
    letI := P.derived
    𝟭 Ho.{u} ⟶ tensorLeft E := by
  letI := P.derived
  letI : MonObj E := R
  exact { app := fun Y => front E Y
          naturality := fun _ _ f => (frontNat E f).symm }

omit [Preadditive Ho.{u}] in
lemma retractLayer (P : Presentation.{u}) (E : Ho.{u}) (R : StableRing P E) (X Y : Ho.{u}) :
    letI := P.derived
    ∃ ρ : E ⊗ (E ⊗ X) ⊗ Y ⟶ (E ⊗ X) ⊗ Y,
      (unitMap P E R).app ((E ⊗ X) ⊗ Y) ≫ ρ = 𝟙 _ := by
  let := P.derived
  let : MonObj E := R
  refine ⟨E ◁ (α_ E X Y).hom ≫ contract E (X ⊗ Y) ≫ (α_ E X Y).inv, ?_⟩
  change front E _ ≫ _ = _
  have h : front E (E ⊗ X ⊗ Y) ≫ contract E (X ⊗ Y) = 𝟙 _ :=
    previousFace P E R (X ⊗ Y) 0
  rw [frontNat_assoc,← Category.assoc (front E _),h,Category.id_comp,Iso.hom_inv_id]

theorem compareSuspended
    (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)
    (al : letI := P.derived; (tensorLeft E).Additive)
    (zero : ∀ n, insert P R (stage F X n) ≫ W.a n = 0) :
    letI := P.derived
    ∀ f g : Operation (suspendedLayer F X S), Chain (suspendedD W S e) f →
      Chain (suspendedD W S e) g → f 0 0 0 = g 0 0 0 → Homotopic (suspendedD W S e) f g := by
  let := P.derived
  let := P.braiding
  intro f g hf hg h
  choose ρ unit using fun n => retractLayer P E R (stage F X n) (S n)
  exact compareTensor (contraction W S e ar) (unitMap P E R) ρ unit
    (suspendedSquare W S e ar zero) hf hg h
end
end Cochain

open CobarChainPage (pack shifts nextShift invertible shiftIso)

namespace Normalization
section
variable {P : Presentation.{u}} {E : Ho.{u}} (R : StableRing P E) (Y : Ho.{u})
  [Preadditive Ho.{u}]

def differentialMap (p : ℕ) : cobarObject P E Y p ⟶ cobarObject P E Y (p+1) :=
  ∑ i : Fin (p+2), (-1:ℤ)^i.val • ins P E R Y p i

lemma first :
    differentialMap R Y 0 = ins P E R Y 0 0 - ins P E R Y 0 (Fin.last 1) := by
  unfold differentialMap
  erw [Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul,sub_eq_add_neg]
  rfl

lemma firstZero :
    differentialMap R Y 0 ≫ degeneracy P E R Y 0 (Fin.last 0) = 0 := by
  rw [first,sub_comp,insLast]
  exact sub_eq_zero.mpr (insPrevious P E R Y 0)

lemma preserveLast {A : Ho.{u}} (p : ℕ) (f : A ⟶ cobarObject P E Y (p+1))
    (h : f ≫ degeneracy P E R Y p (Fin.last p) = 0) :
    f ≫ differentialMap R Y (p+1) ≫ degeneracy P E R Y (p+1) (Fin.last (p+1)) = 0 := by
  rw [differentialMap,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp only [add_comp,sum_comp,zsmul_comp,insLast,insPrevious,insEarlier,
    comp_add,comp_sum,comp_zsmul,← Category.assoc f,h,zero_comp,smul_zero,Finset.sum_const_zero,
    Fin.val_castSucc,Fin.val_last,zero_add]
  simp only [pow_succ,mul_neg_one,neg_smul,
    neg_add_cancel,neg_neg]

variable {R Y} {Z T : Ho.{u}} {a : smash P E Y ⟶ smash P Z T}
  (al : letI := P.derived; (tensorLeft E).Additive)
  (Q : Complement (face P E R Y 1 (Fin.last 1)) (foldAt P E R Y 0 (Fin.last 0)) (peel a 1))
  (ar : letI := P.derived; (tensorRight T).Additive)

include al Q in
lemma firstDrop :
    differentialMap R Y 0 ≫ boundaryMap a 0 = a ≫ right P (insert P R Z) T := by
  rw [first,sub_comp,(cobarSplit al Q 0).ib,sub_zero,bottomFace]

include al Q ar in
lemma commute (p : ℕ) :
    differentialMap R Y (p+1) ≫ boundaryMap a (p+1) =
      boundaryMap a p ≫ right P (differentialMap R Z p) T := by
  let := P.derived
  rw [differentialMap,Fin.sum_univ_castSucc,add_comp,zsmul_comp,(cobarSplit al Q (p+1)).ib,
    smul_zero,add_zero,sum_comp]
  change _ = _ ≫ (tensorRight T).map (differentialMap R Z p)
  rw [differentialMap,Functor.map_sum,comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [zsmul_comp,boundaryFace,Functor.map_zsmul,comp_zsmul]
  rfl

lemma recover {A : Ho.{u}} (p : ℕ) (f : A ⟶ cobarObject P E Y (p+1))
    (h : f ≫ degeneracy P E R Y p (Fin.last p) = 0) :
    f ≫ boundaryMap a p ≫ (cobarSplit al Q p).s = f := by
  have w := congrArg (fun g => f ≫ g) (cobarSplit al Q p).sum
  rwa [comp_add,← Category.assoc,h,zero_comp,zero_add,Category.comp_id] at w

include ar in
lemma sectionCommute (p : ℕ) :
    (cobarSplit al Q p).s ≫ differentialMap R Y (p+1) =
      right P (differentialMap R Z p) T ≫ (cobarSplit al Q (p+1)).s := by
  have w := recover al Q (p+1) ((cobarSplit al Q p).s ≫ differentialMap R Y (p+1))
    (by rw [Category.assoc]; exact preserveLast R Y p _ (cobarSplit al Q p).sr)
  rw [Category.assoc,← Category.assoc (differentialMap _ _ _),commute al Q ar,
    Category.assoc,← Category.assoc (cobarSplit al Q p).s,
    (cobarSplit al Q p).sb,Category.id_comp] at w
  exact w.symm
end
section
variable {P : Presentation.{u}} {T : Ho.{u}} (S : ℕ → Ho.{u})
  (e : ∀ n, smash P T (S n) ≅ S (n+1))

@[reassoc] lemma packNat (r : ℕ) {A B : Ho.{u}} (f : A ⟶ B) :
    right P (right P f T) (S r) ≫ (pack S e r B).hom =
    (pack S e r A).hom ≫ right P f (S (r+1)) := by
  let := P.derived
  change (f ▷ T) ▷ S r ≫ (α_ B T (S r)).hom ≫ B ◁ (e r).hom =
    ((α_ A T (S r)).hom ≫ A ◁ (e r).hom) ≫ f ▷ S (r+1)
  rw [associator_naturality_left_assoc,Category.assoc,whisker_exchange]

variable {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R} {X : Ho.{u}}
  {D : Resolution F X} {V : Data D} [Preadditive Ho.{u}] (W : Boundaries V T)
  (al : letI := P.derived; (tensorLeft E).Additive)
  (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)

def row (F : Fiber P R) (X : Ho.{u}) (S : ℕ → Ho.{u}) (r p : ℕ) :=
  smash P (cobarObject P E (stage F X r) p) (S r)

def diff (F : Fiber P R) (X : Ho.{u}) (S : ℕ → Ho.{u}) (r p : ℕ) :
    row F X S r p ⟶ row F X S r (p+1) :=
  right P (differentialMap R (stage F X r) p) (S r)

def down (r p : ℕ) : row F X S r (p+1) ⟶ row F X S (r+1) p :=
  right P (boundaryMap (E := E) (Y := stage F X r) (W.a r) p) (S r) ≫ (pack S e r _).hom

def up (r p : ℕ) : row F X S (r+1) p ⟶ row F X S r (p+1) :=
  (pack S e r _).inv ≫ right P (cobarSplit al (W.split r) p).s (S r)

@[reassoc] lemma up_down (r p : ℕ) :
    up S e W al r p ≫ down S e W r p = 𝟙 _ := by
  let := P.derived
  rw [up,down,Category.assoc,← Category.assoc (right _ _ _),rcomp,(cobarSplit al (W.split r) p).sb]
  unfold right
  erw [id_whiskerRight,Category.id_comp,Iso.inv_hom_id]

include al ar in
lemma downDiff (r p : ℕ) :
    diff F X S r (p+1) ≫ down S e W r (p+1) =
      down S e W r p ≫ diff F X S (r+1) p := by
  let := P.derived
  rw [diff,diff,down,down,← Category.assoc (right _ _ _),rcomp,commute al (W.split r) (ar T),← rcomp,
    Category.assoc,packNat,Category.assoc]

include ar in
lemma upDiff (r p : ℕ) :
    up S e W al r p ≫ diff F X S r (p+1) =
      diff F X S (r+1) p ≫ up S e W al r (p+1) := by
  let := P.derived
  apply (cancel_epi (pack S e r _).hom).mp
  rw [up,up,diff,diff,← Category.assoc,Iso.hom_inv_id_assoc,
    ← packNat_assoc,Iso.hom_inv_id_assoc,rcomp,sectionCommute al (W.split r) (ar T),← rcomp]

include al in
lemma bottom (r : ℕ) :
    diff F X S r 0 ≫ down S e W r 0 = Cochain.suspendedD W S e r := by
  let := P.derived
  erw [diff,down,← Category.assoc,rcomp,firstDrop al (W.split r),← rcomp,
    Category.assoc,packNat,← Category.assoc]
  rfl

lemma bottomInv (r : ℕ) :
    Cochain.suspendedD W S e r ≫ up S e W al r 0 = diff F X S r 0 := by
  let := P.derived
  rw [← bottom S e W al,down,up,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,
    diff,rcomp,rcomp,recover al (W.split r) 0 _ (firstZero R _)]

def project (r : ℕ) (p s : ℕ) (h : r+p = s) :
    row F X S r p ⟶ Cochain.suspendedLayer F X S s :=
  match p with
  | 0 => by subst s; exact 𝟙 _
  | p+1 => down S e W r p ≫ project (r+1) p s (by omega)

def includeLayer (r : ℕ) (p s : ℕ) (h : r+p = s) :
    Cochain.suspendedLayer F X S s ⟶ row F X S r p :=
  match p with
  | 0 => by subst s; exact 𝟙 _
  | p+1 => includeLayer (r+1) p s (by omega) ≫ up S e W al r p

lemma retract (r p s : ℕ) (h : r+p = s) :
    includeLayer S e W al r p s h ≫ project S e W r p s h = 𝟙 _ := by
  induction p generalizing r with
  | zero => subst s; simp only [includeLayer,project,Category.id_comp]; rfl
  | succ p ih =>
    rw [includeLayer,project,Category.assoc,up_down_assoc,ih]

include al ar in
lemma projectChain (r p s : ℕ) (h : r+p = s) :
    diff F X S r p ≫ project S e W r (p+1) (s+1) (by omega) =
      project S e W r p s h ≫ Cochain.suspendedD W S e s := by
  induction p generalizing r with
  | zero =>
    subst s
    rw [project,project,project,Category.comp_id,Category.id_comp,bottom S e W al]
    rfl
  | succ p ih =>
    rw [project,← Category.assoc,downDiff S e W al ar,Category.assoc,
      ih (r+1) (by omega),project,Category.assoc]

include ar in
lemma inclusionChain (r p s : ℕ) (h : r+p = s) :
    includeLayer S e W al r p s h ≫ diff F X S r p =
      Cochain.suspendedD W S e s ≫ includeLayer S e W al r (p+1) (s+1) (by omega) := by
  induction p generalizing r with
  | zero =>
    subst s
    erw [includeLayer,includeLayer,includeLayer,Category.id_comp,Category.id_comp,
      bottomInv]
    rfl
  | succ p ih =>
    rw [includeLayer,Category.assoc,upDiff S e W al ar,← Category.assoc,
      ih (r+1) (by omega),includeLayer,Category.assoc]
    rfl
end
end Normalization
namespace WordChain
open Preadditive
section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] (E : C) [MonObj E]
lemma frontJoin {A B Z : C} (f : A ⊗ B ⟶ Z) :
    f ≫ front E Z = front E A ▷ B ≫ (α_ E A B).hom ≫ E ◁ f := by
  rw [← frontNat,front,front,leftUnitor_tensor_inv,comp_whiskerRight,Category.assoc,
    Category.assoc,Category.assoc,associator_naturality_left_assoc]
@[reassoc] lemma seam (B : C) :
    RightBasisSpec.etaL E ▷ B ≫ (α_ E E B).hom = E ◁ front E B := by
  rw [← mid,Category.assoc,Iso.inv_hom_id,Category.comp_id,middle]
lemma lastLinear :
    MonObj.mul (X := E) ≫ RightBasisSpec.etaL E =
      E ◁ RightBasisSpec.etaL E ≫ contract E E := by
  rw [RightBasisSpec.etaL,whiskerLeft_comp,Category.assoc,← contractNat,
    contract,Category.assoc,← rightUnitor_tensor_inv_assoc,rightUnitor_inv_naturality_assoc]
end

section
variable (P : Presentation.{u}) (E : Ho.{u}) (R : StableRing P E)
  [Preadditive Ho.{u}]

def delta : (p : ℕ) → (vertices P E p ⟶ vertices P E (p+1))
  | 0 => by
    let := P.derived
    let : MonObj E := R
    exact front E E - RightBasisSpec.etaL E
  | p+1 => by
    let := P.derived
    let : MonObj E := R
    exact Sub.sub (front E (vertices P E (p+1))) (E ◁ delta p)

def tailFace : (p : ℕ) → (vertices P E p ⟶ vertices P E (p+1))
  | 0 => by
    let := P.derived
    let : MonObj E := R
    exact RightBasisSpec.etaL E
  | p+1 => by
    let := P.derived
    exact E ◁ delta P E R p

lemma delta_eq (p : ℕ) : letI := P.derived
    letI : MonObj E := R
    delta P E R p = Sub.sub (front E (vertices P E p)) (tailFace P E R p) := by
  cases p <;> rfl

lemma tailLinear (p : ℕ) : letI := P.derived
    action P E R p ≫ tailFace P E R p =
    E ◁ tailFace P E R p ≫ action P E R (p+1) := by
  let := P.derived
  let : MonObj E := R
  cases p with
  | zero => exact lastLinear E
  | succ p => exact contractNat E (delta P E R p)

variable (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)
  (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)

include ar al in
lemma derivation (p q s : ℕ) (h : p+q = s) : letI := P.derived
    joinAt P E R p q s h ≫ delta P E R s =
    delta P E R p ▷ vertices P E q ≫ joinAt P E R (p+1) q (s+1) (by omega) +
    (-1:ℤ)^p • (vertices P E p ◁ delta P E R q ≫ joinAt P E R p (q+1) (s+1) (by omega)) := by
  let := P.derived
  let : MonObj E := R
  have subR {A B : Ho.{u}} (Y : Ho.{u}) (f g : A ⟶ B) :
      (f-g) ▷ Y = f ▷ Y - g ▷ Y := (tensorRight Y).map_sub
  have subL {A B : Ho.{u}} (f g : A ⟶ B) :
      E ◁ (f-g) = E ◁ f - E ◁ g := (tensorLeft E).map_sub
  have addL {A B : Ho.{u}} (f g : A ⟶ B) :
      E ◁ (f+g) = E ◁ f + E ◁ g := (tensorLeft E).map_add
  have smulL {A B : Ho.{u}} (k : ℤ) (f : A ⟶ B) :
      E ◁ (k • f) = k • E ◁ f := (tensorLeft E).map_zsmul
  induction p generalizing s with
  | zero =>
    have hh : s = q := by omega
    cases hh.symm
    erw [joinSucc P E R 0 q q (zero_add q),joinZero,joinZero,delta_eq,delta_eq P E R 0,
        comp_sub,tailLinear,subR,sub_comp,pow_zero,one_smul]
    erw [frontJoin E (action P E R q),seam_assoc E,subL,sub_comp]
    have unit : front E (vertices P E q) ≫ action P E R q = 𝟙 _ := by
      cases q with
      | zero =>
        change ((λ_ E).inv ≫ MonObj.one ▷ E) ≫ MonObj.mul = 𝟙 E
        rw [Category.assoc, MonObj.one_mul,Iso.inv_hom_id]
      | succ q => exact previousFace P E R (vertices P E q) 0
    erw [← whiskerLeft_comp E (front E (vertices P E q)) (action P E R q), unit,
      whiskerLeft_id, (coactionLaws E (vertices P E q)).counital]
    exact (sub_add_sub_cancel _ _ _).symm
  | succ p ih =>
    have hh : s = p+q+1 := by omega
    cases hh.symm
    erw [joinSucc P E R p q (p+q) rfl, joinSucc P E R (p+1) q (p+q+1) (by omega),
        joinSucc P E R p (q+1) (p+q+1) (by omega),delta_eq,delta_eq P E R (p+1),tailFace,tailFace,
        comp_sub,subR,sub_comp]
    erw [← frontJoin,joinSucc P E R p q (p+q) rfl,Category.assoc,Category.assoc,← whiskerLeft_comp,ih _ rfl,
      addL,smulL,comp_add,comp_zsmul,whiskerLeft_comp E (delta P E R p ▷ vertices P E q),whiskerLeft_comp E (vertices P E p ◁ delta P E R q),
      ← associator_naturality_middle_assoc,← associator_naturality_right_assoc,
      pow_succ,mul_neg_one,neg_smul]
    have alg {G : Type (u+1)} [AddCommGroup G] (a b c : G) : a - (b+c) = a-b + -c := by abel
    erw [alg,joinSucc P E R p q (p+q) rfl]
    rfl
end
end WordChain

namespace WordChain
open Normalization
section
variable (P : Presentation.{u}) (E : Ho.{u}) (R : StableRing P E)
  [Preadditive Ho.{u}] (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)
  (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)

def signedJoin : letI := P.derived; Cochain.Operation (vertices P E) := by
  letI := P.derived
  exact fun n p r => if h : p+r = n then (-1:ℤ)^(p*r) • joinAt P E R p r n h else 0

include al ar in
lemma signedChain : letI := P.derived; Cochain.Chain (delta P E R) (signedJoin P E R) := by
  let := P.derived
  intro n p r h
  dsimp only [Cochain.Grid.pre,Cochain.tensorGrid,signedJoin]
  have sign : (-1:ℤ)^r * (-1)^((p+1)*r) = (-1)^(p*r) := by
    rw [Nat.succ_mul,pow_add,mul_comm ((-1:ℤ)^(p*r)),← mul_assoc,← mul_pow,neg_mul_neg,
      one_mul,one_pow,one_mul]
  erw [dite_eq_left (show p+1+r = n+1 by omega),dite_eq_left (show p+(r+1) = n+1 by omega),dite_eq_left h,
    zsmul_comp,comp_zsmul,smul_smul,sign,comp_zsmul,zsmul_comp,derivation P E R ar al p r n h,
    smul_add,smul_smul,Nat.mul_succ,pow_add]

omit [Preadditive Ho.{u}] in
lemma insZero (X : Ho.{u}) (n : ℕ) :
    ins P E R X n 0 = insert P R (cobarObject P E X n) := by
  let := P.derived
  let : MonObj E := R
  have next (k : ℕ) : (identify P E X (k+1)).hom = E ◁ (identify P E X k).hom := by
    unfold identify
    simp only [eqToIso.hom]
    erw [whiskerLeft_eqToHom]
  apply (cancel_mono (identify P E X (n+1)).hom).mp
  rw [ins,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,next]
  exact (frontNat E _).symm

omit [Preadditive Ho.{u}] in
lemma insSucc (X : Ho.{u}) (n : ℕ) (i : Fin (n+2)) : letI := P.derived
    ins P E R X (n+1) i.succ = E ◁ ins P E R X n i := by
  let := P.derived
  have next (k : ℕ) : (identify P E X (k+1)).hom = E ◁ (identify P E X k).hom := by
    unfold identify
    simp only [eqToIso.hom]
    erw [whiskerLeft_eqToHom]
  apply (cancel_mono (identify P E X (n+2)).hom).mp
  rw [ins,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,next (n+1),
    ← whiskerLeft_comp,ins,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    next n,whiskerLeft_comp]
  rfl

include al in
lemma diffSucc (X : Ho.{u}) (n : ℕ) : letI := P.derived
    differentialMap R X (n+1) =
      Sub.sub (insert P R (cobarObject P E X (n+1))) (E ◁ differentialMap R X n) := by
  let := P.derived
  have sub {A B : Ho.{u}} (f g : A ⟶ B) : Sub.sub f g = f + -g := sub_eq_add_neg _ _
  erw [differentialMap,Fin.sum_univ_succ,insZero,Fin.val_zero,pow_zero,one_smul,sub]
  congr 1
  change _ = -((tensorLeft E).map (differentialMap R X n))
  rw [differentialMap,Functor.map_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.val_succ,pow_succ,mul_neg_one,neg_smul,insSucc,Functor.map_zsmul]
  rfl
end

section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} (F : Fiber P R)
  [Preadditive Ho.{u}] (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)

omit [Preadditive Ho.{u}] in
lemma endInsert : letI := P.derived
    letI : MonObj E := R
    RightBasisSpec.etaL E ≫ attach F 1 =
    attach F 0 ≫ ins P E R F.U 0 (Fin.last 1) := by
  let := P.derived
  let : MonObj E := R
  have a : MonObj.one (X := E) ≫ attach F 0 = F.loc ≫ front E F.U := by
    change MonObj.one ≫ (ρ_ E).inv ≫ E ◁ F.loc = _
    rw [← frontNat,front,rightUnitor_inv_naturality_assoc,Category.assoc,← unitors_inv_equal]
    rfl
  have b : ins P E R F.U 0 (Fin.last 1) = E ◁ front E F.U := by
    change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
    rw [Category.id_comp,Category.comp_id]
    rfl
  rw [b,RightBasisSpec.etaL]
  change ((ρ_ E).inv ≫ E ◁ MonObj.one (X := E)) ≫ E ◁ attach F 0 =
    ((ρ_ E).inv ≫ E ◁ F.loc) ≫ E ◁ front E F.U
  rw [Category.assoc,Category.assoc,← whiskerLeft_comp,← whiskerLeft_comp,a]

include al in
lemma attachD (p : ℕ) :
    delta P E R p ≫ attach F (p+1) = attach F p ≫ differentialMap R F.U p := by
  let := P.derived
  let : MonObj E := R
  induction p with
  | zero =>
    erw [delta,sub_comp,endInsert,first,insZero,comp_sub]
    congr 1
    exact frontNat E (attach F 0)
  | succ p ih =>
    erw [delta,sub_comp,diffSucc P E R al,comp_sub,frontNat]
    congr 1
    change E ◁ delta P E R p ≫ E ◁ attach F (p+1) =
      E ◁ attach F p ≫ E ◁ differentialMap R F.U p
    rw [← whiskerLeft_comp,ih,whiskerLeft_comp]
end
end WordChain

namespace Normalization
open Cochain
section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R}
    {T : Ho.{u}} {D : Resolution F F.U} {V : Data D}
    [Preadditive Ho.{u}] (W : Boundaries V T)
    (S : ℕ → Ho.{u}) (e : ∀ n, smash P T (S n) ≅ S (n+1))
    (z : S 0 ≅ AdamsSpec.sphere P)
    (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
    (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)

omit [Preadditive Ho.{u}] in
def initialIso (A : Ho.{u}) : smash P A (S 0) ≅ A :=
  letI := P.derived
  (tensorLeft A).mapIso z ≪≫ (ρ_ A)

omit [Preadditive Ho.{u}] in
lemma initialNat {A B : Ho.{u}} (f : A ⟶ B) :
    right P f (S 0) ≫ (initialIso S z B).hom = (initialIso S z A).hom ≫ f := by
  let := P.derived
  change f ▷ S 0 ≫ B ◁ z.hom ≫ (ρ_ B).hom = (A ◁ z.hom ≫ (ρ_ A).hom) ≫ f
  erw [← whisker_exchange_assoc,rightUnitor_naturality,Category.assoc]

def wordIso (F : Fiber P R) (n : ℕ) : row F F.U S 0 n ≅ vertices P E n :=
  letI := attachIso F n
  initialIso S z (cobarObject P E F.U n) ≪≫ (asIso (attach F n)).symm

include al in
lemma wordNat (F : Fiber P R) (n : ℕ) :
    diff F F.U S 0 n ≫ (wordIso S z F (n+1)).hom =
    (wordIso S z F n).hom ≫ WordChain.delta P E R n := by
  let := attachIso F n
  let := attachIso F (n+1)
  apply (cancel_mono (attach F (n+1))).mp
  change (right P (differentialMap R F.U n) (S 0) ≫
    (initialIso S z _).hom ≫ inv (attach F (n+1))) ≫ _ =
    (((initialIso S z _).hom ≫ inv (attach F n)) ≫ _) ≫ _
  rw [Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id,initialNat,
      Category.assoc,WordChain.attachD F al,Category.assoc,IsIso.inv_hom_id_assoc]

def toWords (p : ℕ) : suspendedLayer F F.U S p ⟶ vertices P E p :=
  includeLayer S e W (al E) 0 p p (zero_add p) ≫ (wordIso S z F p).hom

def fromWords (p : ℕ) : vertices P E p ⟶ suspendedLayer F F.U S p :=
  (wordIso S z F p).inv ≫ project S e W 0 p p (zero_add p)

lemma wordsRetract (p : ℕ) : toWords W S e z al p ≫ fromWords W S e z p = 𝟙 _ := by
  rw [toWords,fromWords,Category.assoc,Iso.hom_inv_id_assoc,retract]

include ar in
lemma toChain (p : ℕ) :
    toWords W S e z al p ≫ WordChain.delta P E R p =
    suspendedD W S e p ≫ toWords W S e z al (p+1) := by
  rw [toWords,toWords,Category.assoc,← wordNat S z al,← Category.assoc,
    inclusionChain S e W (al E) ar,Category.assoc]

include al ar in
lemma fromChain (p : ℕ) :
    WordChain.delta P E R p ≫ fromWords W S e z (p+1) =
    fromWords W S e z p ≫ suspendedD W S e p := by
  apply (cancel_epi (wordIso S z F p).hom).mp
  rw [fromWords,fromWords,← Category.assoc,← wordNat S z al,Category.assoc,
    Iso.hom_inv_id_assoc,Category.assoc,Iso.hom_inv_id_assoc,projectChain S e W (al E) ar]

def product : letI := P.derived; Operation (suspendedLayer F F.U S) :=
  letI := P.derived
  transfer (toWords W S e z al) (fromWords W S e z) (WordChain.signedJoin P E R)

include ar in
lemma productChain : letI := P.derived; Chain (suspendedD W S e) (product W S e z al) := by
  let := P.derived
  exact transferChain _ _ (toChain W S e z al ar) (fromChain W S e z al ar)
    (WordChain.signedChain P E R ar al)

include ar in
lemma compareProduct (zero : ∀ n, insert P R (stage F F.U n) ≫ W.a n = 0) :
    letI := P.derived
    ∀ f : Operation (suspendedLayer F F.U S), Chain (suspendedD W S e) f →
      f 0 0 0 = product W S e z al 0 0 0 →
      Homotopic (suspendedD W S e) f (product W S e z al) := by
  let := P.derived
  intro f hf h
  exact compareSuspended W S e ar (al E) zero _ _ hf (productChain W S e z al ar) h
end
end Normalization

namespace Normalization
section
variable {P : Presentation.{u}} (J : Degrees P)

def removeShift (p r : ℕ) {A B Z : Ho.{u}}
    (m : smash P (smash P A (shifts J p)) (smash P B (shifts J r)) ⟶
      smash P Z (shifts J (p+r))) : smash P A B ⟶ Z :=
  letI := P.derived
  letI := invertible J (p+r)
  (tensorRight (shifts J (p+r))).preimage ((shiftIso J p r A B).inv ≫ m)

lemma removeShift_spec (p r : ℕ) {A B Z : Ho.{u}}
    (m : smash P (smash P A (shifts J p)) (smash P B (shifts J r)) ⟶
      smash P Z (shifts J (p+r))) :
    (shiftIso J p r A B).hom ≫ right P (removeShift J p r m) (shifts J (p+r)) = m := by
  let := P.derived
  let := invertible J (p+r)
  change _ ≫ (tensorRight _).map ((tensorRight _).preimage ((shiftIso J p r A B).inv ≫ m)) = _
  erw [Functor.map_preimage,Iso.hom_inv_id_assoc]

lemma pairZero : letI := P.derived
    (J.split 0 0 0 rfl).inv ≫ J.zero.hom =
      (J.zero.hom ⊗ₘ J.zero.hom) ≫ (λ_ (𝟙_ Ho.{u})).hom := by
  let := P.derived
  apply (cancel_epi (J.split 0 0 0 rfl).hom).mp
  erw [Iso.hom_inv_id_assoc,MonoidalCategory.tensorHom_def,Category.assoc (J.zero.hom ▷ _),← Category.assoc,J.left,
    leftUnitor_naturality,Iso.inv_hom_id_assoc]

lemma shiftZero (A B : Ho.{u}) : letI := P.derived
    (shiftIso J 0 0 A B).hom ≫ (initialIso (shifts J) J.zero (smash P A B)).hom =
      ((initialIso (shifts J) J.zero A).hom ⊗ₘ (initialIso (shifts J) J.zero B).hom) := by
  let := P.derived
  let := P.braiding
  change (tensorμ A (J.S 0) B (J.S 0) ≫ (A ⊗ B) ◁ (J.split 0 0 0 rfl).inv) ≫
    (A ⊗ B) ◁ J.zero.hom ≫ (ρ_ (A ⊗ B)).hom =
    (A ◁ J.zero.hom ≫ (ρ_ A).hom) ⊗ₘ (B ◁ J.zero.hom ≫ (ρ_ B).hom)
  erw [Category.assoc,← whiskerLeft_comp_assoc,pairZero,whiskerLeft_comp,Category.assoc,
    ← tensorHom_comp_tensorHom,rightUnitor_monoidal,← id_tensorHom A J.zero.hom,← id_tensorHom B J.zero.hom,
    tensorμ_natural_assoc,id_tensorHom_id,id_tensorHom]
  simp only [tensorμ,Category.assoc]
end

section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R}
    {D : Resolution F F.U} {V : Data D} [Preadditive Ho.{u}]
    (J : Degrees P) (W : Boundaries V (J.S 1))
    (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)

def readWord (p : ℕ) := toWords W (shifts J) (nextShift J) J.zero al p
def writeWord (p : ℕ) := fromWords W (shifts J) (nextShift J) J.zero p

def joined (p r : ℕ) :
    smash P (Cochain.suspendedLayer F F.U (shifts J) p) (Cochain.suspendedLayer F F.U (shifts J) r) ⟶
      Cochain.suspendedLayer F F.U (shifts J) (p+r) :=
  letI := P.derived
  (readWord J W al p ⊗ₘ readWord J W al r) ≫ concatenate P E R p r ≫ writeWord J W (p+r)

/-- Remove the two suspension blocks after concatenation on words. -/
def layerProduct (p r : ℕ) :
    smash P (layer F F.U p) (layer F F.U r) ⟶ layer F F.U (p+r) :=
  removeShift J p r (A := layer F F.U p) (B := layer F F.U r) (Z := layer F F.U (p+r))
    (joined J W al p r)

lemma shiftedProduct (p r : ℕ) :
    (shiftIso J p r (layer F F.U p) (layer F F.U r)).hom ≫
      right P (layerProduct J W al p r) (shifts J (p+r)) = joined J W al p r :=
  removeShift_spec J p r (A := layer F F.U p) (B := layer F F.U r) (Z := layer F F.U (p+r)) _

lemma productShift (p r : ℕ) : letI := P.derived
    product W (shifts J) (nextShift J) J.zero al (p+r) p r =
      (-1:ℤ)^(p*r) • ((shiftIso J p r (layer F F.U p) (layer F F.U r)).hom ≫
        right P (layerProduct J W al p r) (shifts J (p+r))) := by
  let := P.derived
  rw [shiftedProduct]
  dsimp only [product,Cochain.transfer,WordChain.signedJoin]
  rw [dite_eq_left (show p+r=p+r from rfl),zsmul_comp,comp_zsmul,joinAt,eqToHom_refl,Category.comp_id]
  rfl

lemma readZero : readWord J W al 0 ≫ attach F 0 =
    (initialIso (shifts J) J.zero (layer F F.U 0)).hom := by
  let := attachIso F 0
  change (𝟙 _ ≫ (initialIso (shifts J) J.zero _).hom ≫ inv (attach F 0)) ≫ attach F 0 = _
  erw [Category.id_comp,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  rfl

lemma writeZero : writeWord J W 0 ≫ (initialIso (shifts J) J.zero (layer F F.U 0)).hom =
    attach F 0 := by
  change ((attach F 0 ≫ (initialIso (shifts J) J.zero _).inv) ≫ 𝟙 _) ≫ _ = _
  erw [Category.comp_id,Category.assoc,Iso.inv_hom_id,Category.comp_id]

lemma atZero :
    layerProduct J W al 0 0 =
      multiplyLayers R (A := F.U) (B := F.U) (C := F.U) (localMul F) := by
  let := P.derived
  let := invertible J 0
  let A := layer F F.U 0
  let u := multiplyLayers R (A := F.U) (B := F.U) (C := F.U) (localMul F)
  have h : joined J W al 0 0 ≫ (initialIso (shifts J) J.zero A).hom =
      (shiftIso J 0 0 A A).hom ≫ right P u (shifts J 0) ≫
        (initialIso (shifts J) J.zero A).hom := by
    erw [initialNat,← Category.assoc (shiftIso _ _ _ _ _).hom,shiftZero,
      joined,Category.assoc,Category.assoc,writeZero,← readZero J W al,
      ← productZero F,← Category.assoc,tensorHom_comp_tensorHom]
  apply (tensorRight (shifts J 0)).map_injective
  apply (cancel_epi (shiftIso J 0 0 A A).hom).mp
  apply (cancel_mono (initialIso (shifts J) J.zero A).hom).mp
  change (_ ≫ right P (layerProduct J W al 0 0) (shifts J (0+0))) ≫ _ = _
  erw [shiftedProduct,h]
  exact (Category.assoc (shiftIso J 0 0 A A).hom (right P u (shifts J 0)) _).symm
end
end Normalization

open CobarChainPage (raise raise_inj raise_nat raise_pair signAdd sign_inj preSign postSign
  tensorSign liftTest liftTest_nat liftTest_one liftSign Oriented orientation evaluation)

namespace Coordinates
open Normalization
variable {P : Presentation.{u}} (J : Degrees P)
variable [Preadditive Ho.{u}]
  (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
  (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)
  (sgn : letI := P.derived; letI := P.braiding
    ∀ i j, (J.split i j (i+j) rfl).hom ≫ (β_ (J.S i) (J.S j)).hom =
      sign (i*j) (J.split j i (i+j) (by omega)).hom)

/-- Parity from successively braiding one suspension past the current
sphere. The stem starts at -n. -/
def twist (n : ℤ) : ℕ → ℤ
  | 0 => 0
  | p+1 => twist n p + (p-n)

omit [Preadditive Ho.{u}] in
lemma twistAdd (n l : ℤ) (p r : ℕ) :
    twist (n+l) (p+r) = twist n p + twist l r + (p:ℤ)*r - (p:ℤ)*l - (r:ℤ)*n := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero,twist,add_zero]
    induction p with
    | zero => simp [twist]
    | succ p ih => rw [twist,twist,ih,Nat.cast_succ,add_mul,one_mul]; abel
  | succ r ih =>
    rw [← Nat.add_assoc,twist,twist,ih,Nat.cast_add,Nat.cast_succ,mul_add,
      add_mul,mul_one,one_mul]
    abel

omit [Preadditive Ho.{u}] in
lemma combined (n l : ℤ) (p r : ℕ) :
    (p:ℤ)*(-l) + twist (n+l) (p+r) + ((p:ℤ)-n)*r =
      twist n p + twist l r + (2:ℤ) * ((p:ℤ)*r - (p:ℤ)*l - n*r) := by
  rw [twistAdd,sub_mul,mul_neg,mul_comm (r:ℤ) n,two_mul]
  abel

omit [Preadditive Ho.{u}] in
lemma signParity {G : Type*} [AddCommGroup G] (n l : ℤ) (p r : ℕ) (x : G) :
    sign ((p:ℤ)*(-l)) (sign (twist (n+l) (p+r)) (sign (((p:ℤ)-n)*r) x)) =
      sign (twist n p) (sign (twist l r) x) := by
  rw [signAdd,signAdd,combined,signAdd,← signAdd]
  simp only [sign,even_two_mul,ite_true]

variable {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R} {D : Resolution F F.U}
    {V : Data D} (W : Boundaries V (J.S 1)) (I : Identification V)

/-- A single-input comparison. No products occur in the hypothesis. -/
def Compatible : Prop :=
  ∀ (p : ℕ) (n : ℤ) (f : J.S (-n) ⟶ layer F F.U p) (a : J.S (p-n) ⟶ vertices P E p),
    (I.iso p n ((homotopy _).map f (J.a _))).val =
      (homotopy _).map (a ≫ attach F p) (J.a _) →
    raise J p n f ≫ readWord J W al p = sign (twist n p) a


include ar sgn in
lemma pairRead (p r : ℕ) (n l : ℤ) (f : J.S (-n) ⟶ layer F F.U p)
    (g : J.S (-l) ⟶ layer F F.U r) :
    letI := P.derived
    sign ((p:ℤ)*(-l)) (raise J (p+r) (n+l)
      ((J.split (-n) (-l) (-(n+l)) (by omega)).hom ≫ (f ⊗ₘ g) ≫ layerProduct J W al p r))
    =
    (J.split (p-n) (r-l) ((p+r:ℕ)-(n+l)) (by omega)).hom ≫
      ((raise J p n f ≫ readWord J W al p) ⊗ₘ (raise J r l g ≫ readWord J W al r)) ≫
      concatenate P E R p r ≫ writeWord J W (p+r) := by
  let := P.derived
  erw [← Category.assoc (J.split (-n) _ _ _).hom,raise_nat,← postSign,
    ← raise_pair J al ar sgn,Category.assoc,Category.assoc,shiftedProduct,joined,
    ← Category.assoc (raise J p n f ⊗ₘ _),tensorHom_comp_tensorHom]

lemma evalSign [∀ i : ℤ, (homotopy.{u} i).Additive] (k t : ℤ) {Y Z : Ho.{u}}
    (a : J.S t ⟶ Y) (b : Y ⟶ Z) :
    (homotopy t).map (sign k a ≫ b) (J.a t) =
      sign k ((homotopy t).map (a ≫ b) (J.a t)) := by
  unfold sign
  split
  · rfl
  · rw [neg_comp,Functor.map_neg]
    rfl

include ar sgn in
lemma onLayers [∀ i : ℤ, (homotopy.{u} i).Additive]
    (coord : Compatible J al W I) {M : Layers V.cpl V.cpl V.cpl}
    (real : WordProduct.Realizes I J M) :
    letI := P.derived
    ∀ (p r : ℕ) (n l : ℤ) (f : J.S (-n) ⟶ layer F F.U p) (g : J.S (-l) ⟶ layer F F.U r),
      M p r n l (p+r : ℕ) (n+l) (by omega) rfl
        ((homotopy _).map f (J.a _)) ((homotopy _).map g (J.a _)) =
      (homotopy _).map ((f ⊗ₘ g) ≫ layerProduct J W al p r) (J.test n l) := by
  let := P.derived
  intro p r n l f g
  let x := (homotopy _).map f (J.a _)
  let y := (homotopy _).map g (J.a _)
  obtain ⟨a,ha,_⟩ := wordRepresentative F I J p n x
  obtain ⟨b,hb,_⟩ := wordRepresentative F I J r l y
  let v := M p r n l (p+r:ℕ) (n+l) (by omega) rfl x y
  obtain ⟨c,hc⟩ := (J.universal (-(n+l)) (layer F F.U (p+r))).surjective v
  change (homotopy _).map c (J.a _) = v at hc
  let w := (J.split (p-n) (r-l) ((p+r:ℕ)-(n+l)) (by omega)).hom ≫
    (a ⊗ₘ b) ≫ concatenate P E R p r
  have z : (I.iso (p+r) (n+l) ((homotopy _).map c (J.a _))).val =
      (homotopy _).map (sign ((p-n)*r) w ≫ attach F (p+r)) (J.a _) := by
    erw [hc,evalSign]
    simpa only [w,Category.assoc] using real p r n l x y a b ha hb
  have u := coord (p+r) (n+l) c _ z
  have v' : raise J (p+r) (n+l) c =
      sign (twist (n+l) (p+r)) (sign ((p-n)*r) w) ≫ writeWord J W (p+r) := by
    rw [← u,Category.assoc]
    have d : readWord J W al (p+r) ≫ writeWord J W (p+r) = 𝟙 _ := wordsRetract W _ _ _ _ _
    erw [d,Category.comp_id]
  have eq : c = (J.split (-n) (-l) (-(n+l)) (by omega)).hom ≫
      (f ⊗ₘ g) ≫ layerProduct J W al p r := by
    apply raise_inj J (p+r) (n+l)
    apply sign_inj ((p:ℤ)*(-l))
    erw [v',pairRead J al ar sgn W p r n l f g,coord p n f a ha,coord r l g b hb,
      tensorSign al ar,postSign,postSign,postSign,postSign,preSign,preSign,
      signParity]
    simp only [w,Category.assoc]
  change v = _
  rw [← hc,eq,Functor.map_comp,ConcreteCategory.comp_apply]
  rfl
end Coordinates

namespace Coordinates
open Normalization
variable {P : Presentation.{u}} (J : Degrees P)

variable [Preadditive Ho.{u}] [∀ i : ℤ, (homotopy.{u} i).Additive]
    {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R} {D : Resolution F F.U}
    {V : Data D} (W : Boundaries V (J.S 1))
    (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
    (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)

include ar in
lemma liftStep (o : Oriented J W) (r p : ℕ) (t l j : ℤ) (hl : t = l+r) (hj : l = j+1)
    (f : J.S l ⟶ cobarObject P E (stage F F.U r) (p+1))
    (g : J.S j ⟶ cobarObject P E (stage F F.U (r+1)) p)
    (h : (W.down l j hj).e _ ((homotopy l).map
      (boundaryMap (E := E) (Y := stage F F.U r) (W.a r) p) ((homotopy l).map f (J.a _))) =
      (homotopy j).map g (J.a _))
    (k : (homotopy l).map (degeneracy P E R (stage F F.U r) p (Fin.last p))
        ((homotopy l).map f (J.a _)) = 0) :
    liftTest J (r+1) t j (by omega) g ≫ up (shifts J) (nextShift J) W (al E) r p =
      sign j (liftTest J r t l hl f) := by
  let b := boundaryMap (E := E) (Y := stage F F.U r) (W.a r) p
  have a : f ≫ b = sign j ((J.split j 1 l hj).hom ≫ right P g (J.S 1)) := by
    apply (J.universal l _).injective
    apply ((W.down l j hj).e _).injective
    dsimp only
    rw [Functor.map_comp,ConcreteCategory.comp_apply]
    exact h.trans (o _ _ hj _ g).symm
  have z : f ≫ degeneracy P E R (stage F F.U r) p (Fin.last p) = 0 := by
    apply (J.universal l _).injective
    dsimp only
    rw [Functor.map_comp,ConcreteCategory.comp_apply,Functor.map_zero]
    exact k
  have w : liftTest J r t l hl f ≫ down (shifts J) (nextShift J) W r p =
      sign j (liftTest J (r+1) t j (by omega) g) := by
    unfold down
    erw [← Category.assoc,liftTest_nat,a,liftSign J ar,postSign,liftTest_one]
  have v : liftTest J r t l hl f ≫ down (shifts J) (nextShift J) W r p ≫
      up (shifts J) (nextShift J) W (al E) r p = liftTest J r t l hl f := by
    rw [down,up,Category.assoc,Iso.hom_inv_id_assoc,rcomp,liftTest_nat,
      recover (al E) (W.split r) _ f z]
  erw [← Category.assoc,w,postSign] at v
  rw [← v]
  unfold sign
  split <;> simp

def Matches (L : ∀ t, Descent V t) : Prop :=
  ∀ t r p (x : cell F F.U t r (p+1)),
    (L t).b r p x =
      (W.down (stem t r) (stem t (r+1)) (by rw [stem_eq,stem_eq]; omega)).e _
        ((homotopy _).map (boundaryMap (E := E) (Y := stage F F.U r) (W.a r) p) x)

include ar in
lemma readStep (o : Oriented J W) (L : ∀ t, Descent V t) (m : Matches J W L)
    (r p s : ℕ) (h : r+p=s) (t n : ℤ) (d : t = s-n)
    (x : (L t).rows.N r p)
    (f : J.S (stem t r) ⟶ cobarObject P E (stage F F.U r) p)
    (hf : (homotopy _).map f (J.a _) = x.val)
    (g : J.S (stem t s) ⟶ layer F F.U s)
    (hg : (homotopy _).map g (J.a _) = (L t).rows.read r p s h.symm x) :
    liftTest J s t (stem t s) (by rw [stem_eq]; omega) g ≫
      includeLayer (shifts J) (nextShift J) W (al E) r p s h =
      sign (twist n p) (liftTest J r t (stem t r) (by rw [stem_eq]; omega) f) := by
  induction p generalizing r with
  | zero =>
    subst s
    have eq : g = f := (J.universal _ _).injective (hg.trans hf.symm)
    subst g
    erw [includeLayer,Category.comp_id,twist]
    simp only [sign,Even.zero,ite_true]
    rfl
  | succ p ih =>
    let y := (L t).rows.desuspend r p x
    obtain ⟨a,ha⟩ := (J.universal (stem t (r+1))
      (cobarObject P E (stage F F.U (r+1)) p)).surjective y.val
    have b := ih (r+1) (by omega) y a ha (by
      erw [Rows.read,AddEquiv.trans_apply] at hg
      exact hg)
    have c := liftStep J W al ar o r p t (stem t r) (stem t (r+1))
      (by rw [stem_eq]; omega) (by rw [stem_eq,stem_eq]; omega) f a
      (by erw [hf,← m]; exact ha.symm)
      (by erw [hf]; exact (((L t).rows.reduce r p _).mp x.property).1)
    have e : twist n (p+1) = twist n p + stem t (r+1) := by
      rw [twist,stem_eq]
      omega
    erw [includeLayer,← Category.assoc,b,postSign,c,signAdd,e]

omit [Preadditive Ho.{u}] [∀ i : ℤ, (homotopy.{u} i).Additive] in
lemma atStem (p : ℕ) (t n : ℤ) (h : t = p-n) (x : cell F F.U t p 0)
    (f : J.S (-n) ⟶ layer F F.U p)
    (w : reindex V p t n h x = (homotopy _).map f (J.a _)) :
    ∃ g : J.S (stem t p) ⟶ layer F F.U p, (homotopy _).map g (J.a _) = x ∧
      liftTest J p t (stem t p) (by rw [stem_eq]; omega) g =
      (J.split (-n) p t (by omega)).hom ≫ right P f (shifts J p) := by
  have aux (j : ℤ) (hj : j = -n) (y : group (layer F F.U p) j)
      (a : (eqToIso (congrArg (group (layer F F.U p)) hj)).hom y =
        (homotopy _).map f (J.a _)) :
      ∃ g : J.S j ⟶ layer F F.U p, (homotopy _).map g (J.a _) = y ∧
        liftTest J p t j (by omega) g =
        (J.split (-n) p t (by omega)).hom ≫ right P f (shifts J p) := by
    subst j
    exact ⟨f,a.symm,rfl⟩
  exact aux _ (by rw [stem_eq]; omega) x w

omit [Preadditive Ho.{u}] [∀ i : ℤ, (homotopy.{u} i).Additive] in
lemma liftZero (p : ℕ) (t : ℤ) (a : J.S t ⟶ vertices P E p) :
    liftTest J 0 t t (by omega) (a ≫ attach F p) ≫
      (wordIso (shifts J) J.zero F p).hom = a := by
  let := P.derived
  let := attachIso F p
  change ((J.split t 0 t (by omega)).hom ≫ (a ≫ attach F p) ▷ J.S 0) ≫
    ((cobarObject P E F.U p ◁ J.zero.hom) ≫ (ρ_ _).hom) ≫ inv (attach F p) = _
  erw [Category.assoc,Category.assoc,← whisker_exchange_assoc,← Category.assoc,
    J.right,rightUnitor_naturality_assoc,Iso.inv_hom_id_assoc,Category.assoc,
    IsIso.hom_inv_id,Category.comp_id]

include ar in
lemma identified (o : Oriented J W) (L : ∀ t, Descent V t) (m : Matches J W L)
    (I : Identification V) (hi : ∀ p n, I.iso p n = (Cobar.fromWords L p _ n rfl).symm) :
    Compatible J al W I := by
  intro p n f a h
  let x := I.iso p n ((homotopy _).map f (J.a _))
  let y := (L (p-n)).first p x
  have w : reindex V p (p-n) n rfl ((L (p-n)).rows.read 0 p p (by omega) y) =
      (homotopy _).map f (J.a _) := by
    change Cobar.fromWords L p (p-n) n rfl x = _
    unfold x
    rw [hi,AddEquiv.apply_symm_apply]
  obtain ⟨g,hg,eq⟩ := atStem J p (p-n) n rfl _ f w
  have b := readStep J W al ar o L m 0 p p (zero_add p) (p-n) n rfl y
    (a ≫ attach F p) h.symm g hg
  rw [eq] at b
  unfold readWord toWords raise
  erw [← Category.assoc,b,postSign,liftZero]
end Coordinates

namespace Coordinates
open Tower.Completed Normalization
variable {P : Presentation.{u}} [Preadditive Ho.{u}] [∀ i : ℤ, (homotopy.{u} i).Additive]
    {E : Ho.{u}} {R : StableRing P E} {F : Fiber P R} {D : Resolution F F.U}
    {V : Data D} (S : SphereSystem P) (W : Boundaries V (S.S 1))
    (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
    (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)

include ar in
lemma realizesProduct (hw : W.down = lowerShift S.cal) {M : Layers V.cpl V.cpl V.cpl}
    (real : WordProduct.Realizes (identification (descend (al E) W)) (degrees S) M) :
    letI := P.derived
    ∀ (p r : ℕ) (n l : ℤ) (f : S.S (-n) ⟶ layer F F.U p) (g : S.S (-l) ⟶ layer F F.U r),
      M p r n l (p+r : ℕ) (n+l) (by omega) rfl
        ((homotopy _).map f (S.a _)) ((homotopy _).map g (S.a _)) =
      (homotopy _).map ((f ⊗ₘ g) ≫ layerProduct (degrees S) W al p r) ((degrees S).test n l) := by
  let := P.derived
  let := P.braiding
  have sg := Cobar.signs S (evaluation S) (fun _ _ _ => rfl) ar al
  have m : Matches (degrees S) W (descend (al E) W) := fun _ _ _ _ => rfl
  have c := identified (degrees S) W al ar (orientation S W hw) _ m
    (identification (descend (al E) W)) (fun _ _ => rfl)
  exact onLayers (degrees S) al ar sg W _ c real
end Coordinates

namespace Coordinates
open Tower.Completed Normalization

/-- Choose universal classes using the calibration of the given resolution.
The splitting maps are kept fixed. -/
lemma calibrated (S : SphereSystem P) (V : Data D) :
    ∃ J : SphereSystem P, J.cal.e = V.model.e := by
  let := P.derived
  let := P.braiding
  let K := TowerSpheres.calibrate P (S.S 1) V.model.hs V.model.e S.cal.compare
  obtain ⟨u,h⟩ := TowerBoundary.adjust S K.shift
  let b (j : ℤ) := (u j).hom.app (S.S j) (S.a j)
  have nat (j : ℤ) {X : Ho.{u}} (f : S.S j ⟶ X) :
      (homotopy j).map f (b j) = (u j).hom.app X ((homotopy j).map f (S.a j)) :=
    ConcreteCategory.congr_hom ((u j).hom.naturality f).symm _
  have step (j : ℤ) : (K.shift j).hom.app (S.S j) (b j) =
      (u (j+1)).hom.app _ ((S.cal.shift j).hom.app _ (S.a j)) :=
    ConcreteCategory.congr_hom (h j _) _
  have un (j : ℤ) : Universal (S.S j) j (b j) := TowerBoundary.autUniversal (S.universal j) _
  refine ⟨⟨S.S,b,un,S.zero,S.split,fun i j k h => TowerSpheres.transport (un k)
    (S.split i j k h),S.leftUnit,S.rightUnit,S.assoc,K,?_,?_⟩,rfl⟩
  · intro j
    rw [step,nat,S.suspend]
    rfl
  · intro j
    erw [step,nat,← ConcreteCategory.comp_apply,← (u (j+1)).hom.naturality,
      ConcreteCategory.comp_apply,S.interchange,TowerBoundary.sign_map]

lemma boundarySystem [Preadditive Ho.{u}] (S : SphereSystem P) (V : Data D)
    (h : S.cal.e = V.model.e) :
    ∃ W : Boundaries V (S.S 1), W.down = lowerShift S.cal ∧
      (∀ r, insert P R (stage F F.U r) ≫ W.a r = 0) ∧
      ∀ r, W.a r ≫ right P (step F F.U r (D.localStage r)) (S.S 1) = 0 := by
  let := P.derived
  let := P.braiding
  obtain ⟨pr,_⟩ := Triangles.additive.{u}
  let adj := RightBasis.leftAdjoints P
  have left (Y : Ho.{u}) : (tensorLeft Y).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight Y).symm
  have tr (r : ℕ) := outTriangle Triangles.exactness pr S.cal (V.model.cone r)
  refine ⟨{ a := fun r => edge S.cal (V.model.cone r)
            split := fun r => (edgeSplit R S.cal (V.model.cone r) Triangles.exactness
              pr left (RightBasis.leftAdjoints P)).some
            down := lowerShift S.cal
            realizes := ?_ },rfl,fun r => (tr r).2.1.zero,fun r => (tr r).2.2.zero⟩
  intro r l j a x
  rw [Cobar.realizes,h,show S.cal.hs = V.model.hs from Subsingleton.elim _ _]
  rfl
end Coordinates

namespace Normalization
open Cochain
section
variable (J : Degrees P) [Preadditive Ho.{u}] (p r : ℕ) {A B X Y Z U : Ho.{u}}

def suspendPair (v : smash P X Y ⟶ Z) :
    smash P (smash P X (shifts J p)) (smash P Y (shifts J r)) ⟶
    smash P Z (shifts J (p+r)) :=
  (-1:ℤ)^(p*r) • ((shiftIso J p r X Y).hom ≫ right P v (shifts J (p+r)))

lemma pairOnto (a : smash P (smash P X (shifts J p)) (smash P Y (shifts J r)) ⟶
    smash P Z (shifts J (p+r))) :
    ∃ v : smash P X Y ⟶ Z, suspendPair J p r v = a := by
  refine ⟨removeShift J p r ((-1:ℤ)^(p*r) • a),?_⟩
  rw [suspendPair,removeShift_spec,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

lemma pairInj {v w : smash P X Y ⟶ Z} (h : suspendPair J p r v = suspendPair J p r w) :
    v = w := by
  let := P.derived
  let := invertible J (p+r)
  apply (tensorRight (shifts J (p+r))).map_injective
  apply (cancel_epi (shiftIso J p r X Y).hom).mp
  have k := congrArg ((-1:ℤ)^(p*r) • ·) h
  simp only [suspendPair,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul] at k
  exact k

lemma pairPost (v : smash P X Y ⟶ Z) (w : Z ⟶ U) :
    suspendPair J p r (v ≫ w) = suspendPair J p r v ≫ right P w (shifts J (p+r)) := by
  rw [suspendPair,suspendPair,zsmul_comp,Category.assoc,rcomp]

lemma pairPre (f : A ⟶ X) (g : B ⟶ Y) (v : smash P X Y ⟶ Z) :
    letI := P.derived
    suspendPair J p r ((f ⊗ₘ g) ≫ v) =
      (right P f (shifts J p) ⊗ₘ right P g (shifts J r)) ≫ suspendPair J p r v := by
  let := P.derived
  let := P.braiding
  rw [suspendPair,suspendPair,comp_zsmul]
  congr 1
  simp only [shiftIso,Iso.trans_hom,Functor.mapIso_hom,right,comp_whiskerRight,Category.assoc]
  rw [← tensorHom_id f,← tensorHom_id g,tensorμ_natural_assoc,id_tensorHom_id]
  erw [tensorHom_id,whisker_exchange_assoc]
  rfl
end

section
variable (J : Degrees P) [Preadditive Ho.{u}] (W : Boundaries V (J.S 1))
    (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
    (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)

include ar in
lemma suspendedCycle {X : Ho.{u}} (p : ℕ) (f : X ⟶ layer F F.U p)
    (hf : f ≫ layerDifferential W p = 0) :
    right P f (shifts J p) ≫ suspendedD W (shifts J) (nextShift J) p = 0 := by
  let := P.derived
  change right P f _ ≫ (right P (W.a p) _ ≫ (pack (shifts J) (nextShift J) p _).hom) ≫
    right P (insert P R _) _ = _
  rw [Category.assoc,← packNat,← Category.assoc (right P (W.a p) _),rcomp,← Category.assoc,rcomp]
  unfold layerDifferential at hf
  rw [hf,show right P (0 : X ⟶ smash P (layer F F.U (p+1)) (J.S 1)) (shifts J p) = 0
    from (tensorRight _).map_zero _ _,zero_comp]

include ar in
lemma suspendedKilled
    (z : ∀ n, W.a n ≫ right P (step F F.U n (D.localStage n)) (J.S 1) = 0)
    (n : ℕ) : suspendedEdge W (shifts J) (nextShift J) n ≫
      right P (step F F.U n (D.localStage n)) (shifts J (n+1)) = 0 := by
  let := P.derived
  change (right P (W.a n) _ ≫ (pack (shifts J) (nextShift J) n _).hom) ≫ _ = _
  rw [Category.assoc,← packNat,← Category.assoc,rcomp,z]
  rw [show right P (0 : layer F F.U n ⟶ smash P (stage F F.U n) (J.S 1)) (shifts J n) = 0
    from (tensorRight _).map_zero _ _,zero_comp]

def lowerZero (D : Resolution F F.U) (J : Degrees P) {X : Ho.{u}} :
    (n : ℕ) → (X ⟶ smash P (stage F F.U n) (shifts J n)) → Prop
  | 0, f => f = 0
  | n+1, f => f ≫ right P (step F F.U n (D.localStage n)) (shifts J (n+1)) = 0

include ar in
lemma lowerKilled (p r : ℕ) {X Y : Ho.{u}} (v : smash P X Y ⟶ stage F F.U (p+r))
    (h : lowerZero D J (p+r) (suspendPair J p r v)) : Killed D (p+r) v := by
  let := P.derived
  have aux (n : ℕ) (v : smash P X Y ⟶ stage F F.U n)
      {T : Ho.{u}} (i : T ≅ smash P (smash P X Y) (shifts J n))
      (k : ℕ) (h : lowerZero D J n ((-1:ℤ)^k • (i.hom ≫ right P v (shifts J n)))) :
      Killed D n v := by
    have inj {A : Ho.{u}} (a : smash P X Y ⟶ A)
        (ha : (-1:ℤ)^k • (i.hom ≫ right P a (shifts J n)) = 0) : a = 0 := by
      let := invertible J n
      apply (tensorRight (shifts J n)).map_injective
      apply (cancel_epi i.hom).mp
      rw [Functor.map_zero,comp_zero]
      have e := congrArg ((-1:ℤ)^k • ·) ha
      simp only [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,smul_zero] at e
      exact e
    cases n with
    | zero => exact inj v h
    | succ n =>
      apply inj (v ≫ step F F.U n (D.localStage n))
      rw [lowerZero,zsmul_comp,Category.assoc,rcomp] at h
      exact h
  exact aux _ v (shiftIso J p r X Y) (p*r) h

local notation "Q" => suspendedLayer F F.U (shifts J)
local notation "d" => suspendedD W (shifts J) (nextShift J)

include al ar in
lemma restricted
    (z : ∀ n, W.a n ≫ right P (step F F.U n (D.localStage n)) (J.S 1) = 0) :
    letI := P.derived
    ∀ (a b : Operation Q), a 0 0 0 = b 0 0 0 → Homotopic d a b →
    ∀ (n p r : ℕ), p+r = n →
    ∃ t : Q p ⊗ Q r ⟶ smash P (stage F F.U n) (shifts J n), lowerZero D J n t ∧
      ∀ {X Y : Ho.{u}} (f : X ⟶ Q p) (g : Y ⟶ Q r), f ≫ d p = 0 → g ≫ d r = 0 →
        (f ⊗ₘ g) ≫ (a n p r - b n p r) =
          (f ⊗ₘ g) ≫ t ≫ suspendedInsert F F.U (shifts J) n := by
  let := P.derived
  rintro a b h ⟨k,hk⟩ n p r e
  cases n with
  | zero =>
    obtain rfl : p = 0 := by omega
    obtain rfl : r = 0 := by omega
    refine ⟨0,rfl,?_⟩
    intros
    rw [h,sub_self,zero_comp]
  | succ n =>
    refine ⟨k n p r ≫ suspendedEdge W (shifts J) (nextShift J) n,?_,?_⟩
    · rw [lowerZero,Category.assoc,suspendedKilled J W ar z,comp_zero]
    intro X Y f g hf hg
    refine restrictHomotopy f g (d p) (d r) ((-1:ℤ)^r • k (n+1) (p+1) r)
      (k (n+1) p (r+1)) _ _ ?_ hf hg
    rw [hk n p r e,add_assoc,Category.assoc]
    rfl

include ar in
lemma pairSub (p r : ℕ) {X Y Z : Ho.{u}} (v w : smash P X Y ⟶ Z) :
    suspendPair J p r (v - w) = suspendPair J p r v - suspendPair J p r w := by
  let := P.derived
  have a : right P (v - w) (shifts J (p+r)) =
      right P v (shifts J (p+r)) - right P w (shifts J (p+r)) :=
    (tensorRight (shifts J (p+r))).map_sub
  rw [suspendPair,a,comp_sub,smul_sub,suspendPair,suspendPair]

include ar in
theorem residual
    (zero : ∀ n, insert P R (stage F F.U n) ≫ W.a n = 0)
    (z : ∀ n, W.a n ≫ right P (step F F.U n (D.localStage n)) (J.S 1) = 0)
    (v : ∀ p r, smash P (layer F F.U p) (layer F F.U r) ⟶ layer F F.U (p+r))
    (first : v 0 0 = layerProduct J W al 0 0) :
    letI := P.derived
    ∀ a : Operation Q, Chain d a → (∀ p r, a (p+r) p r = suspendPair J p r (v p r)) →
    ∀ p r, ∃ t : smash P (layer F F.U p) (layer F F.U r) ⟶ stage F F.U (p+r),
      Killed D (p+r) t ∧
      ∀ {X Y : Ho.{u}} (f : X ⟶ layer F F.U p) (g : Y ⟶ layer F F.U r),
        f ≫ layerDifferential W p = 0 → g ≫ layerDifferential W r = 0 →
        (f ⊗ₘ g) ≫ (v p r - layerProduct J W al p r) =
          (f ⊗ₘ g) ≫ t ≫ insert P R (stage F F.U (p+r)) := by
  let := P.derived
  intro a ha hv p r
  let b := product W (shifts J) (nextShift J) J.zero al
  have hb (p r : ℕ) : b (p+r) p r = suspendPair J p r (layerProduct J W al p r) :=
    productShift J W al p r
  have h : a 0 0 0 = b 0 0 0 :=
    (hv 0 0).trans ((congrArg (suspendPair J 0 0) first).trans (hb 0 0).symm)
  have k := compareProduct W (shifts J) (nextShift J) J.zero al ar zero a ha h
  obtain ⟨u,hu,e⟩ := restricted J W al ar z a b h k (p+r) p r rfl
  obtain ⟨t,rfl⟩ := pairOnto J p r u
  refine ⟨t,lowerKilled J ar p r t hu,?_⟩
  intro X Y f g hf hg
  apply pairInj J p r
  rw [pairPre,pairPre,pairSub J ar,← hv,← hb,pairPost]
  exact e _ _ (suspendedCycle J W ar p f hf) (suspendedCycle J W ar r g hg)
end
end Normalization

namespace Normalization
open Cochain
open Tower.Completed (degrees)

variable [Preadditive Ho.{u}]
  (S : SphereSystem P) (W : Boundaries V (S.S 1))
  (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
  (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)

include ar in
/-- The operation transferred from concatenation uses the same signed
suspensions as the product supplied by the tower windows. -/
lemma layerChain : CobarWindowSpec.ChainPair S W.a (layerProduct (degrees S) W al) := by
  let J := degrees S
  exact ⟨product W (shifts J) (nextShift J) J.zero al,
    productChain W (shifts J) (nextShift J) J.zero al ar, productShift J W al⟩

include ar in
/-- Compare the product of the strict windows with the normalized one.
The homotopy corrects the stage maps and gives a boundary on pairs of cycles. -/
theorem compareLayers [∀ j : ℤ, (homotopy.{u} j).Additive]
    (hz : ∀ p, step F F.U p (D.localStage p) ≫ insert P R (stage F F.U p) = 0)
    (zero : ∀ n, insert P R (stage F F.U n) ≫ W.a n = 0)
    (z : ∀ n, W.a n ≫ right P (step F F.U n (D.localStage n)) (S.S 1) = 0)
    (B : Pairing V V V (degrees S) (localMul F) U U U)
    (chain : CobarWindowSpec.ChainPair S W.a B.layerMap) :
    (∃ T : TowerRealizationSpec.Pair D D D (localMul F), T.q = layerProduct (degrees S) W al) ∧
    ∀ M : Layers V.cpl V.cpl V.cpl,
      CobarChainPage.OnLayers S (layerProduct (degrees S) W al) M →
      ∀ p r n l a b ha hb x y, Couples.Z V.cpl 1 p n x → Couples.Z V.cpl 1 r l y →
        Couples.B V.cpl 1 a b (B.raw p r n l a b ha hb x y - M p r n l a b ha hb x y) := by
  let := P.derived
  let J := degrees S
  obtain ⟨a,ha,hv⟩ := chain
  have h := B.first.trans (atZero J W al).symm
  choose t ht e using residual J W al ar zero z B.layerMap h a ha hv
  constructor
  · refine adjustStages B t ht hz al ar _ ?_ h.symm
    intro p r
    exact e p r (insert P R _) (insert P R _)
      (by rw [layerDifferential,← Category.assoc,zero,zero_comp])
      (by rw [layerDifferential,← Category.assoc,zero,zero_comp])
  · intro M ev
    apply sameClasses B t ht _ ev
    intro p r n l f g hf hg
    exact e p r f g (cycleDifferential W J p n f hf) (cycleDifferential W J r l g hg)
end Normalization

namespace Transfer
open Products Couples

variable {C : Couple.{u}} {S : Sequence C} {L M : Layers C C C}

def SameClasses (L M : Layers C C C) : Prop :=
  ∀ p q n m a b ha hb x y, Z C 1 p n x → Z C 1 q m y →
    Couples.B C 1 a b (L p q n m a b ha hb x y - M p q n m a b ha hb x y)

lemma cycle (S : Sequence C) {t : ℕ} {p n : ℤ} {x : C.E p n}
    (h : Z C (t+1) p n x) : Z C 1 p n x := by
  induction t with
  | zero => exact h
  | succ _ ih => exact ih ((S.nested _ _ _ _).1 h)

lemma boundary (S : Sequence C) {p n : ℤ} {x : C.E p n}
    (h : Couples.B C 1 p n x) (t : ℕ) : Couples.B C (t+1) p n x := by
  induction t with
  | zero => exact h
  | succ _ ih => exact (S.nested _ _ _ _).2.1 ih

def replace {t : ℕ} (old : Product S S S L (t+1)) (h : SameClasses L M) :
    Product S S S M (t+1) where
  mul := old.mul
  reps := by
    intro p q n m a b ha hb x y hx hy
    obtain ⟨hz,e⟩ := old.reps p q n m a b ha hb x y hx hy
    have w := boundary S (h p q n m a b ha hb x y (cycle S hx) (cycle S hy)) t
    have u := Couples.Zsub hz ((S.nested _ _ _ _).2.2 w)
    rw [sub_sub_cancel] at u
    exact ⟨u,e.trans (((S.page _ _ _).eq _ _ hz u).mpr w)⟩

lemma origin (u : Product S S S L 0) (v : Product S S S M 0)
    (h : ∀ n m, L 0 0 n m 0 (n+m) (by omega) rfl = M 0 0 n m 0 (n+m) (by omega) rfl)
    (n m : ℤ) (x : (S.page 0 0 n).G) (y : (S.page 0 0 m).G) :
    u.mul 0 0 n m 0 (n+m) (by omega) rfl x y =
    v.mul 0 0 n m 0 (n+m) (by omega) rfl x y := by
  obtain ⟨a,ha,rfl⟩ := (S.page _ _ _).onto x
  obtain ⟨b,hb,rfl⟩ := (S.page _ _ _).onto y
  obtain ⟨_,hu⟩ := u.reps 0 0 n m 0 (n+m) (by omega) rfl a b ha hb
  obtain ⟨_,hv⟩ := v.reps 0 0 n m 0 (n+m) (by omega) rfl a b ha hb
  rw [hu,hv]
  apply ((S.page _ _ _).eq _ _ _ _).mpr
  rw [h,sub_self]
  exact (S.initial _ _ _).2.mpr rfl

open Multiplication
section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F F.U} {V : Data D}
  {J : Degrees P} {U : Symbols V}
  (B : Pairing V V V J (localMul F) U U U)

/-- Use the adjusted stage maps as well as the new layer product.
Only the representatives change on the later pages. -/
def pairing (T : TowerRealizationSpec.Pair D D D (localMul F))
    (N : Layers V.cpl V.cpl V.cpl)
    (ev : letI := P.derived
          ∀ (p r : ℕ) (n l : ℤ) (f : J.S (-n) ⟶ layer F F.U p) (g : J.S (-l) ⟶ layer F F.U r),
            N p r n l (p+r : ℕ) (n+l) (by omega) rfl
              ((homotopy _).map f (J.a _)) ((homotopy _).map g (J.a _)) =
              (homotopy _).map ((f ⊗ₘ g) ≫ T.q p r) (J.test n l))
    (h : SameClasses B.raw N)
    (page : Product V.pages V.pages V.pages N 0) (law : Leibniz page) :
    Pairing V V V J (localMul F) U U U := by
  have first := T.initial.trans B.first.symm
  let := P.derived
  let pages : ∀ t, Product V.pages V.pages V.pages N t
    | 0 => page
    | t+1 => replace (B.pages (t+1)) h
  refine { B with
    w := T.w, «over» := T.over, left := T.left, right := T.right,
    layerMap := T.q, square := T.square, first := T.initial,
    raw := N, onLayers := ev, pages := pages, derivation := ?_, compatible := ?_ }
  · intro t
    cases t with
    | zero => exact law
    | succ t => exact B.derivation (t+1)
  · intro p r n l t ht x y
    cases t with
    | succ t => exact B.compatible p r n l (t+1) ht x y
    | zero =>
      obtain rfl : p = 0 := by omega
      obtain rfl : r = 0 := by omega
      have h0 : ∀ i j, B.raw 0 0 i j 0 (i+j) (by omega) rfl =
          N 0 0 i j 0 (i+j) (by omega) rfl := by
        intro i j
        ext a b
        obtain ⟨f,rfl⟩ := (J.universal (-i) (layer F F.U 0)).surjective a
        obtain ⟨g,rfl⟩ := (J.universal (-j) (layer F F.U 0)).surjective b
        exact (B.onLayers 0 0 i j f g).trans (by rw [← first]; exact (ev 0 0 i j f g).symm)
      exact (origin (B.pages 0) page h0 n l _ _).symm.trans (B.compatible 0 0 n l 0 ht x y)
end
end Transfer

open Tower.Completed (degrees)
open Normalization (layerProduct layerChain compareLayers)

/-- Use one choice of boundaries for the tower differential, normalization
and evaluation on spheres. The corrected product has the same operation
on all pages after the first, with concatenation on the first page. -/
theorem geometric : CobarGeometricSpec.geometric.{u} := by
  intro P E R comm F
  let := P.derived
  let := F.idempotent
  obtain ⟨pre,pi,al,ar,D,V,S,W,U,B,hw,hz,zero,z,chain⟩ :=
    CobarWindow.withBoundaries comm F
  let := pre
  let := pi
  let I := identification (Cobar.descend (al E) W)
  obtain ⟨M,real,⟨page⟩⟩ := WordProduct.firstPage I (degrees S)
  have ev : CobarChainPage.OnLayers S (layerProduct (degrees S) W al) M :=
    Coordinates.realizesProduct S W al ar hw real
  have law := CobarChainPage.withBoundaries S W al ar hw (layerChain S W al ar) page ev
  obtain ⟨⟨T,hT⟩,same⟩ := compareLayers S W al ar hz zero z B chain
  have evT : CobarChainPage.OnLayers S T.q M := by rw [hT]; exact ev
  let B' := Transfer.pairing B T M evT (same M ev) page law
  refine ⟨D,V,I,degrees S,U,B',T.q,rfl,T.square,?_⟩
  intro N hN
  have eq : N = M := unique hN real
  subst N
  refine ⟨evT,?_⟩
  intro p r n l a b ha hb x y _ _
  change Couples.B V.cpl 1 a b (M p r n l a b ha hb x y - M p r n l a b ha hb x y)
  rw [sub_self]
  exact Couples.Bzero

end IndexGeometry.TOP05.CobarGeometric
