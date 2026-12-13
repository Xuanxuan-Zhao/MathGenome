import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayRelativePairs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outer
open SSet SSet.HomotopyCategory Opposite Long
open Mot Transitions
variable {n : SimplexCategory} {T : SSet.{v+1}}
lemma tileFace (h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}) (x : base.obj (op n))
    (t : n ⟶ ⦋2⦌) (z : T.obj (op n)) {l : SimplexCategory} (p : l ⟶ n) :
    (tile h x t z).restrict p =
      tile h (base.map p.op x) (p ≫ t) (T.map p.op z) := by
  let y : (base ⊗ (Δ[2] ⊗ T)).obj (op n) := (x,stdSimplex.objEquiv.symm t,z)
  have e : (base ⊗ (Δ[2] ⊗ T)).map p.op y =
      (base.map p.op x,stdSimplex.objEquiv.symm (p ≫ t),T.map p.op z) := rfl
  have hnat := NatTrans.naturality_apply (panel h) p.op y
  rw [e] at hnat
  exact hnat.symm

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outer

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing
open HomotopicalAlgebra SSet
variable {A B E Z : SSet.{v}} {i : A ⟶ B} {p : E ⟶ Z} {b : B ⟶ Z}

/-- Only require lifts over the indicated map to the base. -/
def Ext (i : A ⟶ B) (p : E ⟶ Z) (b : B ⟶ Z) : Prop :=
  ∀ a : A ⟶ E, a ≫ p = i ≫ b → ∃ d : B ⟶ E, i ≫ d = a ∧ d ≫ p = b

open Mot Mot.Day Interpolation Opposite Transitions Long
variable {n l k : SimplexCategory} {T : SSet.{v+1}}

lemma trackEq (X Y : Track.{v} n) (e : X.ob = Y.ob) (a : HEq X.act Y.act) : X = Y := by
  cases X; cases Y; cases e; cases a; rfl

lemma trackId (X : Track.{v} n) : X.restrict (𝟙 n) = X := by
  apply trackEq
  · rfl
  apply heq_of_eq
  funext i j m s h
  have e : imageFlag (𝟙 n) s = s := funext fun _ => Set.image_id _
  dsimp only [Track.restrict]
  congr 1

lemma trackComp (X : Track.{v} n) (a : k ⟶ l) (b : l ⟶ n) :
    X.restrict (a ≫ b) = (X.restrict b).restrict a := by
  apply trackEq
  · rfl
  apply heq_of_eq
  funext i j m s h
  have e : imageFlag (a ≫ b) s = imageFlag b (imageFlag a s) :=
    funext fun t => (Set.image_image b.toOrderHom a.toOrderHom (s t)).symm
  dsimp only [Track.restrict]
  congr 1

abbrev domain (T : SSet.{v+1}) : SSet.{v+1} := Δ[2] ⊗ (base ⊗ T)
variable (h : Fin 2 → (T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}))

def endsAt (x : (domain T).obj (op n)) (j : Fin 2) :=
  tile (h j) x.2.1 (stdSimplex.objEquiv x.1) x.2.2

def Data (n : SimplexCategory) :=
  { z : (domain T).obj (op n) × Track.{v} n //
    z.2.Stable (stdSimplex.objEquiv z.1.1) ∧ ∀ j, z.2.atTime j = endsAt h z.1 j }

def face (a : l ⟶ n) (z : Data h n) : Data h l :=
  ⟨((domain T).map a.op z.val.1,z.val.2.restrict a), fun _ _ e m s g =>
    z.property.1 _ _ e m (imageFlag a s) (admissible_image a g), fun j =>
      (congrArg (CoherentSimplex.restrict a) (z.property.2 j)).trans
        (Outer.tileFace (h j) _ _ _ a)⟩

def total : SSet.{v+1} where
  obj m := Data h m.unop
  map a := ↾(face h a.unop)
  map_id m := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    exact Prod.ext (congrArg (fun f : (domain T).obj m ⟶ _ => f z.val.1) ((domain T).map_id m))
      (trackId z.val.2)
  map_comp {r s t} a b := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    exact Prod.ext (congrArg (fun f : (domain T).obj r ⟶ _ => f z.val.1) ((domain T).map_comp a b))
      (trackComp z.val.2 b.unop a.unop)

def proj : total h ⟶ domain T where
  app _ := ↾fun z => z.val.1
  naturality _ _ _ := rfl

variable {d N : ℕ} {W : SSet.{v+1}}

def Relevant (y : (domain.{v} Δ[N]) _⦋d⦌) : Prop :=
  y ∈ (domain Δ[N]).nonDegenerate d ∧
  1 ∈ Set.range (stdSimplex.asOrderHom y.1) ∧
  2 ∈ Set.range (stdSimplex.asOrderHom y.1) ∧
  Function.Surjective (stdSimplex.asOrderHom y.2.2)

def ActiveLift (p : W ⟶ domain Δ[N]) : Prop :=
  ∀ {d : ℕ} (y : (domain.{v} Δ[N]) _⦋d⦌), Relevant y →
    ∀ (j : Fin (d+1)), j.val = 1 →
    stdSimplex.asOrderHom y.1 0 = 0 → stdSimplex.asOrderHom y.1 j = 1 →
    stdSimplex.asOrderHom y.2.2 0 = stdSimplex.asOrderHom y.2.2 j →
    ∀ r : ℕ, base.map (line (Fin.zero_le j)).op y.2.1 =
      arityEdge (some : Fin r → Option (Fin r)) →
    base.map (line (Fin.le_last j)).op y.2.1 = arityEdge (collapse r) →
    Ext (horn d 0).ι p (SSet.yonedaEquiv.symm y)

abbrev lastEdge (d : ℕ) : ⦋1⦌ ⟶ ⦋d+1⦌ :=
  line (Fin.le_last (Fin.last d).castSucc)

def Appended (y : (domain.{v} Δ[N]) _⦋d⦌) {k : ℕ} (i : Fin k)
    (z : (domain.{v} Δ[N]) _⦋d+1⦌) : Prop :=
  (domain Δ[N]).δ (Fin.last (d+1)) z = y ∧
  stdSimplex.asOrderHom z.1 (Fin.last (d+1)) = 2 ∧
  stdSimplex.asOrderHom z.2.2 (Fin.last (d+1)) = stdSimplex.asOrderHom y.2.2 (Fin.last d) ∧
  base.map (lastEdge d).op z.2.1 = arityEdge (r := k) (l := 1) (inert.{v+1} k i)

/-- Boundary of the missing face inside the last horn. -/
def lastRim (d : ℕ) : (∂Δ[d] : SSet.{v}) ⟶ (horn (d+1) (Fin.last (d+1)) : SSet) where
  app m := ↾fun z => ⟨(stdSimplex.δ (Fin.last (d+1))).app m z.val, by
    obtain ⟨j,hj⟩ := (mem_boundary_iff_notMem_range z.val).mp z.property
    refine (mem_horn_iff_notMem_range _ _).mpr ⟨j.castSucc,(Fin.castSucc_lt_last j).ne,?_⟩
    rintro ⟨a,ha⟩
    apply hj
    refine ⟨a,?_⟩
    change (Fin.last (d+1)).succAbove (stdSimplex.asOrderHom z.val a) = j.castSucc at ha
    change stdSimplex.asOrderHom z.val a = j
    simpa using ha⟩
  naturality := by intros; rfl

def OutputLift (p : W ⟶ domain Δ[N]) : Prop :=
  ∀ {d : ℕ} (y : (domain.{v} Δ[N]) _⦋d⦌), Relevant y →
    ∀ k : ℕ, (y.2.1.obj (Fin.last d)).size = k → k ≠ 1 →
    ∀ z : Fin k → (domain Δ[N]) _⦋d+1⦌, (∀ i, Appended y i (z i)) →
    ∀ (a : (∂Δ[d] : SSet) ⟶ W)
      (b : Fin k → ((horn (d+1) (Fin.last (d+1)) : SSet) ⟶ W)),
    a ≫ p = ∂Δ[d].ι ≫ SSet.yonedaEquiv.symm y →
    (∀ i, b i ≫ p = (horn _ _).ι ≫ SSet.yonedaEquiv.symm (z i)) →
    (∀ i, lastRim d ≫ b i = a) →
    ∃ (A : Δ[d] ⟶ W) (B : Fin k → (Δ[d+1] ⟶ W)),
      ∂Δ[d].ι ≫ A = a ∧ A ≫ p = SSet.yonedaEquiv.symm y ∧
      ∀ i, (horn _ _).ι ≫ B i = b i ∧ B i ≫ p = SSet.yonedaEquiv.symm (z i) ∧
        stdSimplex.δ (Fin.last (d+1)) ≫ B i = A

def Expected.horns : Prop :=
  ∀ {F G E : SymmetricMonoidal.{v}} {J : Vertex (strong F G)}
    {f : value F.val 1 ⟶ value G.val 1},
    Compatible.{u,v} E → component (F := F) (G := G) J f →
    (∀ r, CategoricalEquivalence (Operations.restriction.{u,v} f (value E.val 1) r)) →
    ∀ {N : ℕ} {b : Δ[N] ⟶ strong F E}
      (h : Fin 2 → (Δ[N] ⟶ Mapping Δ[2] Monoidal.Ambient.{v})),
    (∀ j, Family.{u,v} J b (h j)) → innerFibrations (proj h) ∧ ActiveLift (proj h)

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing
