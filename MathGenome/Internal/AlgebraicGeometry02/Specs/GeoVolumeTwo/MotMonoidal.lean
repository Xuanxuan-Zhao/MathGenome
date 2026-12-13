import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCategories
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreeReduction

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Monoidal
open GeoVolumeTwo.MotYonedaFree.Transport

abbrev Ambient := Mapping (nerve PointedArity.{u+1}) Categories.{u}
def Segal (x : Vertex Ambient.{u}) : Prop :=
  ∀ n, CategoricalEquivalence (segalMap (unname x) n)

def Realizes {A B : SSet.{u}} (a : Relations.Arrow Categories.{u}) (f : A ⟶ B) : Prop :=
  ∃ (s : (a.ob 0).val = A) (t : (a.ob 1).val = B),
    eqToHom s.symm ≫ edgeFunctor a ≫ eqToHom t = f

/-- Represent all the inert comparisons by arrows in the ambient category,
with precomposition detecting the indicated test separately at each level. -/
def Comparisons (r : ℕ → ℕ → Relations.Arrow Ambient.{u}) : Prop :=
  ∃ d : ℕ → Vertex Categories.{u}, (∀ m, underlying (d m) = Δ[m]) ∧
    ∀ x : Vertex Ambient.{u}, ∀ n, ∃ a : Relations.Arrow Categories.{u},
      Realizes a (segalMap (unname x) n) ∧
      ∀ m, Relations.Orthogonal (r n m) x ↔
        ∃ (p : mappingSpace (d m) (Categories.δ 1 a) ⟶ mappingSpace (d m) (Categories.δ 0 a))
          (h : mappingSpace (d m) (Categories.δ 1 a) ⟶ Mapping Δ[2] Categories),
          WeakEquivalence p ∧ h ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ∧
          h ≫ edgeRestriction _ 0 = SSet.const (Named (SSet.yonedaEquiv.symm a)) ∧
          h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _

def relations (r : ℕ → ℕ → Relations.Arrow Ambient.{u}) :=
  Set.range (Function.uncurry r)

/-- Diagonal bar model for the homotopy orbits. Frames at any two vertices
are related by a permutation. The K-simplices in different frames are
reindexings of each other. No stabilizer is divided out of the arrows. -/
structure Tuple (K : SSet.{u}) (m : SimplexCategory) where
  len : ℕ
  move : Index m → Index m → Equiv.Perm (Fin len)
  refl : ∀ i, move i i = Equiv.refl _
  trans : ∀ i j k, (move i j).trans (move j k) = move i k
  entry : Index m → Fin len → K.obj (op m)
  compat : ∀ i j a, entry j (move i j a) = entry i a

variable {K : SSet.{u}} {m l : SimplexCategory}

def Tuple.restrict (x : Tuple K m) (a : l ⟶ m) : Tuple K l where
  len := x.len
  move i j := x.move (a.toOrderHom i) (a.toOrderHom j)
  refl _ := x.refl _
  trans _ _ _ := x.trans _ _ _
  entry i b := K.map a.op (x.entry (a.toOrderHom i) b)
  compat _ _ _ := congrArg (K.map a.op) (x.compat _ _ _)

def tuples (K : SSet.{u}) : SSet.{u} where
  obj m := Tuple K m.unop
  map a := ↾fun x => x.restrict a.unop
  map_id := by
    intro n
    ext x
    change x.restrict (𝟙 _) = x
    simp [Tuple.restrict]
  map_comp := by
    intro n p q a b
    ext x
    change x.restrict (b.unop ≫ a.unop) = (x.restrict a.unop).restrict b.unop
    simp [Tuple.restrict]

def singleton (K : SSet.{u}) : K ⟶ tuples K where
  app _ := ↾fun x => ⟨1, fun _ _ => Equiv.refl _, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ => x, fun _ _ _ => rfl⟩
  naturality _ _ _ := rfl

def block {a b : ℕ} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (a+b)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr p q).trans finSumFinEquiv)

def Tuple.append (x y : Tuple K m) : Tuple K m where
  len := x.len + y.len
  move i j := block (x.move i j) (y.move i j)
  refl i := by ext a; simp [block, x.refl, y.refl]
  trans i j k := by
    ext a
    rw [← x.trans i j k, ← y.trans i j k]
    simp [block]
  entry i a := Sum.elim (x.entry i) (y.entry i) (finSumFinEquiv.symm a)
  compat i j a := by
    simp only [block, Equiv.trans_apply, Equiv.symm_apply_apply]
    cases finSumFinEquiv.symm a <;> simp [x.compat, y.compat]

def append (K : SSet.{u}) : tuples K ⊗ tuples K ⟶ tuples K where
  app _ := ↾fun p => p.1.append p.2
  naturality := by
    intro n p f
    ext z
    symm
    change (z.1.append z.2).restrict f.unop =
      (z.1.restrict f.unop).append (z.2.restrict f.unop)
    dsimp only [Tuple.restrict, Tuple.append]
    congr 1
    funext i a
    cases finSumFinEquiv.symm a <;> rfl

def fold (F : MonoidalDiagram.{u}) : value F 2 ⟶ value F 1 :=
  let f : (⟨2⟩ : PointedArity.{u+1}) ⟶ (⟨1⟩ : PointedArity.{u+1}) := fun _ => some 0
  let e := (nerve.edgeMk f).map F
  eqToHom (congrArg underlying e.src_eq).symm ≫ edgeFunctor e.edge ≫
    eqToHom (congrArg underlying e.tgt_eq)

def Concatenates (F : MonoidalDiagram.{u}) (s : tuples K ⟶ value F 1) : Prop :=
  ∃ t : tuples K ⊗ tuples K ⟶ value F 2,
    NaturallyEquivalent (t ≫ projection F 2 0) (CartesianMonoidalCategory.fst _ _ ≫ s) ∧
    NaturallyEquivalent (t ≫ projection F 2 1) (CartesianMonoidalCategory.snd _ _ ≫ s) ∧
    NaturallyEquivalent (t ≫ fold F) (append K ≫ s)

abbrev ev := MappingCore.evaluate (J := nerve PointedArity.{u+1}) Categories.{u}
  (nerveEquiv.symm (⟨1⟩ : PointedArity.{u+1}))

/-- Restriction of strong functors by evaluation at one and precomposition
with the generating functor. The triangle records this composite in families. -/
def Free (F : SymmetricMonoidal.{u}) (s : tuples K ⟶ value F.val 1) : Prop :=
  ∃ a : Relations.Arrow Categories.{u}, Realizes a (singleton K ≫ s) ∧
    Categories.δ 0 a = ev.app _ (Named F.val) ∧
    ∀ G : SymmetricMonoidal.{u},
      ∃ (p : mappingSpace (Named F.val) (Named G.val) ⟶
           mappingSpace (Categories.δ 1 a) (ev.app _ (Named G.val)))
        (h : mappingSpace (Named F.val) (Named G.val) ⟶ Mapping Δ[2] Categories),
        WeakEquivalence p ∧ h ≫ edgeRestriction _ 2 =
          SSet.const (Named (SSet.yonedaEquiv.symm a)) ∧
        h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map ev ∧
        h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _

namespace Expected

def ambient : Prop := Presentable.{u+1,u} Ambient.{u}

def comparisons : Prop := ∃ r : ℕ → ℕ → Relations.Arrow Ambient.{u}, Comparisons r

def reflection : Prop :=
  ∃ (r : ℕ → ℕ → Relations.Arrow Ambient.{u}) (D : SSet.{u+1})
    (L : Ambient ⟶ D) (i : D ⟶ Ambient.{u}),
    Comparisons r ∧ (∀ x, Relations.Local (relations r) x ↔ Segal x) ∧
    Presentable.{u+1,u} D ∧ Relations.LocalImage (relations r) i ∧
    Relations.UnitProperty (relations r) L i ∧ Relations.Preserves.{u+1,u} L ∧
    HasSmallColimits.{u+1,u} D

def tupleCategory : Prop := ∀ K : SSet.{u}, K.Quasicategory → (tuples K).Quasicategory

def free : Prop :=
  ∀ K : SSet.{u}, K.Quasicategory →
    ∃ (F : SymmetricMonoidal.{u}) (s : tuples K ⟶ value F.val 1),
      CategoricalEquivalence s ∧ Concatenates F.val s ∧ Free F s

end Expected
end GeoVolumeTwo.Mot.Monoidal
