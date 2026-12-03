import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.Algebra.Homology.TotalComplex

/-! The filtered homology spectral sequence and the column comparison for a sum total. -/

namespace Specs.KTheoryFoundations.Topology.FilteredColumns

open CategoryTheory
open HomologicalComplex₂

noncomputable section

set_option maxHeartbeats 800000

universe u v

variable {R : Type u} [CommRing R]

abbrev Complex (R : Type u) [CommRing R] := ChainComplex (ModuleCat.{v} R) ℕ
abbrev Bicomplex (R : Type u) [CommRing R] := ChainComplex (Complex.{u,v} R) ℕ
abbrev Filtration (C : Complex.{u,v} R) := (p : ℤ) → (n : ℕ) → Submodule R (C.X n)

def boundary (C : Complex.{u,v} R) (n : ℕ) :=
  (C.d n (n - 1)).hom

structure IsFiltration {C : Complex.{u,v} R} (F : Filtration C) : Prop where
  mono : ∀ n, Monotone (fun p => F p n)
  differential : ∀ p n, F p n ≤ (F p (n - 1)).comap (boundary C n)
  below : ∀ p n, p < 0 → F p n = ⊥
  above : ∀ (p : ℤ) (n : ℕ), (n : ℤ) ≤ p → F p n = ⊤

structure FilteredComplex (R : Type u) [CommRing R] where
  C : Complex.{u,v} R
  F : Filtration C
  valid : IsFiltration F

def Preserves {C D : Complex.{u,v} R} (F : Filtration C) (G : Filtration D)
    (f : C ⟶ D) : Prop :=
  ∀ p n, F p n ≤ (G p n).comap (f.f n).hom

def PreservesHomotopy {C D : Complex.{u,v} R} (F : Filtration C) (G : Filtration D)
    {f g : C ⟶ D} (H : Homotopy f g) : Prop :=
  ∀ p n, F p n ≤ (G p (n + 1)).comap (H.hom n (n + 1)).hom

def Z {C : Complex.{u,v} R} (F : Filtration C) (r p : ℤ) (n : ℕ) :
    Submodule R (C.X n) :=
  F p n ⊓ (F (p - r) (n - 1)).comap (boundary C n)

def relations {C : Complex.{u,v} R} (F : Filtration C) (r p : ℤ) (n : ℕ) :
    Submodule R (Z F r p n) :=
  (Z F (r - 1) (p - 1) n ⊔
    (Z F (r - 1) (p + r - 1) (n + 1)).map (C.d (n + 1) n).hom).comap
      (Z F r p n).subtype

abbrev PageQuotient {C : Complex.{u,v} R} (F : Filtration C) (r p : ℤ) (n : ℕ) :=
  Z F r p n ⧸ relations F r p n

def homologyFiltration {C : Complex.{u,v} R} (F : Filtration C) (p : ℤ) (n : ℕ) :
    Submodule R (C.homology n) :=
  ((F p n).comap (C.iCycles n).hom).map (C.homologyπ n).hom

abbrev GradedHomology {C : Complex.{u,v} R} (F : Filtration C) (p : ℤ) (n : ℕ) :=
  homologyFiltration F p n ⧸
    (homologyFiltration F (p - 1) n).comap (homologyFiltration F p n).subtype

abbrev pageShape (r : ℤ) := ComplexShape.spectralSequenceNat (-r, r - 1)
abbrev Sequence (R : Type u) [CommRing R] :=
  SpectralSequence (ModuleCat.{v} R) pageShape 1

structure Realization (A : FilteredComplex.{u,v} R) where
  sequence : Sequence.{u,v} R
  model (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ) :
    (sequence.page r hr).X a ≃ₗ[R] PageQuotient A.F r a.1 (a.1 + a.2)
  differential (r : ℤ) (hr : 1 ≤ r) (a b : ℕ × ℕ) (hab : (pageShape r).Rel a b)
      (x : Z A.F r a.1 (a.1 + a.2)) :
    ∃ (y : Z A.F r b.1 (b.1 + b.2)) (h : a.1 + a.2 - 1 = b.1 + b.2),
      y.val = (eqToHom (congrArg A.C.X h)) (boundary A.C (a.1 + a.2) x.val) ∧
      model r hr b ((sequence.page r hr).d a b
        ((model r hr a).symm (Submodule.Quotient.mk x))) = Submodule.Quotient.mk y
  transition (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ) (x : Z A.F (r + 1) a.1 (a.1 + a.2)) :
    ∃ (y : Z A.F r a.1 (a.1 + a.2)) (z : (sequence.page r hr).cycles a),
      y.val = x.val ∧
      model r hr a ((sequence.page r hr).iCycles a z) = Submodule.Quotient.mk y ∧
      model (r + 1) (by omega) a ((sequence.iso r (r + 1) a rfl hr).hom
        ((sequence.page r hr).homologyπ a z)) = Submodule.Quotient.mk x
  stable (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ) (_ : (a.1 : ℤ) < r) (_ : (a.2 : ℤ) + 1 < r) :
    (sequence.page r hr).X a ≃ₗ[R] GradedHomology A.F a.1 (a.1 + a.2)
  stableOnCycles (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ) (hp : (a.1 : ℤ) < r)
      (hq : (a.2 : ℤ) + 1 < r) (x : Z A.F r a.1 (a.1 + a.2)) :
    ∃ (z : A.C.cycles (a.1 + a.2)) (y : homologyFiltration A.F a.1 (a.1 + a.2)),
      A.C.iCycles (a.1 + a.2) z = x.val ∧
      y.val = A.C.homologyπ (a.1 + a.2) z ∧
      stable r hr a hp hq ((model r hr a).symm (Submodule.Quotient.mk x)) =
        Submodule.Quotient.mk y
  bounded (n : ℕ) : homologyFiltration A.F (-1) n = ⊥ ∧ homologyFiltration A.F n n = ⊤

structure Construction (R : Type u) [CommRing R] where
  realize : (A : FilteredComplex.{u,v} R) → Realization A
  map {A B : FilteredComplex.{u,v} R} (f : A.C ⟶ B.C) (hf : Preserves A.F B.F f) :
    (realize A).sequence ⟶ (realize B).sequence
  mapOnCycles {A B : FilteredComplex.{u,v} R} (f : A.C ⟶ B.C) (hf : Preserves A.F B.F f)
      (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ) (x : Z A.F r a.1 (a.1 + a.2)) :
    ∃ y : Z B.F r a.1 (a.1 + a.2), y.val = f.f (a.1 + a.2) x.val ∧
      (realize B).model r hr a (((map f hf).hom r hr).f a
        (((realize A).model r hr a).symm (Submodule.Quotient.mk x))) =
          Submodule.Quotient.mk y
  mapId (A : FilteredComplex.{u,v} R) (h : Preserves A.F A.F (𝟙 A.C)) :
    map (𝟙 A.C) h = 𝟙 (realize A).sequence
  mapComp {A B D : FilteredComplex.{u,v} R} (f : A.C ⟶ B.C) (g : B.C ⟶ D.C)
      (hf : Preserves A.F B.F f) (hg : Preserves B.F D.F g) (h : Preserves A.F D.F (f ≫ g)) :
    map (f ≫ g) h = map f hf ≫ map g hg
  mapHomotopy {A B : FilteredComplex.{u,v} R} {f g : A.C ⟶ B.C}
      (hf : Preserves A.F B.F f) (hg : Preserves A.F B.F g)
      (H : Homotopy f g) (hH : PreservesHomotopy A.F B.F H) :
    map f hf = map g hg
  stableNatural {A B : FilteredComplex.{u,v} R} (f : A.C ⟶ B.C) (hf : Preserves A.F B.F f)
      (r : ℤ) (hr : 1 ≤ r) (a : ℕ × ℕ) (hp : (a.1 : ℤ) < r) (hq : (a.2 : ℤ) + 1 < r)
      (x : homologyFiltration A.F a.1 (a.1 + a.2)) :
    ∃ y : homologyFiltration B.F a.1 (a.1 + a.2),
      y.val = HomologicalComplex.homologyMap f (a.1 + a.2) x.val ∧
      (realize B).stable r hr a hp hq
        (((map f hf).hom r hr).f a (((realize A).stable r hr a hp hq).symm
          (Submodule.Quotient.mk x))) = Submodule.Quotient.mk y

def GenericStatement : Prop := ∀ (R : Type u) [CommRing R], Nonempty (Construction.{u,v} R)

abbrev total (B : Bicomplex.{u,v} R) : Complex.{u,v} R :=
  HomologicalComplex₂.total B (ComplexShape.down ℕ)

def columnFiltration (B : Bicomplex.{u,v} R) : Filtration (total B) :=
  fun p n => ⨆ (i : ℕ) (_ : (i : ℤ) ≤ p) (j : ℕ),
    LinearMap.range (ιTotalOrZero B (ComplexShape.down ℕ) i j n).hom

def zeroFiltration (C : Complex.{u,v} R) : Filtration C :=
  fun p _ => if p < 0 then ⊥ else ⊤

abbrev columnInjection (B : Bicomplex.{u,v} R) (p q : ℕ) :=
  ιTotal B (ComplexShape.down ℕ) p q (p + q) rfl

structure ColumnComparison (B : Bicomplex.{u,v} R) (hB : IsFiltration (columnFiltration B))
    (P : Realization (⟨total B, columnFiltration B, hB⟩ : FilteredComplex.{u,v} R)) where
  first (p q : ℕ) : ((B.X p).homology q) ≃ₗ[R] (P.sequence.page 1 le_rfl).X (p, q)
  onCycles (p q : ℕ) (z : (B.X p).cycles q) :
    ∃ x : Z (columnFiltration B) 1 p (p + q),
      x.val = columnInjection B p q ((B.X p).iCycles q z) ∧
      P.model 1 le_rfl (p, q) (first p q ((B.X p).homologyπ q z)) =
        Submodule.Quotient.mk x
  horizontal (p q : ℕ) (x : (B.X (p + 1)).homology q) :
    (P.sequence.page 1 le_rfl).d (p + 1, q) (p, q) (first (p + 1) q x) =
      first p q (HomologicalComplex.homologyMap (B.d (p + 1) p) q x)

structure ColumnConstruction (S : Construction.{u,v} R) where
  valid (B : Bicomplex.{u,v} R) : IsFiltration (columnFiltration B)
  signedBoundary (B : Bicomplex.{u,v} R) (p q : ℕ) :
    columnInjection B p q ≫ (total B).d (p + q) (p + q - 1) =
      (B.d p (p - 1)).f q ≫ ιTotalOrZero B (ComplexShape.down ℕ) (p - 1) q (p + q - 1) +
      ((-1 : ℤˣ) ^ p) •
        ((B.X p).d q (q - 1) ≫ ιTotalOrZero B (ComplexShape.down ℕ) p (q - 1) (p + q - 1))
  comparison (B : Bicomplex.{u,v} R) :
    ColumnComparison B (valid B) (S.realize ⟨total B, columnFiltration B, valid B⟩)
  totalPreserves {B D : Bicomplex.{u,v} R} (f : B ⟶ D) :
    Preserves (columnFiltration B) (columnFiltration D)
      (HomologicalComplex₂.total.map f (ComplexShape.down ℕ))
  natural {B D : Bicomplex.{u,v} R} (f : B ⟶ D) (p q : ℕ) (x : (B.X p).homology q) :
    ((S.map (A := ⟨total B, columnFiltration B, valid B⟩)
      (B := ⟨total D, columnFiltration D, valid D⟩)
      (HomologicalComplex₂.total.map f (ComplexShape.down ℕ))
      (totalPreserves f)).hom 1 le_rfl).f (p, q) ((comparison B).first p q x) =
      (comparison D).first p q (HomologicalComplex.homologyMap (f.f p) q x)
  zeroValid (C : Complex.{u,v} R) : IsFiltration (zeroFiltration C)
  zeroFirst (C : Complex.{u,v} R) (q : ℕ) :
    (C.homology q) ≃ₗ[R]
      ((S.realize ⟨C, zeroFiltration C, zeroValid C⟩).sequence.page 1 le_rfl).X (0, q)
  zeroFirstOnCycles (C : Complex.{u,v} R) (q : ℕ) (z : C.cycles q) :
    ∃ x : Z (zeroFiltration C) 1 0 (0 + q),
      x.val = (eqToHom (congrArg C.X (Nat.zero_add q).symm)) (C.iCycles q z) ∧
      (S.realize ⟨C, zeroFiltration C, zeroValid C⟩).model 1 le_rfl (0, q)
        (zeroFirst C q (C.homologyπ q z)) = Submodule.Quotient.mk x
  zeroInclusion (B : Bicomplex.{u,v} R) : B.X 0 ⟶ total B
  zeroInclusion_f (B : Bicomplex.{u,v} R) (q : ℕ) :
    (zeroInclusion B).f q = ιTotal B (ComplexShape.down ℕ) 0 q q (Nat.zero_add q)
  edgePreserves {C : Complex.{u,v} R} (B : Bicomplex.{u,v} R) (f : C ⟶ B.X 0) :
    Preserves (zeroFiltration C) (columnFiltration B) (f ≫ zeroInclusion B)
  edge {C : Complex.{u,v} R} (B : Bicomplex.{u,v} R) (f : C ⟶ B.X 0) (q : ℕ) (x : C.homology q) :
    ((S.map (A := ⟨C, zeroFiltration C, zeroValid C⟩)
      (B := ⟨total B, columnFiltration B, valid B⟩)
      (f ≫ zeroInclusion B) (edgePreserves B f)).hom 1 le_rfl).f (0, q)
      (zeroFirst C q x) = (comparison B).first 0 q (HomologicalComplex.homologyMap f q x)

def ColumnStatement : Prop :=
  ∀ (R : Type u) [CommRing R] (S : Construction.{u,v} R), Nonempty (ColumnConstruction S)

end

end Specs.KTheoryFoundations.Topology.FilteredColumns
