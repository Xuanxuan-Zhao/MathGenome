import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FranciaGrading
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SignQuotient
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open GeoVolumeTwo GeoVolumeTwo.SignQuotient
open Specs.GeoVolumeTwo.FranciaGrading
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.FranciaCharts
variable {k : Type u} [Field k] {s : Bool}

def plusEval (k : Type u) [Field k] (i : Fin 2) : R k →ₐ[k] P k :=
  aeval (if i = 0 then ![1,X 0,X 1,X 2] else ![X 0,1,X 1,X 2])
def yEval (k : Type u) [Field k] : R k →ₐ[k] P k := aeval ![X 0,X 1,1,X 2]
def zEval (k : Type u) [Field k] : R k →ₐ[k] P k := aeval ![X 0,X 1,X 2,1]

def Computes (S : Side k s) {d : ℕ} {a : S.ring} (ha : a ∈ S.gr d)
    (ev : R k →ₐ[k] P k) (e : Away S.gr a ≃+* P k) : Prop :=
  ∀ n (b : S.ring) (hb : b ∈ S.gr (n • d)),
    e (Away.mk S.gr ha n b hb) = ev b.val

/-- Clutching description of the total space. The base coordinate t is x₁/x₀.
The two fibre coordinates change by t and t². -/
def plusCharts (S : Side k false) : Prop :=
  ∃ (a : Fin 2 → S.ring) (h : ∀ i, a i ∈ S.gr 1)
    (e : ∀ i, Away S.gr (a i) ≃+* P k),
    (∀ i, (a i).val = x k i ∧ Computes S (h i) (plusEval k i) (e i)) ∧
    (⨆ i, Proj.basicOpen S.gr (a i)) = ⊤ ∧
    let l := (awayMap S.gr (h 1) (show a 0 * a 1 = a 0 * a 1 from rfl)).comp
      (e 0).symm.toRingHom
    let r := (awayMap S.gr (h 0) (mul_comm (a 0) (a 1))).comp (e 1).symm.toRingHom
    letI := l.toAlgebra; IsLocalization.Away (X 0 : P k) (Away S.gr (a 0 * a 1)) ∧
    l (X 0) * r (X 0) = 1 ∧ r (X 1) = l (X 0) * l (X 1) ∧
    r (X 2) = l (X 0) ^ 2 * l (X 2)

def contraction (S : Side k s) (e : S.gr 0 ≃+* A k) :=
  Proj.toSpecZero S.gr ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom)
def baseMap (k : Type u) [Field k] :=
  Spec.map (CommRingCat.ofHom (algebraMap k (A k)))
def vertex (k : Type u) [Field k] :=
  Spec.map (CommRingCat.ofHom (constantCoeff.comp (A k).val.toRingHom))

def negativeCharts (S : Side k true) (e : S.gr 0 ≃+* A k) : Prop :=
  ∃ (b c : S.ring) (hb : b ∈ S.gr 1) (hc : c ∈ S.gr 2)
    (f : Away S.gr b ≃+* P k) (g : Away S.gr c ≃+* invRing k),
    b.val = y k ∧ c.val = z k ∧ Proj.basicOpen S.gr b ⊔ Proj.basicOpen S.gr c = ⊤ ∧
    Computes S hb (yEval k) f ∧
    (∀ n (t : S.ring) (ht : t ∈ S.gr (n • 2)),
      (g (Away.mk S.gr hc n t ht)).val = zEval k t.val) ∧
    ∃ q : PrimeSpectrum (invRing k), q.asIdeal = origin k ∧
      let j := Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Proj.awayι S.gr c hc (by decide)
      IsClosed ({j q} : Set (Proj S.gr)) ∧
      ∀ p : Proj S.gr, ((contraction S e ≫ baseMap k).stalkMap p).hom.FormallySmooth ↔ p ≠ j q

def geometry (S : Side k s) (e : S.gr 0 ≃+* A k) : Prop :=
  let p := contraction S e
  let F := (baseChange (vertex k)).obj (Over.mk p)
  IsIntegral (Proj S.gr) ∧ schemeDimension (Proj S.gr) = 3 ∧
  (∀ t : Proj S.gr, IsIntegrallyClosed ((Proj S.gr).presheaf.stalk t)) ∧
  (∀ U : (Spec (CommRingCat.of (A k))).Opens,
    Disjoint (U : Set _) (Set.range (vertex k)) → IsIso (p ∣_ U)) ∧
  Nonempty (F ≅ LinearAlgebraicGroups.Specs.ProjectiveSpaces.coordinateProjectiveSpace k (ULift.{u} (Fin 2))) ∧
  schemeDimension F.left = 1 ∧
  ∀ t : Proj S.gr, p t ∈ Set.range (vertex k) →
    2 ≤ ringKrullDim ((Proj S.gr).presheaf.stalk t)

def coordinateRings : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    (∀ (S : Side k false) (i : Fin 2) (a : S.ring) (ha : a ∈ S.gr 1), a.val = x k i →
      ∃ e, Computes S ha (plusEval k i) e) ∧
    (∀ (S : Side k true) (b : S.ring) (hb : b ∈ S.gr 1), b.val = y k →
      ∃ e, Computes S hb (yEval k) e) ∧
    (∀ (S : Side k true) (c : S.ring) (hc : c ∈ S.gr 2), c.val = z k →
      ∃ g : Away S.gr c ≃+* invRing k, ∀ n (t : S.ring) (ht : t ∈ S.gr (n • 2)),
        (g (Away.mk S.gr hc n t ht)).val = zEval k t.val)

def result : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    (∀ S : Side k false, plusCharts S) ∧
    (∀ (S : Side k false) (e : S.gr 0 ≃+* A k),
      (∀ f, (e f : R k) = (f.val : R k)) → geometry S e ∧ Smooth (contraction S e ≫ baseMap k)) ∧
    (∀ (S : Side k true) (e : S.gr 0 ≃+* A k),
      (∀ f, (e f : R k) = (f.val : R k)) → geometry S e ∧ negativeCharts S e)
end Specs.GeoVolumeTwo.FranciaCharts
