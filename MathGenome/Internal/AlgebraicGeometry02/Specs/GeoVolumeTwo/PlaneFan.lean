import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricWeil

noncomputable section
open AlgebraicGeometry CategoryTheory Order SchemeFoundations.DivisorSpecs
universe u
namespace GeoVolumeTwo.Plane
open Toric
variable {N : Type u} [AddCommGroup N] (b : Module.Basis (Fin 2) ℤ N)

abbrev I := Fin 3
def v : I → N := ![-(b 0 + b 1), b 0, b 1]
def weight : I → Character N := ![0, b.coord 0, b.coord 1]
def ratio (i j : I) : Character N := weight b j - weight b i

def cone (s : Finset I) : Set (RealSpace N) :=
  {x | ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, i ∉ s → a i = 0) ∧
    x = ∑ i, a i • toReal N (v b i)}
def full := {σ | ∃ s : Finset I, s ≠ Finset.univ ∧ σ = cone b s}
def small := {σ | ∃ s : Finset I, s.card ≤ 1 ∧ σ = cone b s}
def big (i : I) := cone b (Finset.univ.erase i)
lemma big_mem (i : I) : big b i ∈ full b :=
  ⟨_, fun e => Finset.notMem_erase i _ (e.symm ▸ Finset.mem_univ i), rfl⟩

variable {b} {k : Type u} [Field k] (A : Model k (full b))

def U (i : I) : Set A.X.left := Set.range (A.j _ (big_mem b i))

/-- Projective plane by affine gluing. Each monoid is free on the two ratios.
The intersection is D(Xⱼ/Xᵢ), with the change of coordinates
(Xₗ/Xⱼ)(Xⱼ/Xᵢ) = Xₗ/Xᵢ in its actual coordinate ring. -/
def StandardPlane : Prop :=
  (∀ x : A.X.left, ∃ i, x ∈ U A i) ∧
  ∃ z : ∀ i : I, I → chartMonoid (big b i),
    (∀ i j, (z i j).val = ratio b i j) ∧
    (∀ i, ∃ e : chartMonoid (big b i) ≃+ ({j : I // j ≠ i} → ℕ),
      ∀ j l, e (z i j) l = if l.val = j then 1 else 0) ∧
    (∀ i j (p : PrimeSpectrum (chartRing k (big b i))),
      A.j _ (big_mem b i) p ∈ U A j ↔ AddMonoidAlgebra.single (z i j) (1:k) ∉ p.asIdeal) ∧
    (∀ i j l,
      let L := restrictRing k (Set.inter_subset_left (s := big b i) (t := big b j))
      let R := restrictRing k (Set.inter_subset_right (s := big b i) (t := big b j))
      R (AddMonoidAlgebra.single (z j l) 1) * L (AddMonoidAlgebra.single (z i j) 1) =
        L (AddMonoidAlgebra.single (z i l) 1)) ∧
    ∀ j, inclusion k (chartMonoid (big b 0)) (AddMonoidAlgebra.single (z 0 j) 1) =
      chi k (weight b j)

/- As Weil divisors the reduced coordinate hyperplanes have coefficient one
at the codimension-one points outside the corresponding standard open. -/
attribute [local instance] Model.integral Model.locNoeth
def Hyperplanes : Prop :=
  ∃ (r : I ≃ FanRay (full b)) (p : FanRay (full b) ≃ BoundaryPrime A)
    (D : (FanRay (full b) → ℤ) →+ WeilDiv A.X.left),
    (∀ i, (r i).val = v b i) ∧ RayCenters A p ∧ RayOrders A p ∧
    BoundaryMap A p D ∧ Presentation A D ∧
    ∀ i, let H := fun j => D (fun w => if r.symm w = j then 1 else 0)
         (∀ x, weilCoefficient (H i) x = 1 ↔ coheight x = 1 ∧ x ∉ U A i) ∧
         (∀ x, weilCoefficient (H i) x = 0 ∨ weilCoefficient (H i) x = 1) ∧
         QuotientAddGroup.mk' (PrincipalWeil A.X.left) (H i) =
           QuotientAddGroup.mk' (PrincipalWeil A.X.left) (H 0)

def Opens : Prop :=
  (∀ x, x ∈ Set.range A.embedding.left ↔ ∀ i, x ∈ U A i) ∧
  ∀ B : Model k (small b), ∃ f, Induced B A (RingHom.id k) LinearMap.id f ∧
    IsOpenImmersion f ∧ ∀ x, x ∈ Set.range f ↔ ∃ i j, i ≠ j ∧ x ∈ U A i ∧ x ∈ U A j

def fans : Prop :=
  ∀ {N : Type u} [AddCommGroup N] (b : Module.Basis (Fin 2) ℤ N),
    IsFan (full b) ∧ support (full b) = Set.univ ∧ IsFan (small b) ∧ small b ⊆ full b ∧
    (∀ i, cone b {i} = ray (v b i)) ∧ ∀ i, Primitive (v b i)

def geometry : Prop :=
  ∀ {N k : Type u} [AddCommGroup N] [Field k] {b : Module.Basis (Fin 2) ℤ N}
    (A : Model k (full b)), StandardPlane A ∧ Hyperplanes A ∧ Opens A
open CartesianMonoidalCategory ModObj
open scoped CategoryTheory.Obj

/-- The three missing loci in Opens are rational fixed points, including
invariance after arbitrary base change. -/
def fixed : Prop :=
  ∀ {N k : Type u} [AddCommGroup N] [Field k] {b : Module.Basis (Fin 2) ℤ N}
    (A : Model k (full b)) (i : I),
    letI := A.group
    letI := A.action
    ∃ p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.X,
      (∀ x, x ∈ Set.range p.left ↔ ∀ j, x ∈ U A j ↔ j = i) ∧
      ∀ (Z : SchemeOverRing k) (g : Z ⟶ torus k N),
        let x := Over.homMk Z.hom (by simp) ≫ p
        lift g x ≫ leftMap _ A.X = x

end GeoVolumeTwo.Plane
