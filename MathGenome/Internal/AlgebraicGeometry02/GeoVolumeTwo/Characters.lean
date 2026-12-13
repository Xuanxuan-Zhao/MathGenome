import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Characters

noncomputable section
namespace GeoVolumeTwo.Characters
universe u v

abbrev Laurent := @Toric.Laurent.{u, v}
abbrev chi := @Toric.chi.{u, v}
abbrev MonoidRing := @Toric.MonoidRing.{u, v}
abbrev inclusion := @Toric.inclusion.{u, v}
abbrev Exponents := Toric.Exponents
abbrev CoordLaurent := @Toric.CoordLaurent.{u}
abbrev monomialValue := @Toric.monomialValue.{v}
abbrev evalOver := @Toric.evalOver.{u, v}
abbrev eval := @Toric.eval.{u}

end GeoVolumeTwo.Characters

namespace GeoVolumeTwo.Toric
variable (k : Type*) [Field k] {M : Type*} [AddCommGroup M]

@[simp] theorem chi_zero : chi k (0 : M) = 1 := rfl

theorem chi_add (a b : M) : chi k (a + b) = chi k a * chi k b := by
  simp [chi]

theorem chi_isUnit (a : M) : IsUnit (chi k a) := by
  exact ⟨⟨chi k a, chi k (-a), by rw [← chi_add, add_neg_cancel, chi_zero],
    by rw [← chi_add, neg_add_cancel, chi_zero]⟩, rfl⟩

theorem inclusion_injective (S : AddSubmonoid M) : Function.Injective (inclusion k S) :=
  AddMonoidAlgebra.mapDomain_injective (R := k) (f := S.subtype) Subtype.val_injective

@[simp] theorem inclusion_single (S : AddSubmonoid M) (m : S) (c : k) :
    inclusion k S (AddMonoidAlgebra.single m c) = AddMonoidAlgebra.single (m : M) c :=
  AddMonoidAlgebra.mapDomain_single (f := S.subtype)

variable {n : ℕ} {K : Type*} [Field K] [Algebra k K]

theorem evalOver_sum (x : Fin n → Kˣ) (f : CoordLaurent k n) :
    evalOver k x f = ∑ m ∈ f.coeff.support,
      algebraMap k K (f.coeff m) * ∏ i, ((x i ^ m i : Kˣ) : K) := rfl

@[simp] theorem evalOver_chi (x : Fin n → Kˣ) (m : Exponents n) :
    evalOver k x (chi k m) = ∏ i, ((x i ^ m i : Kˣ) : K) := by
  simp [evalOver, chi, monomialValue]

theorem evalOver_zero (x : Fin n → Kˣ) : evalOver k x 0 = 0 := map_zero _

theorem evalOver_const (x : Fin n → Kˣ) (c : k) :
    evalOver k x (algebraMap k (CoordLaurent k n) c) = algebraMap k K c :=
  (evalOver k x).commutes c

theorem evalOver_fin_zero (x : Fin 0 → Kˣ) (f : CoordLaurent k 0) :
    evalOver k x f = algebraMap k K (f.coeff 0) := by
  classical
  rw [evalOver_sum]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [Finset.sum_eq_single 0]
  · intro m _ h
    exact (h (Subsingleton.elim _ _)).elim
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, map_zero]

end GeoVolumeTwo.Toric
