import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Homomorphisms
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.QuotientAlgebra

universe s u v

namespace UniversalAlgebra.Congruence

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B}

/-- A homomorphism constant on the classes of a congruence descends to the quotient. -/
def quotientLift (θ : Congruence M) (h : Hom M N)
    (hh : ∀ a b : A, θ a b → h a = h b) : Hom θ.quotientAlgebra N where
  toFun := Quotient.lift h hh
  map_op' σ q := by
    refine Quotient.induction_on_fintype_pi (S := fun _ => θ.toSetoid) q (fun a => ?_)
    rw [θ.quotientAlgebra_op_mk]
    exact h.map_op' σ a

@[simp]
theorem quotientLift_mk (θ : Congruence M) (h : Hom M N)
    (hh : ∀ a b : A, θ a b → h a = h b) (a : A) :
    θ.quotientLift h hh (Quotient.mk θ.toSetoid a) = h a :=
  rfl

/-- A homomorphism factors through the quotient map exactly when it is constant on classes. -/
theorem quotientFactor_iff (θ : Congruence M) (h : Hom M N) :
    (∃ g : Hom θ.quotientAlgebra N, g.comp θ.quotientMap = h) ↔
      ∀ a b : A, θ a b → h a = h b := by
  constructor
  · rintro ⟨g, hg⟩ a b hab
    calc
      h a = g (θ.quotientMap a) := (DFunLike.congr_fun hg a).symm
      _ = g (θ.quotientMap b) := congrArg g ((θ.quotientMap_eq_iff a b).mpr hab)
      _ = h b := DFunLike.congr_fun hg b
  · intro hh
    exact ⟨θ.quotientLift h hh, Hom.ext (θ.quotientLift_mk h hh)⟩

/-- Surjectivity of the quotient map makes the factorization unique. -/
theorem existsUnique_quotientFactor_iff (θ : Congruence M) (h : Hom M N) :
    (∃! g : Hom θ.quotientAlgebra N, g.comp θ.quotientMap = h) ↔
      ∀ a b : A, θ a b → h a = h b := by
  constructor
  · rintro ⟨g, hg, _⟩
    exact (θ.quotientFactor_iff h).mp ⟨g, hg⟩
  · intro hh
    obtain ⟨g, hg⟩ := (θ.quotientFactor_iff h).mpr hh
    refine ⟨g, hg, fun f hf => Hom.ext (fun q => ?_)⟩
    obtain ⟨a, rfl⟩ := θ.quotientMap_surjective q
    exact DFunLike.congr_fun (hf.trans hg.symm) a

end UniversalAlgebra.Congruence
