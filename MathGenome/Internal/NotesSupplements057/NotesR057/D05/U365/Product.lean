import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U365.Product
import MathGenome.Internal.D05.M15.ExteriorPairing.AlternatingForms

/-! R057-D05-365. Multiplication of exterior covectors in every dimension. -/
namespace NotesR057.D05.U365.Product
open Specs.D05.M15.ExteriorPairing.AlternatingForms
open D05.M15.ExteriorPairing.AlternatingForms (wedgeBilinear)

theorem elementary_alternatization :
    Specs.NotesR057.D05.U365.Product.elementary_alternatization :=
  @D05.M15.ExteriorPairing.AlternatingForms.elementary_alternatization

theorem tensorForm_alternatization :
    Specs.NotesR057.D05.U365.Product.tensorForm_alternatization :=
  @D05.M15.ExteriorPairing.AlternatingForms.tensorForm_alternatization

theorem multiplication_elementary :
    Specs.NotesR057.D05.U365.Product.multiplication_elementary :=
  @D05.M15.ExteriorPairing.AlternatingForms.multiplication_elementary

/-- The two bilinear maps agree on pairs of generators of the exterior powers. -/
theorem multiplication : Specs.NotesR057.D05.U365.Product.multiplication := by
  intro K V _ _ _ p q a b
  let productMap := (wedgeBilinear (K := K) (V := V) p q).compr₂ (toForm (p+q))
  let formMap := ((shuffleBilinear (K := K) (V := V) p q).compl₂ (toForm q)).comp (toForm p)
  suffices productMap = formMap from congrArg (fun F => F a b) this
  refine exteriorPower.linearMap_ext (R := K) (n := p) (M := Module.Dual K V)
    (N := (⋀[K]^q (Module.Dual K V)) →ₗ[K] Form K V (p+q))
    (f := productMap) (g := formMap) ?_
  refine AlternatingMap.ext fun f => ?_
  apply exteriorPower.linearMap_ext
  exact AlternatingMap.ext fun g => multiplication_elementary p q f g

end NotesR057.D05.U365.Product
