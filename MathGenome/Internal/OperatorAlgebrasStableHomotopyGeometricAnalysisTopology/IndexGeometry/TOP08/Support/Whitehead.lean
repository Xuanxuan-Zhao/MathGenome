import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Whitehead

noncomputable section

namespace IndexGeometry.TOP08
open KTheoryFoundations
open scoped MonoidAlgebra

universe u v w

abbrev Whitehead (G : Type u) [Group G] := Wh G

variable {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]

abbrev whiteheadClass (x : StableGL ℤ[G]) : Whitehead G := Wh.ofStable x

abbrev whiteheadMap (f : G →* H) : Whitehead G →+ Whitehead H := Wh.map f

namespace Wh

theorem ofStable_elementary {x : StableGL ℤ[G]} (hx : x ∈ ElementarySubgroup ℤ[G]) :
    ofStable x = 0 := by
  have h : KOne.of x = 1 := by
    apply (KOne.equivElementaryQuotient ℤ[G]).injective
    rw [KOne.equivElementaryQuotient_of, map_one]
    rw [QuotientGroup.eq_one_iff]
    exact hx
  unfold ofStable
  rw [h, map_one]
  rfl

theorem ofStable_signed (s : ℤˣ) (g : G) :
    ofStable (StableGL.ofUnit ℤ[G] (WhiteheadGroup.signedUnit G (s, g))) = 0 :=
  congrArg Additive.ofMul (WhiteheadGroup.mk_signedClass G (s, g))

theorem map_ofStable (f : G →* H) (x : StableGL ℤ[G]) :
    map f (ofStable x) = ofStable (StableGL.map (MonoidAlgebra.mapDomainRingHom ℤ f) x) :=
  congrArg (fun y => Additive.ofMul (WhiteheadGroup.mk H y))
    (KOne.map_of (MonoidAlgebra.mapDomainRingHom ℤ f) x)

theorem map_id (G : Type u) [Group G] : map (MonoidHom.id G) = AddMonoidHom.id (Wh G) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective x.toMul
  change map _ (Additive.ofMul x.toMul) = Additive.ofMul x.toMul
  rw [← ha]
  change Additive.ofMul (WhiteheadGroup.mk G
    (KOne.map (MonoidAlgebra.mapDomainRingHom ℤ (MonoidHom.id G)) a)) = _
  rw [MonoidAlgebra.mapDomainRingHom_id, KOne.map_id]
  rfl

theorem map_comp (f : G →* H) (g : H →* K) :
    map (g.comp f) = (map g).comp (map f) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective x.toMul
  change map _ (Additive.ofMul x.toMul) = map g (map f (Additive.ofMul x.toMul))
  rw [← ha]
  change Additive.ofMul (WhiteheadGroup.mk K
    (KOne.map (MonoidAlgebra.mapDomainRingHom ℤ (g.comp f)) a)) = _
  rw [MonoidAlgebra.mapDomainRingHom_comp, KOne.map_comp]
  rfl

end Wh
end IndexGeometry.TOP08
