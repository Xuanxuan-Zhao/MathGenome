import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductiveDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.InfinitesimalAdjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MaurerForm
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.CosetPrincipal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GeodesicDefs

open scoped ContDiff Manifold
open Function Set

namespace Specs.GeoEleven.NomizuConstruction

open ReductiveDefs AffineDefs GeodesicDefs

noncomputable section

variable {E G B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] {H : Subgroup G}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B (G ⧸ H)]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, B)
local notation "𝔤" => GroupLieAlgebra I G
local notation "π" => (QuotientGroup.mk : G → G ⧸ H)

/-- A bilinear Nomizu map equivariant under the full subgroup. -/
def EquivariantValue (P : ReductivePresentationValue (E := E) H)
    (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) : Prop :=
  ∀ (h : H) (v w : P.m),
    α (adjointOnComplementValue P h v) (adjointOnComplementValue P h w) =
      adjointOnComplementValue P h (α v w)

set_option linter.checkUnivs false in
def EquivariantType := type_of% @EquivariantValue

/-- The left-translated tangent frame before restriction to the complement. -/
def frameValue (g : G) : 𝔤 →L[ℝ] TangentSpace J (π g) :=
  (mfderiv I J π g).comp (mfderiv I I (LieGroups.leftTranslationValue g) 1)

set_option linter.checkUnivs false in
def frameType := type_of% @frameValue

/-- A tangent vector in the coordinates of the frame at a chosen lift. -/
def coordinatesValue (P : ReductivePresentationValue (E := E) H) (g : G)
    (h : Bijective ((frameValue (E := E) (H := H) (B := B) g).toLinearMap.comp P.m.subtype))
    (v : TangentSpace J (π g)) : P.m :=
  (LinearEquiv.ofBijective _ h).symm v

variable [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The connection form on the lifted frame, acting on a vector of the complement.
The value is written in the ambient tangent Lie algebra. -/
def correctionValue (P : ReductivePresentationValue (E := E) H)
    (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) (g : G) (u : TangentSpace I g) (v : P.m) : 𝔤 :=
  let x : 𝔤 := MaurerForm.maurerFormValue (E := E) g (fun _ => u)
  InfinitesimalAdjoint.adValue (E := E) (G := G) (projHValue P x : 𝔤) (v : 𝔤) +
    (α (projMValue P x) v : 𝔤)

set_option linter.checkUnivs false in
def correctionType := type_of% @correctionValue

/-- The source's derivative in a lifted frame, before applying the frame map. -/
def curveValue (P : ReductivePresentationValue (E := E) H)
    (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) (g : ℝ → G) (v : ℝ → P.m) (t : ℝ) : 𝔤 :=
  (show E from deriv (fun r => (show E from (v r).val)) t) + (show E from correctionValue P α (g t) (mfderiv 𝓘(ℝ) I g t ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1)) (v t))

variable [IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H)]

/-- The canonical left diffeomorphisms of the smooth homogeneous quotient. -/
def leftActionValue
    (hs : SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ H) J) (g : G) :
    (G ⧸ H) ≃ₘ^∞⟮J, J⟯ (G ⧸ H) where
  toEquiv := MulAction.toPerm g
  contMDiff_toFun := hs.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := hs.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)

/-- The connection on the quotient, expressed on the total space in every
left-translated frame. The field formula holds for every tangent lift, hence
also when that lift comes from any smooth principal section. -/
def RealizesValue (P : ReductivePresentationValue (E := E) H)
    (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m)
    (hs : SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ H) J)
    (hb : ∀ g : G, Bijective ((frameValue (E := E) (H := H) (B := B) g).toLinearMap.comp P.m.subtype))
    (conn : AffineConnectionValue (M := G ⧸ H) J) : Prop :=
  InvariantAffineConnectionValue (leftActionValue hs) conn ∧
  (∀ (g : G) (u : TangentSpace I g) (X Y : SmoothVectorFieldValue (M := G ⧸ H) J),
    mfderiv I J π g u = X (π g) →
    let v : G → P.m := fun k => coordinatesValue (B := B) P k (hb k) (Y (π k))
    conn.cov X Y (π g) =
      frameValue (E := E) (H := H) (B := B) g ((show E from mfderiv I I (fun k => (show E from (v k : 𝔤))) g u) + (show E from correctionValue P α g u (v g)))) ∧
  (∀ (g : ℝ → G) (v : ℝ → P.m) (t : ℝ),
    MDifferentiableAt 𝓘(ℝ) I g t → DifferentiableAt ℝ (fun r => (show E from (v r).val)) t →
    HasCovariantDerivativeAtValue conn (π ∘ g)
      (fun r => frameValue (E := E) (H := H) (B := B) (g r) (v r)) t (frameValue (E := E) (H := H) (B := B) (g t) (curveValue P α g v t)))

/-- Existence of the Nomizu family on the smooth coset manifold and its
transformation law under a varying change of lift. -/
def nomizuConstructionType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G) (P : ReductivePresentationValue (E := E) H),
    T2Space (G ⧸ H) ∧ SecondCountableTopology (G ⧸ H) ∧
    ∃ (B K : Submodule ℝ E) (c : ChartedSpace B (G ⧸ H)) (cH : ChartedSpace K H),
      letI := c
      letI := cH
      ∃ m : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H),
        letI := m
        ∃ lH : LieGroup 𝓘(ℝ, K) ∞ H,
          letI := lH
          ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ (H.subtype : H → G) ∧
          _root_.GeoEleven.SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ H) ∧
          ∃ (hs : SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ H) 𝓘(ℝ, B))
            (hb : ∀ g : G, Bijective ((frameValue (E := E) (H := H) (B := B) g).toLinearMap.comp P.m.subtype)),
            ∃ conn : {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m // EquivariantValue P α} →
                AffineConnectionValue (M := G ⧸ H) 𝓘(ℝ, B),
              ∀ α : {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m // EquivariantValue P α},
                RealizesValue P α.val hs hb (conn α) ∧
                ∀ (g : ℝ → G) (h : ℝ → H) (v : ℝ → P.m) (t : ℝ),
                  MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) g t →
                  MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, K) h t →
                  DifferentiableAt ℝ (fun r => (show E from (v r).val)) t →
                  let g' : ℝ → G := fun r => g r * (h r : G)
                  let v' : ℝ → P.m := fun r => adjointOnComplementValue P (h r)⁻¹ (v r)
                  (∀ r, HEq (frameValue (E := E) (H := H) (B := B) (g' r) (v' r))
                    (frameValue (E := E) (H := H) (B := B) (g r) (v r))) ∧
                  curveValue P α.val g' v' t = Adjoint.adjointLinearValue (E := E) (↑(h t)⁻¹ : G)
                    (curveValue P α.val g v t)

end

end Specs.GeoEleven.NomizuConstruction
