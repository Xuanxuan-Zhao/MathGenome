import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LeviCoverFactors
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LeviImage
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LeviQuotient

open scoped ContDiff Manifold Pointwise Topology
open Filter Function

namespace Specs.GeoEleven.D02.GlobalLevi

open Specs.GeoEleven.TangentLie
open _root_.GeoEleven (SmoothEmbedding SmoothSubmersion)
open Specs.GeoEleven.LieGroups (SmoothGroupHomValue groupHomDifferentialValue)

universe u v

/-- The global Levi decomposition for any chosen Levi subalgebra of a connected
Lie group. The images, quotient maps, and semidirect product all come from the
same splitting of the universal cover. -/
def globalLeviType : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G],
    let I := 𝓘(ℝ, E)
    letI := tangentLieRingValue (E := E) (G := G)
    letI := tangentLieAlgebraValue (E := E) (G := G)
    let V := GroupLieAlgebra I G
    let rad := LieAlgebra.radical ℝ V
    ∀ (L : LieSubalgebra ℝ V) (e : L ≃ₗ⁅ℝ⁆ (V ⧸ rad)),
      (∀ v : L, e v = LieSubmodule.Quotient.mk (N := rad) (v : V)) →
      ∃ (U : Type v) (_ : Group U) (_ : TopologicalSpace U) (_ : T2Space U)
        (_ : SecondCountableTopology U) (_ : ChartedSpace E U) (_ : IsManifold I ∞ U)
        (_ : LieGroup I ∞ U) (_ : SimplyConnectedSpace U),
        letI := tangentLieRingValue (E := E) (G := U)
        letI := tangentLieAlgebraValue (E := E) (G := U)
        let W := GroupLieAlgebra I U
        ∃ (π : U →* G) (D : W ≃ₗ⁅ℝ⁆ V),
          GeoElevenSpecs.D02.BasedUniversalCover π 1 1 ∧
          IsLocalDiffeomorph I I ∞ π ∧
          (∀ v, D v = groupHomDifferentialValue π v) ∧
          DiscreteTopology π.ker ∧ π.ker ≤ Subgroup.center U ∧
          (∃ (B : Submodule ℝ E) (c : ChartedSpace B (U ⧸ π.ker)),
            letI := c
            ∃ (_ : IsManifold 𝓘(ℝ, B) ∞ (U ⧸ π.ker))
              (_ : LieGroup 𝓘(ℝ, B) ∞ (U ⧸ π.ker))
              (q : (U ⧸ π.ker) ≃* G) (d : Diffeomorph 𝓘(ℝ, B) I (U ⧸ π.ker) G ∞),
              IsLocalDiffeomorph I 𝓘(ℝ, B) ∞ (QuotientGroup.mk : U → U ⧸ π.ker) ∧
              (∀ x, q (QuotientGroup.mk x) = π x) ∧ ∀ x, d x = q x) ∧
          ∃ (F S : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
            (_ : FiniteDimensional ℝ F) (_ : Group S) (_ : TopologicalSpace S) (_ : T2Space S)
            (_ : SecondCountableTopology S) (_ : ConnectedSpace S) (_ : SimplyConnectedSpace S)
            (_ : ChartedSpace F S) (_ : IsManifold 𝓘(ℝ, F) ∞ S)
            (_ : LieGroup 𝓘(ℝ, F) ∞ S),
            let J := 𝓘(ℝ, F)
            letI := tangentLieRingValue (E := F) (G := S)
            letI := tangentLieAlgebraValue (E := F) (G := S)
            ∃ (p : SmoothGroupHomValue (E := E) (F := F) U S)
              (i : SmoothGroupHomValue (E := F) (F := E) S U)
              (mS : GroupLieAlgebra J S ≃ₗ⁅ℝ⁆ L),
              (∀ v, e (mS (groupHomDifferentialValue p.val v)) =
                LieSubmodule.Quotient.mk (N := rad) (D v)) ∧
              (∀ v, D (groupHomDifferentialValue i.val v) = (mS v : V)) ∧
              LieAlgebra.radical ℝ (GroupLieAlgebra J S) = ⊥ ∧
              Function.RightInverse i.val p.val ∧
              SmoothSubmersion I J (p.val : U → S) ∧
              SmoothEmbedding J I (i.val : S → U) ∧ IsClosed (i.val.range : Set U) ∧
              let R := p.val.ker
              let Δ := π.ker.map p.val
              let RG := R.map π
              ∃ hz : Δ ≤ Subgroup.center S, IsClosed (Δ : Set S) ∧ DiscreteTopology Δ ∧
              (RG.comap π : Set U) = (R : Set U) * (π.ker : Set U) ∧
              RG.comap π = Δ.comap p.val ∧
              (RG.comap π : Set U) =ᶠ[nhds (1 : U)] (R : Set U) ∧
              IsClosed (RG : Set G) ∧ ConnectedSpace RG ∧
              ∃ (hn : RG.Normal) (_ : Group.IsSolvable RG),
              (∀ (N : Subgroup G) [N.Normal] [Group.IsSolvable N],
                IsConnected (N : Set G) → N ≤ RG) ∧
              (let A : Submodule ℝ E := rad.toSubmodule
               ∃ (c : ChartedSpace A RG),
                 letI := c
                 ∃ (_ : IsManifold 𝓘(ℝ, A) ∞ RG) (_ : LieGroup 𝓘(ℝ, A) ∞ RG),
                   letI := tangentLieRingValue (E := A) (G := RG)
                   letI := tangentLieAlgebraValue (E := A) (G := RG)
                   SmoothEmbedding 𝓘(ℝ, A) I (RG.subtype : RG → G) ∧
                   ∃ mR : GroupLieAlgebra 𝓘(ℝ, A) RG ≃ₗ⁅ℝ⁆ rad,
                     ∀ v, (mR v : V) = groupHomDifferentialValue RG.subtype v) ∧
              (let f := π.comp i.val;
              let K := π.ker.comap i.val;
              let Q := S ⧸ K;
              let q : S →* Q := QuotientGroup.mk' K;
              let SG := f.range;
              (RG : Set G) * (SG : Set G) = Set.univ ∧
              RG ⊓ SG = Δ.map f ∧
              (RG ⊓ SG).comap SG.subtype ≤ Subgroup.center SG ∧
              ∃ (_ : T2Space Q) (_ : SecondCountableTopology Q) (_ : ConnectedSpace Q)
                (B : Submodule ℝ F) (_ : ChartedSpace B Q)
                (_ : IsManifold 𝓘(ℝ, B) ∞ Q) (_ : LieGroup 𝓘(ℝ, B) ∞ Q),
                IsLocalDiffeomorph J 𝓘(ℝ, B) ∞ (q : S → Q) ∧
                ∃ j : ImmersedSubgroup.Inclusion B Q E G,
                  j.inclusion.comp q = f ∧
                  j.inclusion.range = SG ∧
                  (RG ⊓ SG).comap j.inclusion ≤ Subgroup.center Q ∧
                  ImmersedSubgroup.algebraImageValue j = L.toSubmodule ∧
                  ∀ {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
                    [FiniteDimensional ℝ A] [Group H] [TopologicalSpace H] [T2Space H]
                    [SecondCountableTopology H] [ConnectedSpace H] [ChartedSpace A H]
                    [IsManifold 𝓘(ℝ, A) ∞ H] [LieGroup 𝓘(ℝ, A) ∞ H]
                    (k : ImmersedSubgroup.Inclusion A H E G),
                    ImmersedSubgroup.algebraImageValue k = L.toSubmodule →
                    ∃! φ : LieGroups.SmoothGroupIsoValue (E := B) (F := A) Q H,
                      k.inclusion.comp φ.val.toMonoidHom = j.inclusion) ∧
              (letI := Subgroup.normal_of_le_center hz;
                letI := hn;
                T2Space (G ⧸ RG) ∧ SecondCountableTopology (G ⧸ RG) ∧
                T2Space (S ⧸ Δ) ∧ SecondCountableTopology (S ⧸ Δ) ∧
                ∃ (B : Submodule ℝ E) (C : Submodule ℝ F)
                  (cG : ChartedSpace B (G ⧸ RG)) (cS : ChartedSpace C (S ⧸ Δ)),
                  letI := cG;
                  letI := cS;
                  let K := 𝓘(ℝ, B);
                  let L := 𝓘(ℝ, C);
                  ∃ (_ : IsManifold K ∞ (G ⧸ RG)) (_ : LieGroup K ∞ (G ⧸ RG))
                    (_ : IsManifold L ∞ (S ⧸ Δ)) (_ : LieGroup L ∞ (S ⧸ Δ)),
                    _root_.GeoEleven.SmoothSubmersion I K (QuotientGroup.mk : G → G ⧸ RG) ∧
                    _root_.GeoEleven.SmoothSubmersion J L (QuotientGroup.mk : S → S ⧸ Δ) ∧
                    ∃ (q : G →* S ⧸ Δ) (e : (G ⧸ RG) ≃* (S ⧸ Δ))
                      (d : Diffeomorph K L (G ⧸ RG) (S ⧸ Δ) ∞),
                      _root_.GeoEleven.SmoothSubmersion I L q ∧ Surjective q ∧ q.ker = RG ∧
                      (∀ x : U, q (π x) = QuotientGroup.mk (p.val x)) ∧
                      (∀ x : G, e (QuotientGroup.mk x) = q x) ∧ (∀ x, d x = e x)
              ) ∧
              (let K : Submodule ℝ E := (LieAlgebra.radical ℝ W).toSubmodule;
              let H := 𝓘(ℝ, K);
              IsClosed (R : Set U) ∧ R.Normal ∧
              ∃ (_ : ConnectedSpace R) (_ : SimplyConnectedSpace R) (_ : Group.IsSolvable R)
                (_ : ChartedSpace K R) (_ : IsManifold H ∞ R) (_ : LieGroup H ∞ R),
                SmoothEmbedding H I (R.subtype : R → U) ∧
                ∃ (α : S →* MulAut R) (d : Diffeomorph (H.prod J) I (R × S) U ∞)
                  (f : (R ⋊[α] S) ≃* U),
                  (∀ s r, (α s r : U) = i.val s * (r : U) * (i.val s)⁻¹) ∧
                  ContMDiff (J.prod H) H ∞ (fun x : S × R => α x.1 x.2) ∧
                  (∀ x, d x = (x.1 : U) * i.val x.2) ∧
                  (∀ x, f x = d (SemidirectProduct.equivProd x)) ∧
                  let u := π.comp f.toMonoidHom;
                  u.ker ≤ Subgroup.center (R ⋊[α] S) ∧
                  ∃ q : ((R ⋊[α] S) ⧸ u.ker) ≃* G,
                    ∀ x, q (QuotientGroup.mk x) = u x)

end Specs.GeoEleven.D02.GlobalLevi
