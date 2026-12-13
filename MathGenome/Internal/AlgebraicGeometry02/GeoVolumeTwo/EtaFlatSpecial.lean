import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatSpecial
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFlatAlgebra
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaBundleMatrix

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open scoped AlgebraicGeometry
open GeoVolumeTwo.EtaTorsor GeoVolumeTwo.EtaFlatLift
open Specs.GeoVolumeTwo.EtaTorsorParam
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFlatSpecial
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private theorem recover {X S B : Scheme.{u}} (i : X ⟶ S) (g : S ⟶ B) (j : X ⟶ B)
    (w : j = i ≫ g) {M : Type u} [Group M] [Finite M]
    (Y : X.Etale) (a : M → (Y ⟶ Y)) (W : B.Etale) (ρ : M → (W ⟶ W))
    (hw : SchemeTorsor W ρ)
    (h : Equivalent (Y := (Etale.change j).obj W) (fun m => (Etale.change j).map (ρ m)) a) :
    ∃ (T : S.Etale) (σ : M → (T ⟶ T)), SchemeTorsor T σ ∧
      Equivalent (Y := (Etale.change i).obj T) (fun m => (Etale.change i).map (σ m)) a := by
  have := EtaLocSys.subcanonical S
  have := EtaLocSys.subcanonical B
  refine ⟨(Etale.change g).obj W, fun m => (Etale.change g).map (ρ m),
    (EtaTorsor.baseChange g M W ρ hw).1, ?_⟩
  let c : Etale.change j ≅ Etale.change g ⋙ Etale.change i :=
    MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) i g j w
  obtain ⟨l,hl⟩ := h
  refine ⟨c.symm.app W ≪≫ l, fun m => ?_⟩
  exact (c.inv.naturality_assoc (ρ m) l.hom).trans (by
    rw [hl, ← Category.assoc]
    rfl)

private theorem frames {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {C : Charts (.of R)} {Z : Over (P (.of R)).left}
    (L : Atlas C Z) (Y : (total Z (test R K)).Etale) [IsFinite Y.hom] :
    ∃ (e : ℤ) (r s : ℕ) (b : Coeff r s (test R K).left), Nonempty (Quotients Y e b C) := by
  let G := L.geom K
  obtain ⟨N,hN⟩ := EtaBundleMatrix.fieldPresentation K G.q G.coordinates
    (pushed G Y) (L.finite Y)
  obtain ⟨⟨⟨r,v,hv⟩,_⟩,⟨⟨s,w,hw⟩,_⟩,⟨l⟩,h⟩ := (hN N le_rfl).2
  obtain ⟨A,_,hA⟩ := h l v w hv hw
  let b : Coeff r s (test R K).left := fun i j k => (Scheme.ΓSpecIso (.of K)).inv (A i j k)
  have hb : EtaFlatLift.pencil (R := R) (A := K) b = A := by
    funext i j k
    exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of K)) _
  rw [← hb] at hA
  -- The transition uses the exponent of the untwisting generator.
  have aux (e : ℤ) (he : -e = Int.ofNat (N+1)) : Nonempty (Quotients Y e b C) := by
    have hp : ∃ v' : Fin r → Γ(twisted G Y e, ⊤),
        EtaBundleMatrix.Presents (P (.of K)).hom G.q v' (EtaFlatLift.pencil (R := R) (A := K) b) := by
      unfold twisted
      rw [he]
      exact ⟨v,hA⟩
    obtain ⟨v',hv'⟩ := hp
    obtain ⟨Q,_⟩ := ((L.view Y e).presents b v').mp hv'
    exact ⟨Q⟩
  exact ⟨_,r,s,b,aux _ (neg_neg _)⟩

theorem presentationBridge : Specs.GeoVolumeTwo.EtaFlatSpecial.presentationBridge.{u} := by
  intro R _ _ _ Z hf ht hp M _ _ Y a hy
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec (.of R)) 1
  obtain ⟨L⟩ := comparison C Z hf ht hp
  let F := test R (ResidueField R)
  have : IsAffine F.left := inferInstanceAs (IsAffine (Spec (.of (ResidueField R))))
  have : IsAffine (base R).left := inferInstanceAs (IsAffine (Spec (.of R)))
  have : IsFinite Y.hom := hy.1
  obtain ⟨e,r,s,b,⟨Q⟩⟩ := frames (K := ResidueField R) L Y
  obtain ⟨d,⟨hd,hm⟩,_⟩ := encode (T := F) hf ht hp a hy Q
  refine ⟨C,e,r,s,b,d,hd,?_⟩
  intro b' d' hd' hb he
  obtain ⟨W,ρ,hw⟩ := decode (T := base R) hf ht hp hd'
  have h := (restriction hf ht hp (special R) hd').2 ρ hw
  rw [hb,he] at h
  have heq := uniqueness (T := F) hf ht hp hd _ a h ⟨hy,Q,hm⟩
  let g : Z.left ⟶ total Z (base R) :=
    pullback.lift (𝟙 _) (Z.hom ≫ (P (.of R)).hom) (by
      change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
      simp)
  refine recover (pullback.fst (Z.hom ≫ (P (.of R)).hom) F.hom) g
    (changeTotal Z (special R)) ?_ Y a W ρ hw.1 heq
  apply pullback.hom_ext
  · simp [changeTotal,g]
  · simp only [changeTotal,g,Category.assoc,pullback.lift_snd]
    exact pullback.condition.symm

end GeoVolumeTwo.EtaFlatSpecial
