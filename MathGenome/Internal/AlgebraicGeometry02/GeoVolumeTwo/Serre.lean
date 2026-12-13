import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Serre
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open SchemeFoundations
open SchemeFoundations.LineBundleSpecs (tensorPower Generates GloballyGenerated)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (twist modelTwist model_eq embeddedTwist)
open private coherent_tensor_line generates_iff globallyGenerated_of_epi from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open private pullbackPowerIso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple

universe u
noncomputable section
namespace GeoVolumeTwo.Serre
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

private def Good (G : X.Modules) : Prop :=
  (∃ (k : ℕ) (s : ULift.{u} (Fin k) → Γ(G, ⊤)), Generates G s) ∧
    ∀ q : ℕ, 0 < q → IsZero ((cohomology (X := X) ⊤ q).obj G)

private theorem finiteGenerators [IsNoetherianRing A] {n : ℕ}
    (i : X ⟶ (projectiveSpace (Spec A) n).left) [IsClosedImmersion i]
    (G : X.Modules) (hc : IsCoherent G) (hg : GloballyGenerated G) :
    ∃ (k : ℕ) (s : ULift.{u} (Fin k) → Γ(G, ⊤)), Generates G s := by
  let p := i ≫ (projectiveSpace (Spec A) n).hom
  obtain ⟨e, _⟩ := ZCoh.degreeZero.2 p ⊤
  let H := SchemeFoundations.DerivedSchemeSections.sections (X := X) ⊤ ⋙
    SchemeFoundations.DerivedSchemeSections.baseScalars p ⊤
  let : Module.Finite A ((baseCohomology p ⊤ 0).obj G) :=
    SerreVanishingFiniteness.finiteCohomology A n i G hc 0
  let : Module.Finite A (H.obj G) := Module.Finite.equiv (e.app G).toLinearEquiv
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := H.obj G)
  refine ⟨k, fun j => s j.down, (generates_iff _).mpr ?_⟩
  intro Y f g h
  have he : (H.map f).hom = (H.map g).hom :=
    LinearMap.ext_on_range hs (fun j => h ⟨j⟩)
  apply (generates_iff (fun t : Γ(G, ⊤) => t)).mp hg
  intro t
  exact DFunLike.congr_fun he t

private def powerCongr {M N : X.Modules} (e : M ≅ N) :
    ∀ k, tensorPower M k ≅ tensorPower N k
  | 0 => Iso.refl _
  | k + 1 => LineBundles.tensorIso (powerCongr e k) e

private def powerMul (M : X.Modules) (r : ℕ) :
    ∀ k, tensorPower (tensorPower M r) k ≅ tensorPower M (k * r)
  | 0 => eqToIso (congrArg (tensorPower M) (Nat.zero_mul r).symm)
  | k + 1 => LineBundles.tensorIso (powerMul M r k) (Iso.refl _) ≪≫
      LineBundles.tensorPowerAddIso M _ _ ≪≫
      eqToIso (congrArg (tensorPower M) (Nat.succ_mul k r).symm)

private def pullCast {S : Scheme.{u}} {T T' : Over S}
    (h : T = T') (j : X ⟶ T.left) (M : T.left.Modules) :
    (Scheme.Modules.pullback (j ≫ (eqToHom h).left)).obj
      (cast (congrArg (fun V : Over S ↦ V.left.Modules) h) M) ≅
        (Scheme.Modules.pullback j).obj M := by
  subst T'
  simpa using (Iso.refl ((Scheme.Modules.pullback j).obj M))

/-- Reindex the immersion through the polynomial Proj model used by Serre vanishing. -/
private theorem embedding [IsNoetherianRing A] [CompactSpace X]
    (p : X ⟶ Spec A) [IsProper p] (L : LineBundle X) (hL : IsAmple L) :
    ∃ (r : ℕ) (_ : 0 < r) (n : ℕ) (i : X ⟶ (projectiveSpace (Spec A) n).left),
      IsClosedImmersion i ∧ ∀ k : ℕ, Nonempty
        ((Scheme.Modules.pullback i).obj (twist A n (Int.ofNat k)) ≅
          tensorPower L.val (k * r)) := by
  classical
  obtain ⟨r, hr, hall⟩ := AmpleProjectiveImmersion.eventualProjectiveImmersion A X p L hL
  obtain ⟨n, C, Q, z, j, hz, hQ, ⟨a, _⟩, _, _, hj⟩ := hall r le_rfl
  have : IsClosedImmersion j.left := hj inferInstance
  obtain ⟨_, _, _, e, _, b, _⟩ := hQ
  let T := Specs.SchemeFoundations.ProjectiveTwistSheaves.Model C.pieces
  let P := projectiveSpace (Spec A) n
  let h : T = P := (model_eq A n C.pieces).symm
  let f : X ⟶ T.left := j.left ≫ e.inv.left
  let i : X ⟶ P.left := f ≫ (eqToHom h).left
  have : IsIso (eqToHom h).left :=
    inferInstanceAs (IsIso ((Over.forget (Spec A)).map (eqToHom h)))
  have : IsClosedImmersion f := inferInstanceAs (IsClosedImmersion (j.left ≫ e.inv.left))
  refine ⟨r, hr, n, i, inferInstanceAs (IsClosedImmersion (f ≫ (eqToHom h).left)), fun k => ?_⟩
  let K := LineBundles.pullbackLineBundle e.hom.left Q.line
  have c : (Scheme.Modules.pullback f).obj K.val ≅ tensorPower L.val r := by
    refine (Scheme.Modules.pullbackComp f e.hom.left).app Q.line.val ≪≫ ?_
    have he : e.inv.left ≫ e.hom.left = 𝟙 P.left :=
      congrArg (fun v : P ⟶ P => v.left) e.inv_hom_id
    dsimp only [f]
    rw [Category.assoc, he, Category.comp_id]
    exact a ≪≫ eqToIso hz
  have ht : twist A n (Int.ofNat k) =
      cast (congrArg (fun V : Over (Spec A) => V.left.Modules) h)
        (modelTwist C.pieces (Int.ofNat k)) := by
    unfold twist
    rw [dite_eq_left C.pieces]
  refine ⟨eqToIso (congrArg ((Scheme.Modules.pullback i).obj) ht) ≪≫
    pullCast h f _ ≪≫ (Scheme.Modules.pullback f).mapIso (powerCongr b.symm k) ≪≫
    pullbackPowerIso f K k ≪≫ powerCongr c k ≪≫ powerMul L.val r k⟩

private theorem progression [IsNoetherianRing A] [IsLocallyNoetherian X]
    {r n : ℕ} (i : X ⟶ (projectiveSpace (Spec A) n).left) [IsClosedImmersion i]
    (L : LineBundle X)
    (hi : ∀ k : ℕ, Nonempty ((Scheme.Modules.pullback i).obj (twist A n (Int.ofNat k)) ≅
      tensorPower L.val (k * r)))
    (F : X.Modules) (hF : IsCoherent F) (a : ℕ) :
    ∃ N : ℕ, ∀ k ≥ N, Good (tensor F (tensorPower L.val (a + k * r))) := by
  let B := tensor F (tensorPower L.val a)
  have hc (t : ℕ) : IsCoherent (tensor F (tensorPower L.val t)) :=
    coherent_tensor_line hF (LineBundles.powerIsLineBundle X _ L.property (Int.ofNat t))
  obtain ⟨d, hd⟩ := SerreVanishingFiniteness.eventuallyGeneratedAndAcyclic A n i B (hc a)
  refine ⟨d.toNat, fun k hk => ?_⟩
  obtain ⟨hg, hv⟩ := hd (Int.ofNat k) (by change d ≤ (k : ℤ); omega)
  obtain ⟨e⟩ := hi k
  let t : embeddedTwist i B (Int.ofNat k) ≅ tensor F (tensorPower L.val (a + k * r)) :=
    LineBundles.tensorIso (Iso.refl B) e ≪≫ LineBundles.tensorAssociator _ _ _ ≪≫
      LineBundles.tensorIso (Iso.refl F) (LineBundles.tensorPowerAddIso L.val a _)
  refine ⟨finiteGenerators i _ (hc _) (globallyGenerated_of_epi t.hom hg), fun q hq => ?_⟩
  apply IsZero.of_iso _ ((cohomology ⊤ q).mapIso t).symm
  have hs := ModuleCat.isZero_iff_subsingleton.mp (hv q hq)
  exact ModuleCat.isZero_iff_subsingleton.mpr hs

theorem eventual : Specs.GeoVolumeTwo.Serre.eventual.{u} := by
  intro S X _ _ _ p hp L hL F hF
  obtain ⟨d, j, hj, he⟩ := hp
  have : IsProper (projectiveSpace S d).hom := ProperProjectiveSpace.isProper S d
  have : IsProper p := he ▸ inferInstanceAs (IsProper (j ≫ (projectiveSpace S d).hom))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherianRing Γ(S, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S⟩
  obtain ⟨r, hr, n, i, hi, htw⟩ := embedding (p ≫ S.isoSpec.hom) L hL
  choose N hN using fun a : Fin r => progression i L htw F hF a.val
  refine ⟨Finset.univ.sup N * r, fun m hm => ?_⟩
  let a : Fin r := ⟨m % r, Nat.mod_lt m hr⟩
  have hk : N a ≤ m / r :=
    (Finset.le_sup (f := N) (Finset.mem_univ a)).trans ((Nat.le_div_iff_mul_le hr).mpr hm)
  have h := hN a (m / r) hk
  have heq : a.val + m / r * r = m := by
    rw [Nat.mul_comm]
    exact Nat.mod_add_div m r
  rw [heq] at h
  exact h

end GeoVolumeTwo.Serre
