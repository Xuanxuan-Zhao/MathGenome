import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomContinuity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedCapLayers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_9

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.OrientedThomContinuity
open ThomSpectra OrientedBasisSpec OrthogonalSpec OrientedThomContinuitySpec
open Cohomology ExactSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

abbrev Idx := TelescopeSpec.J.{0}
abbrev Stable := TelescopeSpec.H.{0}

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] (B : Presentation) (G : Grading) (E : H)

noncomputable def unitFree (p : Plus pointSpace) : Free 0 (obj p).val where
  F := 𝟙_ (CofibrantObject C)
  gen := ⟨⟨Sum.elim (fun _ => B.sphere 0 ⟨unit 0⟩)
    (fun _ => ((𝟙_ C).val.level 0).point),continuous_const.sumElim continuous_const⟩,rfl⟩
  universal Z f := by
    obtain ⟨v,hv⟩ := sphereMap B Z (f (.inl .unit))
    refine ⟨v,?_,?_⟩
    · rintro (⟨⟩|⟨⟩)
      · exact hv
      · exact ((show Map _ _ from v).level 0).point_eq.trans f.point_eq.symm
    · intro w hw
      apply Map.ext
      funext n
      apply BasedMap.ext
      intro z
      obtain ⟨⟨i⟩,rfl⟩ := (B.sphere n).surjective z
      have e := B.action 0 n i (unit 0)
      rw [compose_unit] at e
      change (show Map _ _ from w).level n (B.sphere n ⟨i⟩) =
        (show Map _ _ from v).level n (B.sphere n ⟨i⟩)
      erw [← e,Map.natural,Map.natural]
      exact congrArg (Z.val.act i) ((hw (.inl .unit)).trans hv.symm)

open OrientedCapLayers (repGroup susp)

noncomputable def coefficients (p : Plus pointSpace) (n : ℤ) :
    (repGroup B G E n).obj (susp (obj p)) ≃+ OrientedBasisSpec.pi G E n :=
  let i : B.res.inverse.obj (susp (obj p)) ≅ 𝟙_ H :=
    OrientedCapLayers.freeComparison B (obj p) (unitFree B p) ≪≫ (Functor.Monoidal.εIso D).symm
  ((G.pi n).mapIso ((tensorLeft E).mapIso i ≪≫ (ρ_ E))).addCommGroupIsoToAddEquiv

open OrthogonalComparison CategoryTheory.Functor

noncomputable def grades (n : ℤ) : B.res.functor ⋙ Triangles.P n ≅ G.pi n :=
  Localization.liftNatIso Q orthWeak (Q ⋙ B.res.functor ⋙ Triangles.P n)
    (Q ⋙ G.pi n) _ _
    (isoWhiskerRight B.iso (Triangles.P n) ≪≫
      isoWhiskerLeft OrthogonalSpec.restriction (Triangles.πfac n) ≪≫ (G.computes n).symm)

lemma colimit [Preadditive Stable] (hB : B.coherent)
    {F : Idx ⥤ Stable} (c : Cocone F) (h : TelescopeSpec.Tel F c) (n : ℤ) :
    Nonempty (IsColimit ((repGroup B G E n).mapCocone c)) := by
  let : MonoidalClosed C := (Exactness.closedDay (OrientedCapLayers.presentation B hB)).some
  have st := Telescope.smash B.day B.induced B.weak B.cof B.res ⟨B.iso⟩ E _ _ h
  obtain ⟨hc⟩ := Telescope.piColimit st n
  let R := B.res.inverse ⋙ tensorLeft E ⋙ B.res.functor
  let i : R ⋙ Triangles.P n ≅ repGroup B G E n :=
    isoWhiskerLeft (B.res.inverse ⋙ tensorLeft E) (grades B G n)
  exact ⟨IsColimit.mapCoconeEquiv i (c := c) hc⟩
end

noncomputable abbrev spec {X : TopCat.{0}} (a : Plus X) := Exactness.free (obj a)
noncomputable abbrev arrow {X Y : TopCat.{0}} (a : Plus X) (b : Plus Y) (f : C(X,Y)) :
    spec a ⟶ spec b :=
  Exactness.fm (X := obj a) (Y := obj b) (TheoriesSpec.plusMap (A := X) (X := Y) f)

lemma embedding {X Y : TopCat.{0}} (a : Plus X) (b : Plus Y) (f : C(X,Y))
    (hf : Topology.IsClosedEmbedding f) :
    Topology.IsClosedEmbedding ((arrow a b f).hom.level 0).hom := by
  apply (Topology.IsClosedEmbedding.inl.comp hf).sumElim Topology.IsClosedEmbedding.inr
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (hf.injective (Sum.inl.inj h))
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Sum.inr.inj h)

section
variable {X : TopCat.{0}} {Y : ℕ → TopCat.{0}} (a : Plus X) (b : ∀ i, Plus (Y i))
    (f : ∀ i, C(Y i,X)) (g : ∀ i j, i ≤ j → C(Y i,Y j))
    (hf : ∀ i, Topology.IsClosedEmbedding (f i))
    (hg : ∀ i j h, (f j).comp (g i j h) = f i)

noncomputable def stages : Idx ⥤ ThomSpectra.U where
  obj i := spec (b i.down)
  map {i j} h := arrow (b i.down) (b j.down) (g _ _ (leOfHom h))
  map_id i := by
    apply ObjectProperty.hom_ext
    apply Triangles.free_ext
    rintro (x|x)
    · apply congrArg Sum.inl
      apply (hf i.down).injective
      exact DFunLike.congr_fun (hg _ _ (le_refl i.down)) x
    · rfl
  map_comp {i j k} h l := by
    apply ObjectProperty.hom_ext
    apply Triangles.free_ext
    rintro (x|x)
    · apply congrArg Sum.inl
      apply (hf k.down).injective
      have eq (p q : ℕ) (t : p ≤ q) (z : Y p) : f q (g p q t z) = f p z :=
        DFunLike.congr_fun (hg p q t) z
      exact (eq _ _ (leOfHom (h ≫ l)) x).trans
        ((eq _ _ (leOfHom l) _).trans (eq _ _ (leOfHom h) x)).symm
    · rfl

noncomputable def unionCone : Cocone (stages b f g hf hg) where
  pt := spec a
  ι :=
    { app := fun i => arrow (b i.down) a (f i.down)
      naturality := by
        intro i j h
        erw [Functor.const_obj_map,Category.comp_id]
        apply ObjectProperty.hom_ext
        apply Triangles.free_ext
        rintro (x|x)
        · exact congrArg Sum.inl (DFunLike.congr_fun (hg _ _ (leOfHom h)) x)
        · rfl }

lemma telescope [Preadditive Stable]
    (cover : ∀ x, ∃ i, x ∈ Set.range (f i))
    (final : ∀ s : Set X, (∀ i, IsClosed (f i ⁻¹' s)) → IsClosed s) :
    TelescopeSpec.Tel _ (L.mapCocone (unionCone a b f g hf hg)) := by
  apply Telescope.cwUnions
  · exact fun i => ⟨space (obj (b i.down)),rfl⟩
  · exact ⟨space (obj a),rfl⟩
  · exact fun i => embedding _ _ _ (hf i.down)
  · rintro (x|x)
    · obtain ⟨i,y,rfl⟩ := cover x
      exact ⟨⟨i⟩,.inl y,rfl⟩
    · exact ⟨⟨0⟩,.inr x,rfl⟩
  · intro s hs
    apply isClosed_sum_iff.mpr
    exact ⟨final _ (fun i => (hs ⟨i⟩).preimage continuous_inl),
      (hs ⟨0⟩).preimage continuous_inr⟩
end

theorem continuous [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
    [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
    [D.Braided] (B : Presentation) (G : Grading) (E : H) (hB : B.coherent)
    (M : Homology.Theory.{0}) (r : Represented B G E M) : ContinuousPlus M := by
  let : Preadditive Stable := JointGeometry.EM.StablePreadditivity.existsPreadditive.some
  obtain ⟨t,ht⟩ := r
  intro X Y a b f g hf hg cover final n
  let A := OrientedCapLayers.repGroup B G E n
  let F := stages b f g hf hg ⋙ L ⋙ A
  have nat {Z W : TopCat.{0}} (p : Plus Z) (q : Plus W) (v : C(Z,W)) (z : M.H n (obj p)) :
      t n (obj q) (send M n p q v z) =
        A.map (L.map (arrow p q v)) (t n (obj p) z) :=
    ht n (K := obj p) (J := obj q) (TheoriesSpec.plusMap (A := Z) (X := W) v) z
  obtain ⟨hc⟩ := colimit B G E hB _ (telescope a b f g hf hg cover final) n
  constructor
  · intro x
    obtain ⟨i,y,hy⟩ := Concrete.isColimit_exists_rep F hc (t n (obj a) x)
    refine ⟨i.down,(t n (obj (b i.down))).symm y,?_⟩
    apply (t n (obj a)).injective
    rw [nat,AddEquiv.apply_symm_apply]
    exact hy
  · intro i x hx
    let y : F.obj ⟨i⟩ := t n (obj (b i)) x
    have hy : A.map (L.map (arrow (b i) a (f i))) y = 0 := by
      unfold y
      rw [← nat,hx,map_zero]
    obtain ⟨k,u,v,hu⟩ := Concrete.isColimit_exists_of_rep_eq F
      (i := ⟨i⟩) (j := ⟨i⟩) hc y 0 (hy.trans (map_zero _).symm)
    rw [map_zero] at hu
    refine ⟨k.down,show i ≤ k.down from leOfHom u,?_⟩
    apply (t n (obj (b k.down))).injective
    rw [nat,map_zero]
    exact hu

theorem calculation : OrientedThomContinuitySpec.calculation := by
  intro _ _ _ _ _ _ _ B G hB E
  obtain ⟨M,t,ht⟩ := OrientedCapLayers.represented B G E hB
  exact ⟨M,⟨t,ht⟩,continuous B G E hB M ⟨t,ht⟩,
    fun n p => ⟨(t n (obj p)).trans (coefficients B G E p n)⟩⟩

end IndexGeometry.TOP05.OrientedThomContinuity
