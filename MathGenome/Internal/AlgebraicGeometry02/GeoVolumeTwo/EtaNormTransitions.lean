import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaNormTransitions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Limits Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.Etale.Picard
open SchemeFoundations.LineBundleSpecs (Section sectionMap restrictSection)
open SchemeFoundations.LineBundles (pullbackSection)
open SchemeFoundations.DivisorSpecs (HasEquation FractionalSection fractionalPresheaf
  fractionalValue sectionInField toAssociatedModule)
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap map_genericPoint)
open private pullbackOnTop pullbackOnTop_comp pullbackOnTop_congr pullbackSection_res
  pullback_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private bijective_congr fractionalModel globalSectionHom globalSectionHom_app frame_bijective fractionalFrame_bijective
  fractionalValue_res fractionalValue_smul fractionalModelIso exists_unit_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
open private unitHom_ext_top isIso_sectionMap_iff from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace GeoVolumeTwo.EtaNormTransitions
variable {X Y : Scheme.{u}} {M : X.Modules} {O B : X.Opens}

lemma res_res {C : X.Opens} (i : B ⟶ O) (j : C ⟶ B) (s : Section M O) :
    restrictSection j (restrictSection i s) = restrictSection (j ≫ i) s := by
  unfold restrictSection
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma frameOnTop (g : Y ⟶ X) (s : Section M O) (hs : IsIso (sectionMap s))
    (h : ⊤ ≤ g ⁻¹ᵁ O) :
    ∃ e : Frame ((Scheme.Modules.pullback g).obj M), value e = pullbackOnTop g s h := by
  let t := pullbackOnTop g s h
  have hi : IsIso (globalSectionHom t) := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro V
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (fun r : Γ(Y,V) => r • restrictSection (V := V) (homOfLE le_top) t)
    unfold t pullbackOnTop
    simp only [res_res]
    exact frame_bijective _ _ (pullback_frame g s hs)
  refine ⟨asIso (globalSectionHom t), ?_⟩
  change (globalSectionHom t).app ⊤ (1 : Γ(Y,⊤)) = t
  rw [globalSectionHom_app, one_smul]
  change ((Scheme.Modules.pullback g).obj M).presheaf.map (𝟙 (op ⊤)) t = t
  simp

lemma transport_top {U V : X.Etale} (r : V ⟶ U) (s : Section M O)
    (h : ⊤ ≤ U.hom ⁻¹ᵁ O) (k : ⊤ ≤ V.hom ⁻¹ᵁ O) :
    transport M r (pullbackOnTop U.hom s h) = pullbackOnTop V.hom s k := by
  exact (congrArg (((Scheme.Modules.pullbackCongr r.w).hom.app M).app ⊤)
    (pullbackOnTop_comp r.left U.hom s h)).trans (pullbackOnTop_congr r.w s _ k)

lemma top_res (g : Y ⟶ X) (i : B ⟶ O) (s : Section M O)
    (h : ⊤ ≤ g ⁻¹ᵁ O) (k : ⊤ ≤ g ⁻¹ᵁ B) :
    pullbackOnTop g (restrictSection i s) k = pullbackOnTop g s h := by
  unfold pullbackOnTop
  rw [pullbackSection_res, res_res]
  rfl

lemma top_smul (g : Y ⟶ X) (s : Section M O) (h : ⊤ ≤ g ⁻¹ᵁ O) (a : Γ(X,O)ˣ) :
    pullbackOnTop g (a.val • s) h =
      (openUnitRoot g O h a).toMul.val.val • pullbackOnTop g s h := by
  have eq : pullbackSection g (a.val • s) = g.app O a.val • pullbackSection g s :=
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app_smul _ _
  unfold pullbackOnTop
  rw [eq]
  exact ((Scheme.Modules.pullback g).obj M).map_smul (homOfLE h) _ _

lemma iso_res {N : X.Modules} (e : M ≅ N) (s : Section M O) (i : B ⟶ O) :
    restrictSection i (e.hom.app O s) = e.hom.app B (restrictSection i s) :=
  (PresheafOfModules.naturality_apply e.hom.val i.op s).symm

section
variable [IsIntegral X] {ι : Type u}

/-- Reciprocal fractional generators give a transition unit with generic value gᵢ / gⱼ. -/
lemma equations (D : CartierDiv X) (e : associatedModule D ≅ M)
    (U : ι → X.Opens) (g : ι → X.functionFieldˣ)
    (hg : ∀ i, HasEquation D (U i) (g i)) :
    ∃ s : ∀ i, Section M (U i), (∀ i, IsIso (sectionMap (s i))) ∧
      ∀ i j (A : X.Opens) [Nonempty A] (l : A ⟶ U i) (r : A ⟶ U j),
        ∃ a : Γ(X,A)ˣ, X.germToFunctionField A a.val = (g i).val * (↑(g j)⁻¹ : X.functionField) ∧
          a.val • restrictSection l (s i) = restrictSection r (s j) := by
  choose t ht gen using fun i =>
    SchemeFoundations.CartierAndWeilDivisors.fractionalFrame X D (U i) (g i) (hg i)
  let E := fractionalModelIso D ≪≫ e
  refine ⟨fun i => E.hom.app (U i) (t i), ?_, ?_⟩
  · intro i
    apply (isIso_sectionMap_iff _).mpr
    intro A h
    let l := homOfLE h
    have he := ConcreteCategory.bijective_of_isIso (E.hom.app A)
    refine bijective_congr (he.comp (fractionalFrame_bijective l (t i) (gen i))) ?_
    intro a
    exact (E.hom.app_smul a (restrictSection (M := fractionalModel D) l (t i))).trans
      (congrArg (fun z : Section M A => a • z) (iso_res E (t i) l).symm)
  · intro i j A hA l r
    obtain ⟨a,ha⟩ := exists_unit_smul _ _ (fractionalFrame_bijective r (t j) (gen j))
      (fractionalFrame_bijective l (t i) (gen i))
    refine ⟨a, ?_, ?_⟩
    · let x := Classical.choice hA
      have h := congrArg (fun z : FractionalSection D A => fractionalValue z x) ha
      dsimp only at h
      rw [fractionalValue_smul, fractionalValue_res, fractionalValue_res, ht, ht] at h
      rw [← X.algebraMap_germ_eq_germToFunctionField x.property a.val]
      change sectionInField x a.val = _
      calc
        _ = sectionInField x a.val * (↑(g i)⁻¹ : X.functionField) * (g i).val := by
          rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        _ = _ := by rw [h, mul_comm]
    · rw [iso_res, iso_res, ← E.hom.app_smul]
      exact congrArg (E.hom.app A) ha
end

/-- Choose torsor points representing the generators and compute their difference after any étale restriction. -/
lemma points {ι : Type u} {d : rootsDescent.{u}} {L : LineBundle X}
    (P : Torsor (Gm d X)) (hp : Bases P L) (V : ι → Over (topObj X))
    (U : ι → X.Opens) (h : ∀ i, ⊤ ≤ (V i).left.hom ⁻¹ᵁ U i)
    (s : ∀ i, Section L.val (U i)) (hs : ∀ i, IsIso (sectionMap (s i))) :
    ∃ t : ∀ i, Pts P (V i).left,
    ∀ i j (A : X.Opens) (l : A ⟶ U i) (r : A ⟶ U j) (a : Γ(X,A)ˣ),
      a.val • restrictSection l (s i) = restrictSection r (s j) →
      ∀ (W : X.Etale) (p : W ⟶ (V i).left) (q : W ⟶ (V j).left)
        (k : ⊤ ≤ W.hom ⁻¹ᵁ A),
        difference P V t i j W p q = openUnitRoot W.hom A k a := by
  obtain ⟨e,he,act⟩ := hp
  choose b hb using fun i => frameOnTop (V i).left.hom (s i) (hs i) (h i)
  let t := fun i => (e _).symm (b i)
  have ht (i) (W : X.Etale) (p : W ⟶ (V i).left) (k : ⊤ ≤ W.hom ⁻¹ᵁ U i) :
      value (e W (res P p (t i))) = pullbackOnTop W.hom (s i) k := by
    unfold t
    rw [he, Equiv.apply_symm_apply, hb]
    exact transport_top p _ _ _
  refine ⟨t, ?_⟩
  intro i j A l r a ha W p q k
  apply (P.principal (res P p (t i))).injective
  change P.act _ _ = P.act _ _
  have hd : P.act (difference P V t i j W p q) (res P p (t i)) = res P q (t j) :=
    (Equiv.ofBijective _ (P.principal (res P p (t i)))).apply_symm_apply _
  rw [hd]
  apply (e W).injective
  apply Iso.ext
  apply unitHom_ext_top
  change value (e W (res P q (t j))) = value (e W (P.act (openUnitRoot W.hom A k a) _))
  have ki := k.trans (W.hom.preimage_mono l.le)
  have kj := k.trans (W.hom.preimage_mono r.le)
  rw [act, ht j W q kj, ht i W p ki, ← top_res W.hom l (s i) ki k,
    ← top_res W.hom r (s j) kj k, ← top_smul, ha]

lemma res_open {Z : Scheme.{u}} (g : Y ⟶ X) (b : Z ⟶ Y) (v : Z ⟶ X)
    (w : b ≫ g = v) (A : X.Opens) (h : ⊤ ≤ g ⁻¹ᵁ A) (k : ⊤ ≤ v ⁻¹ᵁ A) (a : Γ(X,A)ˣ) :
    resRoot 0 b (openUnitRoot g A h a) = openUnitRoot v A k a := by
  subst v
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change (g.appLE A ⊤ h ≫ b.appTop) a.val = (b ≫ g).appLE A ⊤ k a.val
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE b, Scheme.Hom.appLE_comp_appLE]
  rfl

/-- Restrict the comparison on an open to any object over it, including the empty scheme. -/
lemma compare {d : rootsDescent.{u}} {c : continuousChange.{u}}
    [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]
    (a : (direct AddCommGrpCat.{u} c f).obj (Gm d Y) ⟶ Gm d X)
    (ha : RespectsFieldNorm d c f a) (A : X.Opens) [Nonempty A] [Nonempty (f ⁻¹ᵁ A)]
    (r : Γ(Y,f ⁻¹ᵁ A)ˣ) (s : Γ(X,A)ˣ)
    (hn : letI := (genericStalkMap f).hom.toAlgebra
          X.germToFunctionField A s.val = Algebra.norm X.functionField
            (Y.germToFunctionField (f ⁻¹ᵁ A) r.val))
    (W : X.Etale) (h : ⊤ ≤ W.hom ⁻¹ᵁ A)
    (k : ⊤ ≤ ((change f).obj W).hom ⁻¹ᵁ (f ⁻¹ᵁ A)) :
    a.hom.app (op W) (openUnitRoot ((change f).obj W).hom _ k r) =
      openUnitRoot W.hom A h s := by
  have hr : Set.range W.hom ⊆ Set.range A.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact h (show x ∈ (⊤ : W.left.Opens) from trivial)
  let V := Scheme.Etale.mk A.ι
  let v : W ⟶ V := MorphismProperty.Over.homMk (IsOpenImmersion.lift A.ι W.hom hr)
    (IsOpenImmersion.lift_fac _ _ _) trivial
  let b := ((change f).map v).left
  let x := openUnitRoot (pullback.snd A.ι f) _ (sndOpenLE f A) r
  have nat : resRoot 0 v.left (a.hom.app (op V) x) =
      a.hom.app (op W) (resRoot 0 b x) :=
    (ConcreteCategory.congr_hom (a.hom.naturality v.op) x).symm
  have hx : resRoot 0 b x = openUnitRoot ((change f).obj W).hom _ k r :=
    res_open _ _ _ (MorphismProperty.Over.w ((change f).map v)) _ _ _ _
  rw [← hx, ← nat]
  exact (congrArg (resRoot 0 v.left) (ha A r s hn)).trans
    (res_open _ _ _ (MorphismProperty.Over.w v) _ _ _ _)

def chart (A : X.Opens) : Over (topObj X) :=
  Over.mk (show Scheme.Etale.mk A.ι ⟶ topObj X from
    MorphismProperty.Over.homMk A.ι (Category.comp_id _) trivial)

lemma factors (W : X.Etale) (A : X.Opens) (p : W ⟶ (chart A).left) :
    ⊤ ≤ W.hom ⁻¹ᵁ A := by
  intro x _
  change W.hom x ∈ A
  rw [← MorphismProperty.Over.w p, Scheme.Hom.comp_apply]
  exact (p.left x).property

lemma factors_change (f : Y ⟶ X) (W : X.Etale) (A : X.Opens)
    (h : ⊤ ≤ W.hom ⁻¹ᵁ A) : ⊤ ≤ ((change f).obj W).hom ⁻¹ᵁ (f ⁻¹ᵁ A) := by
  intro x _
  change f (pullback.snd W.hom f x) ∈ A
  rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
  exact h (show pullback.fst W.hom f x ∈ (⊤ : W.left.Opens) from trivial)

theorem comparison : Specs.GeoVolumeTwo.EtaNormTransitions.comparison.{u} := by
  intro d c k _ _ X Y _ _ _ _ p _ _ hp f _ _ _ hf a ha D E O hO g b hg hb hn L M
  rintro ⟨e⟩ ⟨e'⟩ P Q hP hQ
  let V := fun x => chart (O x)
  let V' : X → Over (topObj Y) := fun x =>
    Over.mk ((change f).map (V x).hom ≫ (Slice.overIdentity f).hom)
  have cov : Cech.Covers V := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
    exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,⟨x,hO x⟩,rfl⟩
  obtain ⟨u,hu,eu⟩ := equations D e (fun i => f ⁻¹ᵁ O i) g hg
  obtain ⟨v,hv,ev⟩ := equations E e' O b hb
  obtain ⟨s,hs⟩ := points P hP V' (fun i => f ⁻¹ᵁ O i) (fun i => sndOpenLE f (O i)) u hu
  obtain ⟨t,ht⟩ := points Q hQ V O (fun i => (O i).ι_preimage_self.ge) v hv
  refine ⟨X,V,cov,s,t,?_⟩
  intro i j W r q
  let A := O i ⊓ O j
  -- Each chosen open contains its indexing point, hence also the generic point.
  have mem : genericPoint X ∈ A :=
    ⟨(genericPoint_specializes i).mem_open (O i).2 (hO i),
     (genericPoint_specializes j).mem_open (O j).2 (hO j)⟩
  have hA : Nonempty A := ⟨⟨_,mem⟩⟩
  have hB : Nonempty (f ⁻¹ᵁ A) := by
    refine ⟨⟨genericPoint Y, ?_⟩⟩
    change f (genericPoint Y) ∈ A
    rw [map_genericPoint]
    exact mem
  have w : ⊤ ≤ W.hom ⁻¹ᵁ A := by
    rw [show A = O i ⊓ O j from rfl, Scheme.Hom.preimage_inf]
    exact le_inf (factors W _ r) (factors W _ q)
  let l : A ⟶ O i := homOfLE inf_le_left
  let m : A ⟶ O j := homOfLE inf_le_right
  let l' := homOfLE (f.preimage_mono l.le)
  let m' := homOfLE (f.preimage_mono m.le)
  obtain ⟨y,hy,ey⟩ := eu i j (f ⁻¹ᵁ A) l' m'
  obtain ⟨x,hx,ex⟩ := ev i j A l m
  rw [hs i j _ l' m' y ey _ _ _ (factors_change f W A w), ht i j A l m x ex W r q w]
  apply compare f a ha
  let := (genericStalkMap f).hom.toAlgebra
  dsimp only at hn ⊢
  rw [hx, hy, map_mul, map_units_inv, Units.val_inv_eq_inv_val, hn, hn]

end GeoVolumeTwo.EtaNormTransitions
