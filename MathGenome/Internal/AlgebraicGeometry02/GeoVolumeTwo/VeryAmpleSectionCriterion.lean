import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.VeryAmpleSectionCriterion
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.LineMaps
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.LineBundles (sectionEquiv pullbackLineBundle)
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.ProjTwistingLine

universe u
noncomputable section
namespace GeoVolumeTwo.VeryAmpleSectionCriterion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open private variable_glues variableSection variable_chart_equation nonvanishing_variable
  polynomial_generatedInDegreeOne chartCoordinates_of_iso chartCoordinates_pullback
  pullSection_cancel pullTuple pullTuple_comp moduleIso_nonvanishing generates_of_cover cover_of_generates
  pullSection_frame pullSection_restrict pullSection_smul pullSection_comp
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private moduleHom_naturality restrictModule_refl from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private isIso_sectionMap_iff nonvanishing_criterion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

variable {S X Y : Scheme.{u}} {n : ℕ}

private lemma universalCharts {C : StandardCharts S n} {q : Tuple (P (S := S) n).left n}
    (hq : IsUniversal C q) : HasChartCoordinates C q (𝟙 _) := by
  obtain ⟨G, _, d, e, he, a, ha⟩ := hq
  let B := polynomialAlgebra C
  have hM := (SchemeFoundations.ProjTwistingLine.construction S B
    (polynomial_generatedInDegreeOne C)).1
  let b := pullTuple e.hom.left q
  have hs (i : Fin (n+1)) : a.hom.app ⊤ (b.sectionAt i) = variableSection d i := by
    apply (variable_glues d i).unique _ (variable_glues d i).exists.choose_spec
    intro U
    rw [moduleHom_naturality]
    exact ha U i
  have hb : HasChartCoordinates C b e.hom := by
    intro i
    have h : nonvanishing (b.sectionAt i) = e.hom.left ⁻¹ᵁ C.opens i := by
      rw [← moduleIso_nonvanishing a, hs, nonvanishing_variable d e he hM]
    refine ⟨h, fun k => ?_⟩
    dsimp only
    apply (ConcreteCategory.bijective_of_isIso (a.hom.app _)).injective
    rw [Scheme.Modules.Hom.app_smul, ← moduleHom_naturality, ← moduleHom_naturality, hs, hs]
    have aux (V : (Specs.SchemeFoundations.ProjTwistingLine.X B).Opens)
        (hv : V = e.hom.left ⁻¹ᵁ C.opens i) :
        restrictModule (V := V) le_top (variableSection d k) =
          e.hom.left.appLE (C.opens i) V hv.le (C.coord i k) •
            restrictModule le_top (variableSection d i) := by
      subst V
      simpa only [Scheme.Hom.appLE_eq_app] using variable_chart_equation d e he i k
    exact aux _ h
  have hc := chartCoordinates_pullback b e.hom hb e.inv
  rw [e.inv_hom_id] at hc
  have hh : e.inv.left ≫ e.hom.left = 𝟙 _ := congrArg Over.Hom.left e.inv_hom_id
  obtain ⟨z,hz⟩ := pullSection_cancel hh q.line.val
  exact chartCoordinates_of_iso ⟨z, fun i => hz (q.sectionAt i)⟩ hc


private lemma pullOpen (f : X ⟶ Y) (L : LineBundle Y) (s : Γ(L.val, ⊤)) :
    nonvanishing (pullSection f s) = f ⁻¹ᵁ nonvanishing s := by
  ext x
  obtain ⟨V,hx,⟨e⟩⟩ := L.property (f x)
  let t := (sectionEquiv L.val V).symm e.inv
  have ht : IsIso (sectionMap t) := by
    change IsIso ((sectionEquiv L.val V) t)
    rw [Equiv.apply_symm_apply]
    infer_instance
  obtain ⟨a,ha⟩ := ((isIso_sectionMap_iff t).mp ht V le_rfl).2
    (restrictModule le_top s)
  have h := nonvanishing_criterion L.property s t ht le_top le_rfl a ha.symm (f x) hx
  have he : restrictModule (V := V) le_top s = a • t := by
    change a • restrictModule le_rfl t = _ at ha
    rw [restrictModule_refl] at ha
    exact ha.symm
  have he' : restrictModule (V := f ⁻¹ᵁ V) le_top (pullSection f s) =
      f.app V a • restrictModule le_rfl (pullSection f t) := by
    rw [restrictModule_refl, ← pullSection_restrict f (le_top : V ≤ ⊤), he, pullSection_smul]
  have h' := nonvanishing_criterion (pullbackLineBundle f L).property (pullSection f s)
    (pullSection f t) (pullSection_frame f t ht) le_top le_rfl (f.app V a) he' x hx
  rw [← Scheme.preimage_basicOpen] at h'
  exact h'.trans h.symm

private lemma restrictTuple (L : LineBundle Y) (s : Fin (n+1) → Γ(L.val, ⊤))
    (U : Y.Opens) (hU : U = ⨆ j, nonvanishing (s j)) :
    Generates (pullbackLineBundle U.ι L).val
      (fun i : ULift.{u} (Fin (n+1)) => pullSection U.ι (s i.down)) := by
  apply generates_of_cover (pullbackLineBundle U.ι L) (fun j => pullSection U.ι (s j))
  apply top_unique
  intro x _
  have hx : U.ι x ∈ ⨆ j, nonvanishing (s j) := hU.le x.property
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hx
  apply Opens.mem_iSup.mpr
  refine ⟨j, ?_⟩
  rw [pullOpen U.ι L]
  exact hj

private lemma compareTuple {Z : Scheme.{u}} (g : X ⟶ Z) (j : Z ⟶ Y)
    (f : X ⟶ Y) (hf : g ≫ j = f) (L : LineBundle Y)
    (s : Fin (n+1) → Γ(L.val, ⊤)) (b : Tuple X n)
    (e : (Scheme.Modules.pullback f).obj L.val ≅ b.line.val)
    (hs : ∀ i, e.hom.app ⊤ (pullSection f (s i)) = b.sectionAt i)
    (gen : Generates (pullbackLineBundle j L).val
      (fun i : ULift.{u} (Fin (n+1)) => pullSection j (s i.down))) :
    (pullTuple g (⟨pullbackLineBundle j L, fun i => pullSection j (s i), gen⟩ : Tuple Z n)).Isomorphic b := by
  subst f
  let a := (Scheme.Modules.pullbackComp g j).app L.val
  refine ⟨a ≪≫ e, fun i => ?_⟩
  change e.hom.app ⊤ (a.hom.app ⊤ (pullSection g (pullSection j (s i)))) = _
  rw [← pullSection_comp]
  refine Eq.trans (congrArg (e.hom.app ⊤) ?_) (hs i)
  exact congrArg (fun m => Scheme.Modules.Hom.app m ⊤ (pullSection (g ≫ j) (s i))) a.inv_hom_id

private lemma immersion (p : X ⟶ S) (r : Y ⟶ S) (f : X ⟶ Y) (hf : f ≫ r = p)
    (N : LineBundle Y) (C : StandardCharts S n) (i : Over.mk p ⟶ P (S := S) n)
    (hi : IsClosedImmersion i.left) (b : Tuple X n)
    (hb : HasChartCoordinates C b i)
    (s : Fin (n+1) → Γ(N.val, ⊤))
    (e : (Scheme.Modules.pullback f).obj N.val ≅ b.line.val)
    (hs : ∀ j, e.hom.app ⊤ (pullSection f (s j)) = b.sectionAt j) :
    IsImmersion f := by
  let U : Y.Opens := ⨆ j, nonvanishing (s j)
  have hu : Set.range f ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x,rfl⟩
    have hx : x ∈ ⨆ j, nonvanishing (b.sectionAt j) :=
      (cover_of_generates b).ge (show x ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hx
    rw [← hs, moduleIso_nonvanishing, pullOpen f N] at hj
    exact Opens.mem_iSup.mpr ⟨j,hj⟩
  let g := IsOpenImmersion.lift U.ι f hu
  have hg : g ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  let T := Over.mk (U.ι ≫ r)
  let G : Over.mk p ⟶ T := Over.homMk g (by
    change g ≫ U.ι ≫ r = p
    rw [← Category.assoc, hg, hf])
  let a : Tuple T.left n :=
    ⟨pullbackLineBundle U.ι N, fun j => pullSection U.ι (s j), restrictTuple N s U rfl⟩
  have chart : ChartMapStatement.{u} := LineMaps.projective.2.2.2.1
  obtain ⟨m,hm,_⟩ := chart C T a
  have hc : HasChartCoordinates C b (G ≫ m) :=
    chartCoordinates_of_iso (compareTuple g U.ι f hg N s b e hs a.generates)
      (chartCoordinates_pullback a m hm G)
  have eq := (chart C (Over.mk p) b).unique hc hb
  have : IsImmersion (g ≫ m.left) := by
    change IsImmersion (G ≫ m).left
    rw [eq]
    infer_instance
  have : IsImmersion g := IsImmersion.of_comp g m.left
  rw [← hg]
  infer_instance

theorem closedOfSurjective : Specs.GeoVolumeTwo.VeryAmpleSectionCriterion.closedOfSurjective.{u} := by
  intro k _ _ X Y p r _ _ f hf N L e hv surj
  obtain ⟨n,C,q,i,hq,hi,⟨a⟩⟩ := hv
  let b := pullTuple i.left q
  have hb : HasChartCoordinates C b i := by
    simpa only [Category.comp_id] using chartCoordinates_pullback q (𝟙 _) (universalCharts hq) i
  choose s hs using fun j => surj (a.hom.app ⊤ (b.sectionAt j))
  have : IsImmersion f := by
    apply immersion p r f hf N C i hi b hb s (e ≪≫ a.symm)
    intro j
    change a.inv.app ⊤ (e.hom.app ⊤ (pullSection f (s j))) = _
    refine Eq.trans (congrArg (a.inv.app ⊤) (hs j)) ?_
    exact congrArg (fun m => Scheme.Modules.Hom.app m ⊤ (b.sectionAt j)) a.hom_inv_id
  have : IsProper (f ≫ r) := hf.symm ▸ ‹IsProper p›
  have : IsProper f := IsProper.of_comp f r
  exact IsClosedImmersion.of_isPreimmersion f f.isClosedMap.isClosed_range

end GeoVolumeTwo.VeryAmpleSectionCriterion
