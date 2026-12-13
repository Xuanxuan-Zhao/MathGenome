import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SURA10
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ValuationDrop

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus (isomorphismLocusValue)

universe u
namespace GeoVolumeTwo.SURA10
open ContractedInjection ValuationDrop
set_option backward.isDefEq.respectTransparency false
variable {X Y Z T : Scheme.{u}}

/-- Append a chain whose allowed centers map into the original allowed set. -/
lemma extendSequence [IsIntegral X] [IsIntegral Z] {S : Set X} {D : Set Z}
    {b : Z ⟶ X} {n : ℕ} (hb : PointSequence X S true Z b n) (hm : Set.MapsTo b D S)
    {r : T ⟶ Z} {m : ℕ} (hr : PointSequence Z D true T r m) :
    PointSequence X S true T (r ≫ b) (n + m) := by
  obtain ⟨C,h⟩ := hr
  generalize ht : true = flag at h
  induction h with
  | nil =>
    rw [Category.id_comp, ← ht]
    exact hb
  | ordinary => contradiction
  | normalized prev p hc ha ih =>
    obtain ⟨A,hA⟩ := ih rfl
    simp only [Category.assoc]
    exact ⟨_, PointChain.normalized hA p hc (hm ha)⟩
  | transport prev e ih =>
    obtain ⟨A,hA⟩ := ih ht
    rw [Category.assoc]
    exact ⟨A,hA.transport e⟩

lemma isoOfNoCurves [IsNoetherian X] (f : Y ⟶ X) (hf : IsModification f)
    (hn : isNormal X) (hd : schemeDimension X = 2) (models : HasFiniteSurfaceModels X)
    (he : ¬ (contractedCurves f).Nonempty) : IsIso f := by
  have : IsIntegral Y := hf.2.1
  have : IsProper f := hf.2.2.1
  have := noeth f
  have exc := ExceptionalSet.exceptional f hf hn hd
  have hi : IsIso (f ∣_ ⊤) := by
    apply exc.2.2.2
    intro x _
    by_contra hx
    have dy := dimModel f hf models x (exc.2.1 x hx).2
    have eq : f '' contractedCurves f = (isomorphismLocusValue f)ᶜ :=
      (ExceptionalSet.contracted f hf hn hd dy).2
    have hx' : x ∈ f '' contractedCurves f := by rw [eq]; exact hx
    obtain ⟨y,hy,_⟩ := hx'
    exact he ⟨y,hy⟩
  have h : IsIso ((f ∣_ ⊤) ≫ X.topIso.hom) := inferInstance
  rw [Scheme.topIso_hom, morphismRestrict_ι, Scheme.Hom.preimage_top, ← Scheme.topIso_hom] at h
  exact IsIso.of_isIso_comp_left Y.topIso.hom f

/-- On a normal model, it suffices to allow centers under contracted curves. -/
lemma dominateNormal (k : ℕ) :
    ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] (f : Y ⟶ X),
      IsNormalModification f → isNormal X → schemeDimension X = 2 →
      HasFiniteSurfaceModels X → (contractedCurves f).ncard = k →
      ∃ (Z : Scheme.{u}) (b : Z ⟶ X) (n : ℕ),
        PointSequence X (f '' contractedCurves f) true Z b n ∧ Dominates b f := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro X Y _ _ f hf hn hd models hk
    by_cases he : (contractedCurves f).Nonempty
    · obtain ⟨y,hy⟩ := he
      obtain ⟨Z,T,b,p,q,n,seq,hb,_,hq,sq,maps,_,_,lt⟩ :=
        reduction f hf hn hd models y hy
      have : IsIntegral Z := hb.1.2.1
      have : IsProper b := hb.1.2.2.1
      have := noeth b
      have dz := dimModel b hb.1 models _ (centerHeight f hf hn hd y hy)
      have models' : HasFiniteSurfaceModels Z := fun W _ g hg =>
        models W _ (comp hg hb.1)
      rw [hk] at lt
      obtain ⟨W,r,m,seq',s,hs⟩ := ih _ lt q hq hb.2 dz models' rfl
      have first : PointSequence X (f '' contractedCurves f) true Z b n := by
        have hsub : Set.MapsTo (𝟙 X : X ⟶ X) {f y} (f '' contractedCurves f) := by
          rintro x (rfl : x = f y)
          exact ⟨y,hy,rfl⟩
        simpa using extendSequence (n := 0) ⟨_,.nil true⟩ hsub seq
      have next : Set.MapsTo b (q '' contractedCurves q) (f '' contractedCurves f) := by
        rintro _ ⟨t,ht,rfl⟩
        exact ⟨p t,maps ht,congrArg (fun g : T ⟶ X => g t) sq⟩
      refine ⟨W,r ≫ b,n+m,extendSequence first next seq',s ≫ p,?_⟩
      rw [Category.assoc, sq, ← Category.assoc, hs]
    · have := isoOfNoCurves f hf.1 hn hd models he
      exact ⟨X,𝟙 X,0,⟨_,.nil true⟩,inv f,IsIso.inv_hom_id f⟩

theorem domination : Specs.GeoVolumeTwo.SURA10.domination.{u} := by
  intro X Y _ _ _ f hf hn hd models
  have := (models Y f hf).2
  have hν := ContractedInjection.norm Y
  let g := fromNormalization Y ≫ f
  have hg : IsNormalModification g := ⟨comp hν.1 hf,hν.2⟩
  obtain ⟨Z,b,n,seq,s,hs⟩ := dominateNormal _ g hg hn hd models rfl
  refine ⟨Z,b,n,?_,s ≫ fromNormalization Y,by rw [Category.assoc]; exact hs⟩
  have sub : Set.MapsTo (𝟙 X : X ⟶ X) (g '' contractedCurves g)
      (isomorphismLocusValue g)ᶜ := by
    rintro _ ⟨y,hy,rfl⟩
    have : IsIntegral (normalization Y) := hg.1.2.1
    have : IsProper g := hg.1.2.2.1
    have := noeth g
    have dy := dimModel g hg.1 models _ (centerHeight g hg hn hd y hy)
    exact (ExceptionalSet.contracted g hg.1 hn hd dy).2.subset ⟨y,hy,rfl⟩
  simpa [g] using extendSequence (n := 0) ⟨_,.nil true⟩ sub seq

end GeoVolumeTwo.SURA10
