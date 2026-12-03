import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.RealizedHornAttachments
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial unitInterval

universe u v

namespace KTheoryFoundations.Homotopy

private theorem finiteSourceEqualAtStage {D : ℕ ⥤ SSet.{u}} {c : Cocone D}
    (hc : IsColimit c) {A : SSet.{u}} [SSet.Finite A] {n : ℕ}
    (f g : A ⟶ D.obj n) (h : f ≫ c.ι.app n = g ≫ c.ι.app n) :
    ∃ (m : ℕ) (a : n ⟶ m), f ≫ D.map a = g ≫ D.map a := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  exact IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{u} hc f g h

section RealizedSequentialColimits

open P202.Cellular
open KTheoryFoundations.Topology

noncomputable local instance (X : SSet.{u}) : CWStructure (realization.obj X) := realizationCWStructure X

/-- A simplicial monomorphism realizes to a closed embedding. -/
private theorem realizationClosedEmbedding_of_mono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Topology.IsClosedEmbedding (realization.map f) := by
  rw [← Subfunctor.toRange_ι f, Functor.map_comp]
  exact (realizationSubcomplexClosedEmbedding (SSet.Subcomplex.range f)).comp
    ((TopCat.homeoOfIso (realization.mapIso (asIso (Subfunctor.toRange f)))).isClosedEmbedding)

/-- Every simplex in a sequential colimit comes from a finite stage. -/
private theorem simplexLiftsAtStage {D : ℕ ⥤ SSet.{u}} {c : Cocone D} (hc : IsColimit c)
    (a : SimplexCategoryᵒᵖ) (x : c.pt.obj a) :
    ∃ (n : ℕ) (y : (D.obj n).obj a), (c.ι.app n).app a y = x := by
  exact Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj a) hc) x

/-- A compact subset of a realized simplicial sequential colimit lies in the
realized image of one stage. -/
private theorem compactSubset_realizedColimit_stage {D : ℕ ⥤ SSet.{u}} {c : Cocone D}
    (hc : IsColimit c) (hmono : ∀ n, Mono (c.ι.app n))
    (K : Set (realization.obj c.pt)) (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ Set.range (realization.map (c.ι.app n)) := by
  classical
  obtain ⟨A, hA, hKA⟩ := P202.Topology.compactContainedInFiniteSubcomplex K hK
  let Cells := {d : Σ n, Cell (realization.obj c.pt) n // d.2 ∈ A.cells d.1}
  let : Fintype Cells := hA.fintype
  have hn (x : Cells) : ∃ n : ℕ,
      x.val.2.val ∈ (SSet.Subcomplex.range (c.ι.app n)).obj (op ⦋x.val.1⦌) :=
    simplexLiftsAtStage hc _ _
  choose stage hs using hn
  let n := Finset.univ.sup stage
  have hn_stage (x : Cells) : stage x ≤ n :=
    Finset.le_sup (f := stage) (Finset.mem_univ x)
  let B := SSet.Subcomplex.range (c.ι.app n)
  have hAB : A.carrier ⊆ (realizationCWSubcomplex B).carrier := by
    intro z hz
    obtain ⟨d, a, hz⟩ := Set.mem_iUnion₂.mp hz
    let cell : Cells := ⟨⟨d, a.val⟩, a.prop⟩
    have hmem : a.val.val ∈ B.obj (op ⦋d⦌) := by
      obtain ⟨y, hy⟩ := hs cell
      let v := homOfLE (hn_stage cell)
      refine ⟨(D.map v).app _ y, ?_⟩
      exact (congrArg (fun t : D.obj (stage cell) ⟶ c.pt => t.app (op ⦋d⦌) y)
        (c.w v)).trans hy
    exact Set.mem_iUnion₂.mpr ⟨d, ⟨a.val, hmem⟩, hz⟩
  use n
  have hr := hKA.trans hAB
  rw [realizationCWSubcomplex_carrier] at hr
  have := hmono n
  exact hr.trans (by
    intro z hz
    obtain ⟨x, rfl⟩ := hz
    let e := realization.mapIso (asIso (Subfunctor.toRange (c.ι.app n)))
    use e.inv x
    have he : e.hom ≫ realization.map B.ι = realization.map (c.ι.app n) := by
      change realization.map (Subfunctor.toRange (c.ι.app n)) ≫
        realization.map (Subfunctor.range (c.ι.app n)).ι = _
      rw [← Functor.map_comp, Subfunctor.toRange_ι]
    change realization.map (c.ι.app n) (e.inv x) = _
    rw [← he, ← TopCat.comp_app, Iso.inv_hom_id_assoc])

/-- Every continuous map from a compact space into such a colimit factors
continuously through one stage. -/
private theorem compactMap_realizedColimit_stage {D : ℕ ⥤ SSet.{u}} {c : Cocone D}
    (hc : IsColimit c) (hmono : ∀ n, Mono (c.ι.app n))
    {T : Type v} [TopologicalSpace T] [CompactSpace T]
    (f : C(T, realization.obj c.pt)) :
    ∃ (n : ℕ) (g : C(T, realization.obj (D.obj n))),
      (realization.map (c.ι.app n)).hom.comp g = f := by
  classical
  obtain ⟨n, hn⟩ := compactSubset_realizedColimit_stage hc hmono _ (isCompact_range f.continuous)
  have := hmono n
  choose g hg using (fun t : T => hn (Set.mem_range_self (f := f) t))
  refine ⟨n, ⟨g, ?_⟩, ContinuousMap.ext hg⟩
  apply (realizationClosedEmbedding_of_mono (c.ι.app n)).isEmbedding.isInducing.continuous_iff.mpr
  exact (show (realization.map (c.ι.app n)) ∘ g = f from funext hg).symm ▸ f.continuous

/-- Colimit inclusions for a sequence of simplicial monomorphisms are monomorphisms. -/
private theorem mono_cocone_of_sequence {D : ℕ ⥤ SSet.{u}} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ ⦃i j : ℕ⦄ (f : i ⟶ j), Mono (D.map f)) (n : ℕ) :
    Mono (c.ι.app n) := by
  rw [NatTrans.mono_iff_mono_app]
  intro a
  rw [mono_iff_injective]
  intro x y he
  have hxy : SSet.yonedaEquiv.symm x ≫ c.ι.app n =
      SSet.yonedaEquiv.symm y ≫ c.ι.app n := by
    apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using he
  obtain ⟨m, v, hv⟩ := finiteSourceEqualAtStage hc _ _ hxy
  have := h v
  rw [cancel_mono] at hv
  exact SSet.yonedaEquiv.symm.injective hv

open P202Specs.Topology
open scoped Topology.Homotopy unitInterval

private theorem path_of_comp_embedding {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {f : C(A, B)} (hf : Function.Injective f) {a b : A}
    (g : C(unitInterval, A)) (h : Path (f a) (f b)) (hg : f.comp g = h.toContinuousMap) :
    Joined a b := by
  exact ⟨{ toContinuousMap := g
           source' := hf ((ContinuousMap.congr_fun hg 0).trans h.source)
           target' := hf ((ContinuousMap.congr_fun hg 1).trans h.target) }⟩

private theorem cubeHomotopy_of_comp_embedding {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] {f : C(A, B)} (hf : Function.Injective f)
    {n : ℕ} {x : A} {y : B} (p : PointedMap A B x y)
    (hp : p.map = f) {a b : CubeMap n x}
    (H : (cubeMap p a).val.HomotopyRel (cubeMap p b).val (Cube.boundary (Fin n)))
    (g : C(unitInterval × (Fin n → unitInterval), A))
    (hg : f.comp g = H.toContinuousMap) :
    GenLoop.Homotopic a b := by
  subst f
  change a.val.HomotopicRel b.val _
  refine ⟨{ toContinuousMap := g
            map_zero_left := fun t => hf ((ContinuousMap.congr_fun hg (0, t)).trans
              (H.apply_zero t))
            map_one_left := fun t => hf ((ContinuousMap.congr_fun hg (1, t)).trans
              (H.apply_one t))
            prop' := fun t x hx => hf ((ContinuousMap.congr_fun hg (t, x)).trans
              (H.eq_fst t hx)) }⟩

/-- In a sequential simplicial colimit of monomorphisms, the inclusion of stage zero
is a realized weak equivalence if its comparison with every finite stage is one. -/
theorem weakEquivalence_realizedColimit_stageZero {D : ℕ ⥤ SSet.{u}} {c : Cocone D}
    (hc : IsColimit c) (hmono : ∀ ⦃i j : ℕ⦄ (f : i ⟶ j), Mono (D.map f))
    (h : ∀ n : ℕ, TopologyModelSpec.IsWeakEquivalence
      (realization.map (D.map (homOfLE (Nat.zero_le n)))).hom) :
    TopologyModelSpec.IsWeakEquivalence (realization.map (c.ι.app 0)).hom := by
  let p := (realization.map (c.ι.app 0)).hom
  let cₙ := fun n => (realization.map (c.ι.app n)).hom
  let tₙ := fun n => (realization.map (D.map (homOfLE (Nat.zero_le n)))).hom
  have hcₙ (n : ℕ) : (cₙ n).comp (tₙ n) = p := by
    change (realization.map (D.map (homOfLE (Nat.zero_le n))) ≫
      realization.map (c.ι.app n)).hom = _
    rw [← Functor.map_comp, c.w]
  have hpoint (n : ℕ) (x : realization.obj (D.obj 0)) : cₙ n (tₙ n x) = p x :=
    ContinuousMap.congr_fun (hcₙ n) x
  have hι := mono_cocone_of_sequence hc hmono
  have hinj (n : ℕ) : Function.Injective (cₙ n) := by
    have := hι n
    exact (realizationClosedEmbedding_of_mono (c.ι.app n)).isEmbedding.injective
  change KTheoryFoundations.Topology.IsWeakEquivalence p
  constructor
  · change Function.Bijective (componentMap p)
    constructor
    · intro x y
      induction x, y using Quotient.inductionOn₂ with
      | _ x y =>
        intro he
        have hxy : Joined (p x) (p y) := Quotient.exact he
        obtain ⟨path⟩ := hxy
        obtain ⟨n, g, hg⟩ := compactMap_realizedColimit_stage hc hι path.toContinuousMap
        let path' := path.cast (hpoint n x) (hpoint n y)
        have hj : Joined (tₙ n x) (tₙ n y) :=
          path_of_comp_embedding (hinj n) g path' hg
        exact (h n).1.injective (Quotient.sound hj)
    · intro y
      induction y using Quotient.inductionOn with
      | _ y =>
        obtain ⟨n, g, hg⟩ := compactMap_realizedColimit_stage hc hι
          (ContinuousMap.const Unit y)
        obtain ⟨x, hx⟩ := (h n).1.surjective (Quotient.mk _ (g ()))
        refine ⟨x, ?_⟩
        rw [← hcₙ n, P202.Topology.componentMap_comp]
        change componentMap (cₙ n) (componentMap (tₙ n) x) = _
        change componentMap (tₙ n) x = _ at hx
        exact (congrArg (componentMap (cₙ n)) hx).trans
          (congrArg (Quotient.mk _) (ContinuousMap.congr_fun hg ()))
  · intro d x
    let pp : PointedMap (realization.obj (D.obj 0)) (realization.obj c.pt) x (p x) := ⟨p, rfl⟩
    let pt := fun n => (⟨tₙ n, rfl⟩ : PointedMap _ _ x (tₙ n x))
    let pc := fun n => (⟨cₙ n, hpoint n x⟩ : PointedMap _ _ (tₙ n x) (p x))
    have he (n : ℕ) (a : CubeMap (d + 1) x) :
        cubeMap (pc n) (cubeMap (pt n) a) = cubeMap pp a :=
      GenLoop.ext _ _ (fun t => hpoint n (a t))
    change Function.Bijective (rawHigherMap d pp)
    constructor
    · intro a b
      induction a, b using Quotient.inductionOn₂ with
      | _ a b =>
        intro hab
        have hh : GenLoop.Homotopic (cubeMap pp a) (cubeMap pp b) := Quotient.exact hab
        obtain ⟨H⟩ := hh
        obtain ⟨n, g, hg⟩ := compactMap_realizedColimit_stage hc hι H.toContinuousMap
        let H' := H.cast (congrArg Subtype.val (he n a).symm)
          (congrArg Subtype.val (he n b).symm)
        have hg' : (cₙ n).comp g = H'.toContinuousMap :=
          hg.trans (ContinuousMap.ext (fun _ => rfl))
        have hh' : GenLoop.Homotopic (cubeMap (pt n) a) (cubeMap (pt n) b) :=
          cubeHomotopy_of_comp_embedding (hinj n) (pc n) rfl H' g hg'
        exact ((h n).2 d x).injective (Quotient.sound hh')
    · intro a
      induction a using Quotient.inductionOn with
      | _ a =>
        obtain ⟨n, g, hg⟩ := compactMap_realizedColimit_stage hc hι a.val
        let b : CubeMap (d + 1) (tₙ n x) := ⟨g, fun z hz => (hinj n)
          ((ContinuousMap.congr_fun hg z).trans ((GenLoop.boundary a z hz).trans (hpoint n x).symm))⟩
        obtain ⟨y, hy⟩ := ((h n).2 d x).surjective (Quotient.mk _ b)
        refine ⟨y, ?_⟩
        induction y using Quotient.inductionOn with
        | _ y =>
          change Quotient.mk _ (cubeMap (pt n) y) = Quotient.mk _ b at hy
          change Quotient.mk _ (cubeMap pp y) = Quotient.mk _ a
          rw [← he n y]
          have hpost := congrArg (rawHigherMap d (pc n)) hy
          change Quotient.mk _ (cubeMap (pc n) (cubeMap (pt n) y)) =
            Quotient.mk _ (cubeMap (pc n) b) at hpost
          exact hpost.trans (congrArg (Quotient.mk _) (GenLoop.ext _ _ (fun z =>
            ContinuousMap.congr_fun hg z)))

end RealizedSequentialColimits

section DeformationRetractions

/-- The homotopy is curried into the compact-open path space so that the
universal properties of ordinary topological colimits apply. -/
private structure DeformationRetraction {X Y : TopCat.{u}} (f : X ⟶ Y) where
  retraction : Y ⟶ X
  section_eq : f ≫ retraction = 𝟙 X
  paths : Y ⟶ TopCat.of C(unitInterval, Y)
  start (y : Y) : paths y 0 = y
  finish (y : Y) : paths y 1 = f (retraction y)
  fixed (x : X) (t : unitInterval) : paths (f x) t = f x

private def constantPaths (X : TopCat.{u}) : X ⟶ TopCat.of C(unitInterval, X) :=
  TopCat.ofHom ContinuousMap.const'

private def postcomposePaths {X Y : TopCat.{u}} (f : X ⟶ Y) :
    TopCat.of C(unitInterval, X) ⟶ TopCat.of C(unitInterval, Y) :=
  TopCat.ofHom ⟨f.hom.comp, ContinuousMap.continuous_postcomp f.hom⟩

private def evaluatePath (Y : TopCat.{u}) (t : unitInterval) :
    TopCat.of C(unitInterval, Y) ⟶ Y :=
  TopCat.ofHom ⟨fun p => p t, continuous_eval_const t⟩

private theorem DeformationRetraction.weakEquivalence {X Y : TopCat.{u}} {f : X ⟶ Y}
    (d : DeformationRetraction f) : TopologyModelSpec.IsWeakEquivalence f.hom := by
  have hl : Function.LeftInverse d.retraction f :=
    fun x => congrArg (fun g : X ⟶ X => g x) d.section_eq
  let H : (ContinuousMap.id Y).Homotopy (f.hom.comp d.retraction.hom) :=
    { toContinuousMap := d.paths.hom.uncurry.comp ContinuousMap.prodSwap
      map_zero_left := d.start
      map_one_left := d.finish }
  apply (KTheoryFoundations.Topology.whiteheadCompatibility f.hom).mpr
  apply P202.Topology.weakHomotopyEquivalence_of_comp f.hom d.retraction.hom
  · exact P202.Topology.weakHomotopyEquivalence_of_deformation d.retraction.hom f.hom hl H
  · have he : d.retraction.hom.comp f.hom = ContinuousMap.id X :=
      ContinuousMap.ext hl
    rw [he]
    exact P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl X)

private noncomputable def DeformationRetraction.ofPushout
    {A B X Y : TopCat.{u}} {a : A ⟶ X} {p : A ⟶ B} {f : X ⟶ Y} {b : B ⟶ Y}
    (sq : IsPushout a p f b) (d : DeformationRetraction p) : DeformationRetraction f := by
  have hr : a ≫ 𝟙 X = p ≫ d.retraction ≫ a := by
    rw [Category.comp_id, ← Category.assoc, d.section_eq, Category.id_comp]
  let r := sq.desc (𝟙 X) (d.retraction ≫ a) hr
  have hrl : f ≫ r = 𝟙 X := sq.inl_desc ..
  have hrr : b ≫ r = d.retraction ≫ a := sq.inr_desc ..
  have hglue : a ≫ f ≫ constantPaths Y = p ≫ d.paths ≫ postcomposePaths b := by
    apply TopCat.ext
    intro x
    apply ContinuousMap.ext
    intro t
    change f (a x) = b (d.paths (p x) t)
    rw [d.fixed, ← TopCat.comp_app p b, ← sq.w]
    rfl
  let h := sq.desc (f ≫ constantPaths Y) (d.paths ≫ postcomposePaths b) hglue
  have hhl : f ≫ h = f ≫ constantPaths Y := sq.inl_desc ..
  have hhr : b ≫ h = d.paths ≫ postcomposePaths b := sq.inr_desc ..
  have hs (x : X) (t : unitInterval) : h (f x) t = f x :=
    congrArg (fun k : X ⟶ TopCat.of C(unitInterval, Y) => k x t) hhl
  have hb (y : B) (t : unitInterval) : h (b y) t = b (d.paths y t) :=
    congrArg (fun k : B ⟶ TopCat.of C(unitInterval, Y) => k y t) hhr
  refine ⟨r, hrl, h, ?_, ?_, hs⟩
  · have he : h ≫ evaluatePath Y 0 = 𝟙 Y := by
      apply sq.hom_ext
      · exact TopCat.ext (fun x => hs x 0)
      · exact TopCat.ext (fun y => (hb y 0).trans (congrArg b (d.start y)))
    exact fun y => congrArg (fun k : Y ⟶ Y => k y) he
  · have he : h ≫ evaluatePath Y 1 = r ≫ f := by
      apply sq.hom_ext
      · exact TopCat.ext (fun x => (hs x 1).trans
          (congrArg f (congrArg (fun k : X ⟶ X => k x) hrl)).symm)
      · apply TopCat.ext
        intro y
        change h (b y) 1 = f (r (b y))
        rw [hb, d.finish, ← TopCat.comp_app p b, ← sq.w, TopCat.comp_app]
        exact congrArg f (congrArg (fun k : B ⟶ X => k y) hrr).symm
    exact fun y => congrArg (fun k : Y ⟶ Y => k y) he

private noncomputable def DeformationRetraction.ofCoproduct
    {J : Type v} {F G : Discrete J ⥤ TopCat.{u}} {c : Cocone F} {e : Cocone G}
    (hc : IsColimit c) (he : IsColimit e) (η : F ⟶ G) {f : c.pt ⟶ e.pt}
    (hf : ∀ j, c.ι.app j ≫ f = η.app j ≫ e.ι.app j)
    (d : ∀ j, DeformationRetraction (η.app j)) : DeformationRetraction f := by
  let rCone : Cocone G :=
    Cocone.mk c.pt (Discrete.natTrans (fun j => (d j).retraction ≫ c.ι.app j))
  let r := he.desc rCone
  have hr (j : Discrete J) : e.ι.app j ≫ r = (d j).retraction ≫ c.ι.app j :=
    he.fac rCone j
  have hrf : f ≫ r = 𝟙 c.pt := by
    apply hc.hom_ext
    intro j
    rw [← Category.assoc, hf, Category.assoc, hr, ← Category.assoc,
      (d j).section_eq, Category.id_comp, Category.comp_id]
  let hCone : Cocone G := Cocone.mk (TopCat.of C(unitInterval, e.pt))
    (Discrete.natTrans (fun j => (d j).paths ≫ postcomposePaths (e.ι.app j)))
  let h := he.desc hCone
  have hh (j : Discrete J) (y : G.obj j) (t : unitInterval) :
      h (e.ι.app j y) t = e.ι.app j ((d j).paths y t) :=
    congrArg (fun k : G.obj j ⟶ TopCat.of C(unitInterval, e.pt) => k y t) (he.fac hCone j)
  have hf' (j : Discrete J) (x : F.obj j) : f (c.ι.app j x) = e.ι.app j (η.app j x) :=
    congrArg (fun k : F.obj j ⟶ e.pt => k x) (hf j)
  refine ⟨r, hrf, h, ?_, ?_, ?_⟩
  · have hs : h ≫ evaluatePath e.pt 0 = 𝟙 e.pt := by
      apply he.hom_ext
      intro j
      apply TopCat.ext
      intro y
      exact (hh j y 0).trans (congrArg (e.ι.app j) ((d j).start y))
    exact fun y => congrArg (fun k : e.pt ⟶ e.pt => k y) hs
  · have ht : h ≫ evaluatePath e.pt 1 = r ≫ f := by
      apply he.hom_ext
      intro j
      apply TopCat.ext
      intro y
      change h (e.ι.app j y) 1 = f (r (e.ι.app j y))
      have hr' : r (e.ι.app j y) = c.ι.app j ((d j).retraction y) :=
        congrArg (fun k : G.obj j ⟶ c.pt => k y) (hr j)
      rw [hh, (d j).finish, hr', hf']
    exact fun y => congrArg (fun k : e.pt ⟶ e.pt => k y) ht
  · intro x t
    have hfix : f ≫ h ≫ evaluatePath e.pt t = f := by
      apply hc.hom_ext
      intro j
      apply TopCat.ext
      intro z
      change h (f (c.ι.app j z)) t = f (c.ι.app j z)
      rw [hf', hh, (d j).fixed]
    exact congrArg (fun k : c.pt ⟶ e.pt => k x) hfix

end DeformationRetractions

section RealizedAttachments

open KTheoryFoundations.Topology
open MorphismProperty

private def realizedDeformationRetractions : MorphismProperty SSet.{u} :=
  fun _ _ f => Nonempty (DeformationRetraction (realization.map f))

private theorem realizedDeformationRetractions_coproducts {P : MorphismProperty SSet.{u}}
    (h : P ≤ realizedDeformationRetractions) :
    coproducts.{u} P ≤ realizedDeformationRetractions := by
  intro X Y f hf
  obtain ⟨J, hJ⟩ := (coproducts_iff P f).mp hf
  obtain ⟨F, G, c, e, hc, he, η, hη⟩ := hJ
  let f := hc.desc (Cocone.mk e.pt (η ≫ e.ι))
  have hf (j : Discrete J) :
      (realization.mapCocone c).ι.app j ≫ realization.map f =
        (Functor.whiskerRight η realization).app j ≫ (realization.mapCocone e).ι.app j := by
    change realization.map (c.ι.app j) ≫ realization.map f =
      realization.map (η.app j) ≫ realization.map (e.ι.app j)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun g => realization.map g) (hc.fac _ j)
  exact ⟨DeformationRetraction.ofCoproduct
    (isColimitOfPreserves realization hc) (isColimitOfPreserves realization he)
    (Functor.whiskerRight η realization) hf (fun j => (h _ (hη j)).some)⟩

private theorem realizedDeformationRetractions_pushouts {P : MorphismProperty SSet.{u}}
    (h : P ≤ realizedDeformationRetractions) :
    P.pushouts ≤ realizedDeformationRetractions := by
  rintro _ _ f ⟨A, B, p, a, b, hp, sq⟩
  obtain ⟨d⟩ := h p hp
  exact ⟨DeformationRetraction.ofPushout (sq.map realization) d⟩

/-- With strong deformation retractions of the realized horns, every sequential
composition of pushouts of their coproducts realizes to a weak equivalence. -/
theorem weakEquivalence_realizedHornAttachments :
    RealizedHornAttachmentsSpec.weakEquivalence_realizedHornAttachments.{u} := by
  intro hHorn X Y f hf
  have horns : SSet.modelCategoryQuillen.J.{u} ≤ realizedDeformationRetractions := by
    intro A B p hp
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hp
    obtain ⟨n, ⟨i⟩⟩ := hp
    obtain ⟨r, hr, H, hH⟩ := hHorn n i
    refine ⟨⟨TopCat.ofHom r, TopCat.hom_ext hr,
      TopCat.ofHom (H.toContinuousMap.comp ContinuousMap.prodSwap).curry,
      H.apply_zero, H.apply_one, fun x t => hH t x⟩⟩
  have attachments := realizedDeformationRetractions_pushouts
    (realizedDeformationRetractions_coproducts horns)
  have monos : (coproducts.{u} SSet.modelCategoryQuillen.J.{u}).pushouts ≤
      monomorphisms SSet.{u} :=
    pushouts_le_iff.mpr (coproducts_le_iff.mpr SSet.modelCategoryQuillen.J_le_monomorphisms)
  obtain ⟨seq⟩ := hf
  let : IsStableUnderTransfiniteComposition.{u} (monomorphisms SSet.{u}) := inferInstance
  let : IsStableUnderTransfiniteComposition.{0} (monomorphisms SSet.{u}) :=
    IsStableUnderTransfiniteComposition.shrink₀ _
  let monoSeq := seq.ofLE monos
  have stageWeak (n : ℕ) :
      IsWeakEquivalence (realization.map (seq.F.map (homOfLE (Nat.zero_le n)))).hom := by
    induction n with
    | zero =>
        rw [show homOfLE (Nat.zero_le 0) = 𝟙 0 from Subsingleton.elim _ _,
          seq.F.map_id, realization.map_id]
        exact (whiteheadCompatibility _).mpr
          (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl _))
    | succ n ih =>
        rw [← homOfLE_comp (Nat.zero_le n) (Nat.le_succ n),
          Functor.map_comp, Functor.map_comp]
        have hNext : IsWeakEquivalence
            (realization.map (seq.F.map (homOfLE (Nat.le_succ n)))).hom :=
          (attachments _ (seq.map_mem n (not_isMax n))).some.weakEquivalence
        exact (whiteheadCompatibility _).mpr (P202.Topology.weakHomotopyEquivalence_comp _ _
          ((whiteheadCompatibility _).mp ih) ((whiteheadCompatibility _).mp hNext))
  have hmono ⦃i j : ℕ⦄ (a : i ⟶ j) : Mono (seq.F.map a) := by
    change Mono (monoSeq.F.map a)
    exact (monomorphisms.iff _).mp (monoSeq.mem_map a)
  have hcol := weakEquivalence_realizedColimit_stageZero seq.isColimit
    (fun _ _ a => hmono a) stageWeak
  rw [← seq.fac, Functor.map_comp]
  exact (whiteheadCompatibility _).mpr (P202.Topology.weakHomotopyEquivalence_comp _ _
    (P202.Topology.homeomorph_weakHomotopyEquivalence
      (TopCat.homeoOfIso (realization.mapIso seq.isoBot.symm)))
    ((whiteheadCompatibility _).mp hcol))

end RealizedAttachments

end KTheoryFoundations.Homotopy
