import Mathlib.RingTheory.Flat.TorsionFree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GenericFreeness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
import Mathlib.RingTheory.Etale.QuasiFinite
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GroupBoundary
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SmoothFactorial
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FiniteNorm
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralHyperplaneSectionsOfSurfaces
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open MonObj GrpObj Opposite
open scoped CategoryTheory.Obj
open SchemeFoundations.DivisorSpecs SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.CartierDivisorRestrictionSequences (RepresentsEffective)
open Specs.GeoVolumeTwo.GroupBoundary Specs.GeoVolumeTwo.FiniteNorm
open private integral_of_smooth_connected from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralHyperplaneSectionsOfSurfaces

universe u
noncomputable section
namespace GeoVolumeTwo.GroupBoundary
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {G : SchemeOverRing k} {r : ℕ}

theorem integral (G : SchemeOverRing k) [Smooth G.hom] [IsProper G.hom]
    [ConnectedSpace G.left] : IsIntegral G.left := by
  let := QuasiCompact.compactSpace_of_compactSpace G.hom
  exact integral_of_smooth_connected G.hom

theorem boundary (G : SchemeOverRing k) [Smooth G.hom] [IsProper G.hom]
    [IsIntegral G.left] :
    ∃ B : Boundary G, nonvanishing (M := associatedModule B.D) (U := ⊤) B.sectionOne = B.U := by
  obtain ⟨_, ⟨U,hU,rfl⟩, hx, _⟩ := G.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint G.left)) isOpen_univ
  have hn : Nonempty U := ⟨⟨_,hx⟩⟩
  obtain ⟨I,hI⟩ := SmoothFactorial.boundary G.hom U hU hn
  obtain ⟨d,hd⟩ := SchemeFoundations.CartierAndWeilDivisors.effectiveToCartier G.left
  have he : IsEffectiveCartier I.val.subschemeι.ker := by rw [I.val.ker_subschemeι]; exact I.prop
  have hr : RepresentsEffective ⟨I.val.subschemeι.ker, he⟩ (d I) := by
    have eq : (⟨I.val.subschemeι.ker, he⟩ : SchemeFoundations.DivisorSpecs.EffectiveCartier G.left) =
        I := Subtype.ext I.val.ker_subschemeι
    rw [eq]
    exact hd I
  obtain ⟨s,hs,hv⟩ := SchemeFoundations.CartierDivisorRestrictionSequences.effectiveDivisorSection
    I.val.subschemeι he (d I) hr
  rw [I.val.range_subschemeι, hI, compl_compl] at hv
  exact ⟨⟨U,hU,hn,I,hI,d I,hd I,SchemeFoundations.CartierAndWeilDivisors.associatedLine _ _,
    s,hs⟩, SetLike.coe_injective hv⟩

variable [GrpObj G] [IsIntegral G.left]

theorem normFamily (C : Chart G r) (B : Boundary G) :
    FiniteFree C.p ∧ ∃ h : IsLineBundle (moved C B), Nonempty (Norm C.p ⟨_,h⟩) := by
  have hp : FiniteFree C.p := FiniteNorm.finiteFree_snd _ _ C.finite
  have h : IsLineBundle (moved C B) :=
    SchemeFoundations.LineBundles.pullbackIsLineBundle C.translate _ B.line
  exact ⟨hp,h,FiniteNorm.construction _ hp ⟨_,h⟩⟩

omit [IsIntegral G.left] in
theorem rightIso (w : Point G) : IsIso (rightTranslate w) := by
  let e : G ≅ G := {
    hom := (𝟙 G) * (toUnit G ≫ w)
    inv := (𝟙 G) * (toUnit G ≫ w⁻¹)
    hom_inv_id := by simp [MonObj.comp_mul, GrpObj.comp_inv]
    inv_hom_id := by simp [MonObj.comp_mul, GrpObj.comp_inv] }
  exact ⟨⟨e.inv.left, congrArg (fun f : G ⟶ G => f.left) e.hom_inv_id,
    congrArg (fun f : G ⟶ G => f.left) e.inv_hom_id⟩⟩

omit [IsIntegral G.left] in
theorem leftIso (g : Point G) : IsIso (((toUnit G ≫ g) * (𝟙 G)).left) := by
  let e : G ≅ G := {
    hom := (toUnit G ≫ g) * (𝟙 G)
    inv := (toUnit G ≫ g⁻¹) * (𝟙 G)
    hom_inv_id := by simp [MonObj.comp_mul, GrpObj.comp_inv]
    inv_hom_id := by simp [MonObj.comp_mul, GrpObj.comp_inv] }
  exact ⟨⟨e.inv.left, congrArg (fun f : G ⟶ G => f.left) e.hom_inv_id,
    congrArg (fun f : G ⟶ G => f.left) e.inv_hom_id⟩⟩

variable [IsAlgClosed k] [Smooth G.hom] [IsProper G.hom]

def value {X : SchemeOverRing k} (w : Point X) : X.left :=
  w.left (IsLocalRing.closedPoint k)

omit [GrpObj G] [IsIntegral G.left] [Smooth G.hom] [IsProper G.hom] in
theorem parameterType (C : Chart G r) : LocallyOfFiniteType C.V.hom := by
    change LocallyOfFiniteType (_ ≫ (space k r).hom)
    have : LocallyOfFiniteType (space k r).hom := by
      change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin r) k)))
      apply HasRingHomProperty.Spec_iff.mpr
      exact RingHom.finiteType_algebraMap.mpr (inferInstanceAs (Algebra.FiniteType k (MvPolynomial (Fin r) k)))
    infer_instance

omit [GrpObj G] [IsIntegral G.left] [Smooth G.hom] in
theorem points_over (C : Chart G r) (v : Point C.V) :
    let F := {w : Point C.W | w ≫ C.q = v}
    F.Finite ∧ F.Nonempty := by
  let := C.embedding
  let := C.onto
  let := C.finite.1
  let : LocallyOfFiniteType C.W.hom := by rw [← Over.w C.j]; infer_instance
  let := parameterType C
  constructor
  · refine Set.Finite.of_injOn (f := value) ?_ ?_ (C.q.left.finite_preimage_singleton (value v))
    · intro w hw
      change value (w ≫ C.q) = value v
      exact congrArg value hw
    · intro w _ z _ h
      exact Over.OverMorphism.ext (ext_of_apply_closedPoint_eq C.W.hom w.w z.w h)
  · obtain ⟨y,hy⟩ := C.q.left.surjective (value v)
    have hv : IsClosed {value v} := (pointEquivClosedPoint C.V.hom ⟨v.left,v.w⟩).property
    have hyc : IsClosed {y} := by
      have hd := C.q.left.isDiscrete_preimage_singleton (value v)
      exact isClosed_of_subset_discrete_closed (Set.singleton_subset_iff.mpr hy) hd (hv.preimage C.q.left.continuous)
    let w : Point C.W := Over.homMk (pointOfClosedPoint C.W.hom y hyc)
      (pointOfClosedPoint_comp _ _ _)
    refine ⟨w, Over.OverMorphism.ext (ext_of_apply_closedPoint_eq C.V.hom
      (w ≫ C.q).w v.w ?_)⟩
    change C.q.left (pointOfClosedPoint C.W.hom y hyc _) = value v
    rwa [pointOfClosedPoint_apply]

omit [IsIntegral G.left] [IsAlgClosed k] [Smooth G.hom] in
theorem affineIntersection (U : G.left.Opens) (hU : IsAffineOpen U)
    (S : Set (Point G)) (hf : S.Finite) (hn : S.Nonempty) :
    ∃ V : G.left.Opens, IsAffineOpen V ∧
      ∀ x : G.left, x ∈ V ↔ ∀ w ∈ S, rightTranslate w x ∈ U := by
  let : G.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from G.hom]
    infer_instance
  induction S, hf using Set.Finite.induction_on with
  | empty => simp at hn
  | @insert w S _ _ ih =>
    let := rightIso w
    have hw := hU.preimage_of_isIso (rightTranslate w)
    by_cases hs : S.Nonempty
    · obtain ⟨V,hV,e⟩ := ih hs
      refine ⟨_, hw.inf hV, fun x => ?_⟩
      change rightTranslate w x ∈ U ∧ x ∈ V ↔ _
      rw [e, Set.forall_mem_insert]
    · rw [Set.not_nonempty_iff_eq_empty.mp hs]
      refine ⟨_,hw,fun x => ?_⟩
      simp

omit [Smooth G.hom] in
theorem avoid (B : Boundary G) (C : Chart G r) (g : Point G) :
    ∃ v : Point C.V, ∀ w : Point C.W, w ≫ C.q = v →
      rightTranslate (w ≫ C.j) (value g) ∈ B.U := by
  let := C.embedding
  let := C.inhabited
  let := C.finite.1
  let : LocallyOfFiniteType C.W.hom := by rw [← Over.w C.j]; infer_instance
  let : JacobsonSpace C.W.left := LocallyOfFiniteType.jacobsonSpace C.W.hom
  let : PreirreducibleSpace C.W.left := C.j.left.isOpenEmbedding.preirreducibleSpace
  let : IrreducibleSpace C.W.left := ⟨inferInstance⟩
  let l := (toUnit G ≫ g) * (𝟙 G)
  let : IsIso l.left := leftIso g
  let m := C.j.left ≫ l.left
  let A := (m ⁻¹' (B.U : Set G.left))ᶜ
  have hA : IsClosed A := (B.U.isOpen.preimage m.continuous).isClosed_compl
  let Z := C.q.left '' A
  have hZ : IsClosed Z := C.q.left.isClosedMap A hA
  let eta := genericPoint C.W.left
  have good : eta ∈ C.q.left ⁻¹' Zᶜ := by
    rintro ⟨x,hx,he⟩
    have e : eta = x := (C.q.left.isDiscrete_preimage_singleton (C.q.left eta)).eq_of_specializes
      (genericPoint_specializes x) rfl he
    apply hx
    change m x ∈ B.U
    rw [← e, show m eta = genericPoint G.left from genericPoint_eq_of_isOpenImmersion m]
    obtain ⟨⟨z,hz⟩⟩ := B.inhabited
    exact (genericPoint_specializes z).mem_open B.U.isOpen hz
  obtain ⟨y,hy,hyc⟩ := nonempty_inter_closedPoints ⟨eta,good⟩
    (hZ.isOpen_compl.preimage C.q.left.continuous).isLocallyClosed
  let u : Point C.W := Over.homMk (pointOfClosedPoint C.W.hom y hyc)
    (pointOfClosedPoint_comp _ _ _)
  refine ⟨u ≫ C.q, fun w hw => ?_⟩
  have hw' : C.q.left (value w) = C.q.left y := by
    change value (w ≫ C.q) = _
    rw [hw]
    change C.q.left (pointOfClosedPoint C.W.hom y hyc _) = _
    rw [pointOfClosedPoint_apply]
  have hm : m (value w) ∈ B.U := by
    by_contra h
    exact hy ⟨value w,h,hw'⟩
  have e : g ≫ ((𝟙 G) * (toUnit G ≫ w ≫ C.j)) = w ≫ C.j ≫ l := by
    simp [l, MonObj.comp_mul, ← Category.assoc]
  change value (g ≫ ((𝟙 G) * (toUnit G ≫ w ≫ C.j))) ∈ B.U
  rw [e]
  exact hm

section NormOpen
open FiniteNorm
open private nonvanishing_criterion isIso_sectionMap_iff from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} {U : X.Opens} {q : Y ⟶ X} {L : LineBundle Y}

theorem unitNorm {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S] (a : S) :
    IsUnit (Algebra.norm R a) ↔ IsUnit a := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det] at h
  obtain ⟨b,hb⟩ := ((Module.End.isUnit_iff _).mp h).surjective 1
  exact isUnit_iff_exists_inv.mpr ⟨b,hb⟩

theorem frameUnit {M : LineBundle X} (s : Γ(M.val,⊤)) (a : Γ(M.val,U))
    (ha : GeneratesOn M.val a) (t : Γ(X,U)) (ht : t • a = resTo M.val le_top s) :
    U ≤ nonvanishing (M := M.val) (U := ⊤) s ↔ IsUnit t := by
  constructor
  · intro h
    have e := SchemeFoundations.LineBundles.nonvanishingTrivializes X M.val ⊤ s le_top
    have hgen : GeneratesOn (U := U) M.val (resTo M.val le_top s) :=
      by
        have d := GeneratesOn.restrict (A := M.val) ((isIso_sectionMap_iff _).mp e) h
        change GeneratesOn M.val (resTo M.val h (resTo M.val le_top s)) at d
        rwa [res_trans] at d
    rw [← ht] at hgen
    have h1 := hgen U le_rfl
    have h2 := ha U le_rfl
    rw [res_id] at h1 h2
    obtain ⟨b,hb⟩ := h1.surjective a
    exact isUnit_iff_exists_inv.mpr ⟨b,h2.injective (by
      change (t * b) • a = (1 : Γ(X,U)) • a
      rw [mul_comm, mul_smul, one_smul]
      exact hb)⟩
  · intro ht' x hx
    apply (nonvanishing_criterion M.prop s a ((isIso_sectionMap_iff _).mpr ha)
      le_top le_rfl t (by change resTo M.val le_top s = t • resTo M.val le_rfl a
                          rw [res_id, ht]) x hx).mpr
    rwa [X.basicOpen_of_isUnit ht']

theorem chartUnit (N : Norm q L) (w : AdaptedChart N) (s : Γ(L.val,⊤)) :
    w.dom ≤ nonvanishing (M := N.line.val) (U := ⊤) (N.normSection s) ↔
      q ⁻¹ᵁ w.dom ≤ nonvanishing (M := L.val) (U := ⊤) s := by
  have h := w.hs _ le_rfl
  rw [res_id] at h
  obtain ⟨t,ht⟩ := h.surjective (resTo L.val le_top s)
  rw [frameUnit (M := N.line) _ _ w.ha _ (w.coefficient s t ht).symm,
    frameUnit (M := L) _ _ w.hs _ ht]
  let := (q.app w.dom).hom.toAlgebra
  let b : Module.Basis (Fin w.n) Γ(X,w.dom) Γ(Y,q ⁻¹ᵁ w.dom) := w.b
  let : Module.Free Γ(X,w.dom) Γ(Y,q ⁻¹ᵁ w.dom) := Module.Free.of_basis b
  let : Module.Finite Γ(X,w.dom) Γ(Y,q ⁻¹ᵁ w.dom) := Module.Finite.of_basis b
  exact unitNorm t

theorem adaptedWithin (hq : FiniteFree q) (N : Norm q L) {x : X} (hx : x ∈ U) :
    ∃ w : AdaptedChart N, x ∈ w.dom ∧ w.dom ≤ U := by
  obtain ⟨w,hw⟩ := adapted_exists hq N x
  obtain ⟨D,a,hd,i⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ w.dom ⊓ U from ⟨hw,hx⟩)
  let j := i.trans inf_le_left
  obtain ⟨b,hb⟩ := w.restrictMatch hq a j
  exact ⟨⟨D,a,w.n,b,_,w.hs.restrict (q.preimage_mono j),_,w.ha.restrict j,hb⟩,hd,i.trans inf_le_right⟩

/-- A determinant is invertible on a neighbourhood exactly when the original section
generates over its inverse image. Closedness of the finite map turns this into a fibre test. -/
theorem normOpen (hq : FiniteFree q) (N : Norm q L) (s : Γ(L.val,⊤)) (x : X) :
    x ∈ nonvanishing (M := N.line.val) (U := ⊤) (N.normSection s) ↔
      ∀ y : Y, q y = x → y ∈ nonvanishing (M := L.val) (U := ⊤) s := by
  constructor
  · intro hx y hy
    obtain ⟨w,hw,hle⟩ := adaptedWithin hq N hx
    exact (chartUnit N w s).mp hle (show q y ∈ w.dom from hy.symm ▸ hw)
  · intro h
    let := hq.1
    let U := nonvanishing (M := L.val) (U := ⊤) s
    let V : X.Opens := ⟨(q '' (U : Set Y)ᶜ)ᶜ, (q.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
    have hx : x ∈ V := by
      rintro ⟨y,hy,e⟩
      exact hy (h y e)
    obtain ⟨w,hw,hle⟩ := adaptedWithin hq N hx
    refine (chartUnit N w s).mpr ?_ hw
    intro y hy
    by_contra hn
    exact hle (show q y ∈ w.dom from hy) ⟨y,hn,rfl⟩

end NormOpen

open private pullSection_nonvanishing from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple

theorem above {T X : SchemeOverRing k} (f : T ⟶ X) [IsFinite f.left]
    [LocallyOfFiniteType X.hom] (x : Point X) (y : T.left) (hy : f.left y = value x) :
    ∃ t : Point T, value t = y ∧ t ≫ f = x := by
  let : LocallyOfFiniteType T.hom := by rw [← Over.w f]; infer_instance
  have hx : IsClosed {value x} := (pointEquivClosedPoint X.hom ⟨x.left,x.w⟩).property
  have hc : IsClosed {y} := isClosed_of_subset_discrete_closed
    (Set.singleton_subset_iff.mpr hy) (f.left.isDiscrete_preimage_singleton (value x))
    (hx.preimage f.left.continuous)
  let t : Point T := Over.homMk (pointOfClosedPoint T.hom y hc) (pointOfClosedPoint_comp _ _ _)
  have e : value t = y := pointOfClosedPoint_apply _ _ _ _
  exact ⟨t,e,Over.OverMorphism.ext (ext_of_apply_closedPoint_eq X.hom (t ≫ f).w x.w
    ((congrArg f.left e).trans hy))⟩

section Product
variable (C : Chart G r)
abbrev total : SchemeOverRing k := Over.mk (C.p ≫ (G ⊗ C.V).hom)
abbrev down : total C ⟶ G ⊗ C.V := Over.homMk C.p rfl
abbrev side : total C ⟶ C.W := Over.homMk (Limits.pullback.fst _ _) (by
  change _ = C.p ≫ (G ⊗ C.V).hom
  rw [← Over.w C.q, ← Category.assoc, Limits.pullback.condition, Category.assoc, Over.w])
omit [GrpObj G] [IsIntegral G.left] [IsAlgClosed k] [Smooth G.hom] [IsProper G.hom] in
theorem square : side C ≫ C.q = down C ≫ snd G C.V :=
  Over.OverMorphism.ext Limits.pullback.condition

omit [GrpObj G] [IsIntegral G.left] [IsAlgClosed k] [Smooth G.hom] [IsProper G.hom] in
theorem pairLift (g : Point G) (w : Point C.W) (v : Point C.V) (hw : w ≫ C.q = v) :
    ∃ t : Point (total C), t ≫ down C = lift g v ∧ t ≫ side C = w := by
  have e : w.left ≫ C.q.left = (lift g v).left ≫ (snd G C.V).left := by
    change (w ≫ C.q).left = (lift g v ≫ snd G C.V).left
    rw [hw, lift_snd]
  let t : Point (total C) := Over.homMk (Limits.pullback.lift _ _ e) (by
    change _ ≫ Limits.pullback.snd _ _ ≫ _ = _
    rw [Limits.pullback.lift_snd_assoc, Over.w])
  exact ⟨t,Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ e),
    Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ e)⟩

omit [IsIntegral G.left] [IsAlgClosed k] [Smooth G.hom] [IsProper G.hom] in
theorem translateValue (g : Point G) (v : Point C.V) (t : Point (total C))
    (ht : t ≫ down C = lift g v) :
    C.translate (value t) = rightTranslate ((t ≫ side C) ≫ C.j) (value g) := by
  change value (t ≫ ((down C ≫ fst G C.V) * (side C ≫ C.j))) =
    value (g ≫ ((𝟙 G) * (toUnit G ≫ (t ≫ side C) ≫ C.j)))
  simp [MonObj.comp_mul, ← Category.assoc, ht]
end Product

/-- On closed points every point of the finite fibre is rational. The Jacobson
property then lets us compare the resulting opens on the whole group. -/
theorem fibrePoint (B : Boundary G)
    (hb : nonvanishing (M := associatedModule B.D) (U := ⊤) B.sectionOne = B.U)
    (C : Chart G r) (hp : FiniteFree C.p) (h : IsLineBundle (moved C B))
    (N : Norm C.p ⟨_,h⟩) (v : Point C.V) (g : Point G) :
    value g ∈ locus C B h N v ↔
      ∀ w : Point C.W, w ≫ C.q = v → rightTranslate (w ≫ C.j) (value g) ∈ B.U := by
  have es : sliceMap G v (value g) = value (lift g v) := by
    change value (g ≫ lift (𝟙 G) (toUnit G ≫ v)) = _
    simp [comp_lift, ← Category.assoc]
  have em : nonvanishing (M := moved C B) (U := ⊤) (movedSection C B) =
      C.translate ⁻¹ᵁ B.U := by
    rw [← hb]
    exact pullSection_nonvanishing C.translate B.line B.sectionOne
  change sliceMap G v (value g) ∈ nonvanishing (M := N.line.val) (U := ⊤)
    (N.normSection (movedSection C B)) ↔ _
  rw [es, normOpen hp N, em]
  constructor
  · intro a w hw
    obtain ⟨t,ht,he⟩ := pairLift C g w v hw
    have ht' : C.translate (value t) ∈ B.U := a (value t) (congrArg value ht)
    rwa [translateValue C g v t ht, he] at ht'
  · intro a y hy
    let := parameterType C
    let : LocallyOfFiniteType (G ⊗ C.V).hom := by
      change LocallyOfFiniteType (Limits.pullback.fst G.hom C.V.hom ≫ G.hom)
      infer_instance
    let : IsFinite (down C).left := hp.1
    obtain ⟨t,rfl,ht⟩ := above (down C) (lift g v) y hy
    change C.translate (value t) ∈ B.U
    rw [translateValue C g v t ht]
    apply a
    rw [Category.assoc, square, ← Category.assoc, ht, lift_snd]

omit [GrpObj G] [IsIntegral G.left] [Smooth G.hom] in
theorem open_le (A D : G.left.Opens) (h : ∀ g : Point G, value g ∈ A → value g ∈ D) :
    A ≤ D := by
  let : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  intro x hx
  by_contra hd
  obtain ⟨y,⟨ha,hn⟩,hc⟩ := nonempty_inter_closedPoints
    (show ((A : Set G.left) ∩ (D : Set G.left)ᶜ).Nonempty from ⟨x,hx,hd⟩)
    (A.isOpen.isLocallyClosed.inter D.isOpen.isClosed_compl.isLocallyClosed)
  let g : Point G := Over.homMk (pointOfClosedPoint G.hom y hc) (pointOfClosedPoint_comp _ _ _)
  have e : value g = y := pointOfClosedPoint_apply _ _ _ _
  exact hn (e ▸ h g (e.symm ▸ ha))

theorem familyOfChart (C : Chart G r) :
    ∃ (B : Boundary G) (_ : FiniteFree C.p) (h : IsLineBundle (moved C B))
      (N : Norm C.p ⟨_, h⟩),
      (∀ v : Point C.V, IsAffineOpen (locus C B h N v) ∧
        ∀ x : G.left, x ∈ locus C B h N v ↔
          ∀ w : Point C.W, w ≫ C.q = v → rightTranslate (w ≫ C.j) x ∈ B.U) ∧
      (⨆ v : Point C.V, locus C B h N v) = ⊤ := by
  obtain ⟨B,hb⟩ := boundary G
  obtain ⟨hp,h,⟨N⟩⟩ := normFamily C B
  refine ⟨B,hp,h,N,?_,?_⟩
  · intro v
    obtain ⟨hf,hn⟩ := points_over C v
    let j := fun w : Point C.W => w ≫ C.j
    obtain ⟨V,hV,e⟩ := affineIntersection B.U B.affine (j '' {w | w ≫ C.q = v})
      (hf.image j) (hn.image j)
    simp only [Set.forall_mem_image, Set.mem_ofPred_eq, j] at e
    have eq : locus C B h N v = V := by
      apply le_antisymm
      · exact open_le _ _ fun g => ((fibrePoint B hb C hp h N v g).trans (e _).symm).mp
      · exact open_le _ _ fun g => ((fibrePoint B hb C hp h N v g).trans (e _).symm).mpr
    rw [eq]
    exact ⟨hV,e⟩
  · apply top_unique
    apply open_le
    intro g _
    obtain ⟨v,hv⟩ := avoid B C g
    exact (le_iSup (locus C B h N) v : locus C B h N v ≤ _)
      ((fibrePoint B hb C hp h N v g).mpr hv)

open private localizedMonomialBasis from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GenericFreeness
open scoped TensorProduct

/-- After generic freeness, one finite fibre suffices to bound the size of the basis. -/
theorem finite_of_free_quasiFinite (R S : Type u) [CommRing R] [Nontrivial R]
    [CommRing S] [Algebra R S] [Module.Free R S] [Algebra.QuasiFinite R S] :
    Module.Finite R S := by
  obtain ⟨p,hp⟩ := Ideal.exists_maximal R
  let b := Module.Free.chooseBasis R S
  let : Module.Finite p.ResidueField (p.ResidueField ⊗[R] S) := .of_quasiFinite
  let := Module.Finite.finite_basis (b.baseChange p.ResidueField)
  exact Module.Finite.of_basis b

theorem finiteFreeSpec (R S : Type u) [CommRing R] [Nontrivial R]
    [CommRing S] [Algebra R S] [Module.Free R S] [Algebra.QuasiFinite R S] :
    FiniteFree (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let := finite_of_free_quasiFinite R S
  let A := CommRingCat.of R
  let B := CommRingCat.of S
  let φ : A ⟶ B := CommRingCat.ofHom (algebraMap R S)
  obtain ⟨_,p,_⟩ := SchemeFoundations.AffineModuleOperations.affine_adjoint_formulas.{u}
  let I := (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of B B)
  let e : (push (Spec.map φ)).obj (unit (Spec B)) ≅ tilde I := (p φ).app (ModuleCat.of B B)
  let t : S ≃ₗ[R] I := { AddEquiv.refl S with
    map_smul' := fun r x => Algebra.smul_def r x }
  exact ⟨(IsFinite.SpecMap_iff φ).mpr
    (show (algebraMap R S).Finite from RingHom.finite_algebraMap.mpr inferInstance),
    FiniteNorm.finiteFree_transport e.symm ((QCoh.finiteFree A I).mpr
      ⟨Module.Finite.equiv t, Module.Projective.of_equiv' t⟩)⟩

/-- Invert the leading coefficients giving a monomial basis and use quasi-finiteness
to see that only finitely many basis monomials survive. -/
theorem shrinkSpec (R S : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (he : Etale (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    ∃ (s : R), s ≠ 0 ∧
      ∃ f : Spec (.of (Localization.Away (algebraMap R S s))) ⟶ Spec (.of (Localization.Away s)),
        FiniteFree f ∧ Etale f ∧
        f ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s))) =
          Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (algebraMap R S s)))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  obtain ⟨n,p,hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R S)
  obtain ⟨s,hs,J,b,_⟩ := localizedMonomialBasis MonomialOrder.lex p hp
  let A := Localization.Away s
  let D := Localization.Away (algebraMap R S s)
  let : Algebra A D := localizationAlgebra (Submonoid.powers s) S
  let : IsScalarTower R A D := isScalarTower_localizationAlgebra (Submonoid.powers s) S
  let : Module.Free A D := Module.Free.of_basis b
  let f := Spec.map (CommRingCat.ofHom (algebraMap A D))
  let j := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have eq : f ≫ j = Spec.map (CommRingCat.ofHom (algebraMap S D)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
    simp only [f,j,← Spec.map_comp,← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq R A D, ← IsScalarTower.algebraMap_eq R S D]
  have : Etale (f ≫ j) := by rw [eq]; infer_instance
  have hf := Etale.of_comp f j
  let : Algebra.Etale A D := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hf)
  let : IsDomain A := Localization.Away.isDomain hs
  exact ⟨s,hs,f,finiteFreeSpec A D,hf,eq⟩

theorem ontoSpec {A D : Type u} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    (f : Spec (.of D) ⟶ Spec (.of A)) [IsFinite f] [Etale f] : Surjective f := by
  have hc : IsClopen (Set.range f) :=
    ⟨f.isClosedMap.isClosed_range, f.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp ((isClopen_iff.mp hc).resolve_left (Set.range_nonempty f).ne_empty)⟩

theorem principalIso {A : CommRingCat.{u}} (s : A) :
    ∃ e : ((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv s)).toScheme ≅
      Spec (.of (Localization.Away s)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s))) =
        ((Spec A).basicOpen ((Scheme.ΓSpecIso A).inv s)).ι := by
  rw [basicOpen_eq_of_affine]
  exact ⟨basicOpenIsoSpecAway s, basicOpenIsoSpecAway_hom_SpecMap s⟩

omit [GrpObj G] [IsIntegral G.left] [IsAlgClosed k] [Smooth G.hom] [IsProper G.hom] in
theorem chartFromSpec {S : Type u} [CommRing S] [IsDomain S]
    [Algebra (MvPolynomial (Fin r) k) S]
    (i : Spec (.of S) ⟶ G.left) [IsOpenImmersion i]
    (he : Etale (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) k) S))))
    (hi : Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) k) S)) ≫
      (space k r).hom = i ≫ G.hom) : Nonempty (Chart G r) := by
  let R := MvPolynomial (Fin r) k
  let : Algebra.Etale R S := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp he)
  obtain ⟨s,hs,f,hf,het,eq⟩ := shrinkSpec R S he
  let A := Localization.Away s
  let D := Localization.Away (algebraMap R S s)
  let : IsDomain A := Localization.Away.isDomain hs
  have inj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  let : IsDomain D := Localization.Away.isDomain ((map_ne_zero_iff _ inj).mpr hs)
  let := hf.1
  let := ontoSpec f
  let a := (Scheme.ΓSpecIso (.of R)).inv s
  let U := (space k r).left.basicOpen a
  obtain ⟨e,eh⟩ := principalIso (A := .of R) s
  let b := Limits.pullback.fst f e.hom
  let q := Limits.pullback.snd f e.hom
  let l := Spec.map (CommRingCat.ofHom (algebraMap S D))
  let j := b ≫ l ≫ i
  have hq : q ≫ U.ι ≫ (space k r).hom = j ≫ G.hom := by
    change q ≫ ((Spec (.of R)).basicOpen a).ι ≫ _ = _
    rw [← eh, Category.assoc e.hom, ← Category.assoc q, show q ≫ e.hom = b ≫ f from Limits.pullback.condition.symm,
      Category.assoc, ← Category.assoc f, eq, Category.assoc, hi]
    simp [j,l,D]
  let W : SchemeOverRing k := Over.mk (j ≫ G.hom)
  let : IsAffine (Limits.pullback f e.hom) := IsAffine.of_isIso b
  let : Nonempty ↥(Limits.pullback f e.hom) := b.surjective.nonempty
  exact ⟨⟨a,W,Over.homMk j rfl, inferInstanceAs (IsOpenImmersion j),
    inferInstanceAs (IsAffine (Limits.pullback f e.hom)),
    inferInstanceAs (Nonempty ↥(Limits.pullback f e.hom)),
    Over.homMk q hq, FiniteNorm.finiteFree_snd _ _ hf,
    inferInstanceAs (Etale q), inferInstanceAs (Surjective q)⟩⟩

theorem chart (hd : schemeDimension G.left = r) : Nonempty (Chart G r) := by
  obtain ⟨U,hx,hU,e,he,eq⟩ := SchemeFoundations.ProperIntersectionTorCycle.etaleCharts
    G.hom r hd (genericPoint G.left)
  let : IsAffine U.toScheme := hU
  let : Nonempty U.toScheme := ⟨⟨_,hx⟩⟩
  let S := Γ(U.toScheme,⊤)
  let b := U.toScheme.isoSpec.inv
  let i := b ≫ U.ι
  let : Nonempty (Spec S) := ⟨U.toScheme.isoSpec.hom (Classical.arbitrary U.toScheme)⟩
  let : IsDomain S := (affine_isIntegral_iff S).mp (isIntegral_of_isOpenImmersion i)
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (b ≫ e)
  let : Algebra (MvPolynomial (Fin r) k) S := φ.hom.toAlgebra
  apply chartFromSpec (S := S) (r := r) (G := G) i
  · change Etale (Spec.map φ)
    rw [hφ]
    infer_instance
  · change Spec.map φ ≫ _ = _
    rw [hφ, Category.assoc]
    exact (congrArg (b ≫ ·) eq).trans (Category.assoc b U.ι G.hom).symm

theorem family : Specs.GeoVolumeTwo.GroupBoundary.family.{u} := by
  intro k _ _ G _ _ _ _ r _ hd
  let hG := integral G
  obtain ⟨C⟩ := chart hd
  obtain ⟨B,hp,h,N,hv,hc⟩ := familyOfChart C
  exact ⟨hG,B,C,hp,h,N,hv,hc⟩

end GeoVolumeTwo.GroupBoundary
