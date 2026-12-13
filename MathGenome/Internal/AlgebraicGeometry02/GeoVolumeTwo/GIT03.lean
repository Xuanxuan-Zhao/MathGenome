import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitProj
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitOrbits
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GIT03

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open LinearAlgebraicGroups Topology Set
open GeoVolumeTwo.GIT GeoVolumeTwo.GitOrbits
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u
noncomputable section
namespace GeoVolumeTwo.GIT03
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

variable {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [IsAlgClosed K]
  {G : Grp (SchemeOver k)} {X Y : SchemeOver k} [ModObj G.X X]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
local notation "T" => (Over.mk (fieldSpecMap k K) : SchemeOver k)

omit [IsAlgClosed k] in
lemma dimGroup (hg : smoothAffineGroup G) :
    ∃ n : ℕ, schemeDimension G.X.left = n := by
  obtain ⟨_,_,_,_⟩ := hg
  let D : SchemeOver k := Over.mk (𝟙 (Spec (.of k)))
  have hn : Nonempty G.X.left := ⟨(1 : D ⟶ G.X).left (IsLocalRing.closedPoint k)⟩
  obtain ⟨C,hC,_⟩ := Dimension.dimensionMaxComponent G.X.hom hn
  haveI := Dimension.componentIntegral G.X.left C
  haveI := (Dimension.componentStructure G.X.left C).1
  obtain ⟨n,hn,_⟩ := Dimension.integralDimension k _
    ((Specs.SchemeComponentDimensions.componentIdeal G.X.left C).subschemeι ≫ G.X.hom)
  exact ⟨n,hC.trans hn⟩

lemma dimTest {a b : WithBot ℕ∞} {n : ℕ} (h : a + b = n) :
    a ≤ n ∧ (b ≤ 0 ↔ a = n) := by
  cases a with
  | bot => simp at h
  | coe a =>
    cases b with
    | bot => simp at h
    | coe b =>
      induction a using ENat.recTopCoe with
      | top => simp at h; exact (ENat.natCast_ne_top n (WithBot.coe_injective h.symm)).elim
      | coe a =>
        induction b using ENat.recTopCoe with
        | top => simp at h; exact (ENat.natCast_ne_top n (WithBot.coe_injective h.symm)).elim
        | coe b =>
          norm_cast at h ⊢
          omega

lemma dimOrbit (hg : smoothAffineGroup G) (x : T ⟶ X) :
    topologicalKrullDim (orbit G.X x) ≤ schemeDimension G.X.left ∧
    (schemeDimension (stabilizer G.X x).left ≤ 0 ↔
      topologicalKrullDim (orbit G.X x) = schemeDimension G.X.left) := by
  obtain ⟨n,hn⟩ := dimGroup hg
  rw [hn]
  exact dimTest ((orbitDimension G X hg inferInstance inferInstance x).trans hn)

omit [IsAlgClosed k] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] in
lemma shiftSub {D : SchemeOver k} (g : D ⟶ G.X) (x : D ⟶ X) :
    orbit G.X (g • x) ⊆ orbit G.X x := by
  let r := lift (fst D G.X) (snd D G.X * (fst D G.X ≫ g))
  have he : r ≫ orb G.X x = orb G.X (g • x) := by
    simp [r,orb,comp_lift,ModObj.comp_smul,mul_smul]
  change range (orb G.X (g • x)).left ⊆ range (orb G.X x).left
  rw [← he,Over.comp_left,Scheme.Hom.comp_base,TopCat.coe_comp]
  exact range_comp_subset_range _ _

omit [IsAlgClosed k] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] in
lemma shift {D : SchemeOver k} (g : D ⟶ G.X) (x : D ⟶ X) :
    orbit G.X (g • x) = orbit G.X x :=
  Subset.antisymm (shiftSub g x) (by simpa using shiftSub g⁻¹ (g • x))

lemma invBad (hg : smoothAffineGroup G) (Z : Set X.left) (hz : IsClosed Z)
    (test : ∀ (x : FieldPoint X k) (t : (Spec (.of k)).carrier),
      x.left t ∈ Z ↔ 0 < schemeDimension (stabilizer G.X x).left) :
    invariantSet G.X Z := by
  haveI := hg.2.2.1
  let D : SchemeOver k := Over.mk (fieldSpecMap k k)
  let W := G.X ⊗ X
  haveI : LocallyOfFiniteType W.hom := by
    rw [← Over.w (fst G.X X)]
    rw [Over.fst_left]
    infer_instance
  haveI := LocallyOfFiniteType.jacobsonSpace W.hom
  have aux (U : Set W.left) (hu : IsClosed U) : closure (U ∩ closedPoints W.left) = U :=
    (JacobsonSpace.closure_inter_closedPoints_eq_closure hu.isLocallyClosed).trans hu.closure_eq
  unfold invariantSet
  rw [← aux _ (hz.preimage (leftMap G.X X).left.continuous),
      ← aux _ (hz.preimage (snd G.X X).left.continuous)]
  congr 1
  ext w
  by_cases hc : w ∈ closedPoints W.left
  · let q : D ⟶ W := Over.homMk (pointOfClosedPoint W.hom w hc) (by
      rw [pointOfClosedPoint_comp]
      simp [D,fieldSpecMap])
    let t := IsLocalRing.closedPoint k
    have eq : q.left t = w := pointOfClosedPoint_apply W.hom w hc t
    simp only [mem_inter_iff,hc,and_true,mem_preimage]
    rw [← eq,← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,← Over.comp_left,← Over.comp_left]
    have e : q ≫ leftMap G.X X = (q ≫ fst G.X X) • (q ≫ snd G.X X) := by
      change _ = lift _ _ ≫ _
      rw [lift_comp_fst_snd]
    rw [e,test,test,← not_le,← not_le,(dimOrbit hg _).2,(dimOrbit hg _).2,shift]
  · simp [hc]

variable [LocallyOfFiniteType Y.hom] {p : X ⟶ Y}

omit [IsAlgClosed k] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] in
lemma fiberClosure (hi : invariantMap G.X p) (x : T ⟶ X) (t : (T).left)
    (w : (T ⊗ X).left) (hw : w ∈ closure (orbit G.X x)) :
    (lift (fst T X) (snd T X ≫ p)).left w = (lift (𝟙 T) (x ≫ p)).left t := by
  let f := lift (fst T X) (snd T X ≫ p)
  let y := lift (𝟙 T) (x ≫ p)
  haveI : LocallyOfFiniteType (fst T Y).left := by rw [Over.fst_left]; infer_instance
  have hy : y.left ≫ (fst T Y).left = 𝟙 _ := by
    rw [← Over.comp_left, show y ≫ fst T Y = _ from lift_fst _ _,Over.id_left]
  have hc : IsClosed {y.left t} := by
    rw [show t = IsLocalRing.closedPoint K from Subsingleton.elim (α := PrimeSpectrum K) _ _]
    exact (pointEquivClosedPoint (fst T Y).left ⟨y.left,hy⟩).property
  have eq : orb G.X x ≫ f = fst T G.X ≫ y := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [f,y,orb]
    · change GitProj.Fibers.orbitMap G x ≫ _ ≫ _ = _ ≫ _ ≫ _
      rw [show f ≫ snd T Y = _ from lift_snd _ _, show y ≫ snd T Y = _ from lift_snd _ _,
        GitProj.Fibers.orbitMap,lift_snd_assoc,Category.assoc,
        show leftMap G.X X ≫ p = _ from hi,lift_snd_assoc,Category.assoc]
  suffices orbit G.X x ⊆ f.left ⁻¹' {y.left t} from closure_minimal this (hc.preimage f.left.continuous) hw
  rintro _ ⟨z,rfl⟩
  change f.left ((orb G.X x).left z) = _
  rw [← Scheme.Hom.comp_apply,← Over.comp_left,eq,Over.comp_left,Scheme.Hom.comp_apply]
  exact congrArg y.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)

lemma boundary (hg : smoothAffineGroup G) (hi : invariantMap G.X p) (x : T ⟶ X)
    (hx : ¬ IsClosed (orbit G.X x)) :
    ∃ z : T ⟶ X, z ≫ p = x ≫ p ∧
      topologicalKrullDim (orbit G.X z) < topologicalKrullDim (orbit G.X x) := by
  haveI : LocallyOfFiniteType (fst T X).left := by rw [Over.fst_left]; infer_instance
  haveI : LocallyOfFiniteType (fst T Y).left := by rw [Over.fst_left]; infer_instance
  haveI := LocallyOfFiniteType.jacobsonSpace (Y := Spec (.of K)) (fst T X).left
  have hn : (closure (orbit G.X x) \ orbit G.X x).Nonempty := by
    by_contra h
    exact hx (isClosed_of_closure_subset (fun a ha => by by_contra hb; exact h ⟨a,ha,hb⟩))
  have hc : IsClosed (closure (orbit G.X x) \ orbit G.X x) :=
    by simpa [coborder] using (locallyClosed G X hg inferInstance inferInstance x).isOpen_coborder.isClosed_compl
  obtain ⟨w,hw,hwc⟩ := nonempty_inter_closedPoints hn hc.isLocallyClosed
  let t := IsLocalRing.closedPoint K
  obtain ⟨z,rfl⟩ := rationalLift w hwc t
  refine ⟨z,?_,boundaryDimension G X hg inferInstance inferInstance x z t hw⟩
  have he := fiberClosure hi x t _ hw.1
  rw [← Scheme.Hom.comp_apply,← Over.comp_left,comp_lift,lift_fst,lift_snd_assoc] at he
  have h : lift (𝟙 T) (z ≫ p) = lift (𝟙 T) (x ≫ p) := by
    apply Over.OverMorphism.ext
    apply ext_of_apply_closedPoint_eq (fst T Y).left _ _ he
    all_goals rw [← Over.comp_left,lift_fst,Over.id_left]; rfl
  simpa using congrArg (· ≫ snd T Y) h


/-- Descend in orbit dimension inside a fixed geometric fiber. A closed orbit
of maximal dimension rules out even the first strict decrease. -/
lemma fullFiber (hg : smoothAffineGroup G) (hu : GitProj.universal G p)
    (x : T ⟶ X) (hc : IsClosed (orbit G.X x))
    (hd : schemeDimension (stabilizer G.X x).left ≤ 0)
    (z : T ⟶ X) (he : z ≫ p = x ≫ p) : orbit G.X z = orbit G.X x := by
  have hi := hu.1.1.choose
  suffices aux : ∀ w : T ⟶ X, w ≫ p = x ≫ p → orbit G.X w = orbit G.X x from aux z he
  intro w
  induction w using (InvImage.wf (fun w : T ⟶ X => topologicalKrullDim (orbit G.X w)) wellFounded_lt).induction
  rename_i w ih
  intro hw
  by_cases h : IsClosed (orbit G.X w)
  · exact (hu.2.2 K (x ≫ p)).unique ⟨h,w,hw,rfl⟩ ⟨hc,x,rfl,rfl⟩
  obtain ⟨v,hv,lt⟩ := boundary hg hi w h
  rw [ih v lt (hv.trans hw), (dimOrbit hg x).2.mp hd] at lt
  exact (lt.not_ge (dimOrbit hg w).1).elim

/- Lift a point of the bad image over the given field by taking a closed
point of the pullback of the bad locus to the geometric fiber. -/
open CategoryTheory.Limits in
omit [IsAlgClosed k] [QuasiCompact X.hom] [LocallyOfFiniteType Y.hom] in
lemma badLift (Z : Set X.left) (hz : IsClosed Z) (x : T ⟶ X) (t : (T).left)
    (h : p.left (x.left t) ∈ p.left '' Z) :
    ∃ z : T ⟶ X, z ≫ p = x ≫ p ∧ z.left t ∈ Z := by
  obtain ⟨v,hv,he⟩ := h
  let y := (x ≫ p).left
  let a := pullback.fst p.left y
  let b := pullback.snd p.left y
  haveI : LocallyOfFiniteType (p.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  haveI := locallyOfFiniteType_of_comp p.left Y.hom
  haveI : LocallyOfFiniteType b := by unfold b; infer_instance
  haveI := LocallyOfFiniteType.jacobsonSpace (Y := Spec (.of K)) b
  obtain ⟨w,hw,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := p.left) (g := y) v t he
  obtain ⟨r,hr,hrc⟩ := nonempty_inter_closedPoints
    (show (a ⁻¹' Z).Nonempty from ⟨w,by change a w ∈ Z; rw [show a w = v from hw]; exact hv⟩)
    (hz.preimage a.continuous).isLocallyClosed
  let q := pointOfClosedPoint (K := K) b r hrc
  have eq : (q ≫ a) ≫ p.left = y := by
    rw [Category.assoc,show a ≫ p.left = b ≫ y from pullback.condition,← Category.assoc,
      show q ≫ b = 𝟙 _ from pointOfClosedPoint_comp b r hrc,Category.id_comp]
  have eq' : (q ≫ a) ≫ X.hom = (T).hom := by
    rw [← Over.w p,← Category.assoc,eq]
    exact Over.w (x ≫ p)
  refine ⟨Over.homMk (q ≫ a) eq',Over.OverMorphism.ext eq,?_⟩
  change a (q t) ∈ Z
  rw [show q t = r from pointOfClosedPoint_apply b r hrc t]
  exact hr

lemma stableIff (hg : smoothAffineGroup G) (hu : GitProj.universal G p)
    (Z : Set X.left) (hz : IsClosed Z)
    (test : ∀ (x : T ⟶ X) (t : (T).left),
      x.left t ∈ Z ↔ 0 < schemeDimension (stabilizer G.X x).left)
    (x : T ⟶ X) (t : (T).left) :
    p.left (x.left t) ∉ p.left '' Z ↔
      schemeDimension (stabilizer G.X x).left ≤ 0 ∧ IsClosed (orbit G.X x) := by
  constructor
  · intro h
    have small (w : T ⟶ X) (hw : w ≫ p = x ≫ p) :
        schemeDimension (stabilizer G.X w).left ≤ 0 := by
      rw [← not_lt,← test w t]
      intro hw'
      exact h ⟨_,hw',congrArg (fun l : T ⟶ Y => l.left t) hw⟩
    refine ⟨small x rfl,?_⟩
    by_contra hn
    obtain ⟨w,hw,lt⟩ := boundary hg hu.1.1.choose x hn
    rw [(dimOrbit hg w).2.mp (small w hw)] at lt
    exact lt.not_ge (dimOrbit hg x).1
  · rintro ⟨hd,hc⟩ h
    obtain ⟨w,hw,hz'⟩ := badLift Z hz x t h
    have e := fullFiber hg hu x hc hd w hw
    exact ((test w t).mp hz').not_ge ((dimOrbit hg w).2.mpr (by rw [e,(dimOrbit hg x).2.mp hd]))

open GitProj GitClosed
open private targetCover from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GitProj

omit [IsAlgClosed k] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] in
lemma closedOnChart (hi : invariantMap G.X p) (x : T ⟶ X) (t : (T).left)
    (U : Y.left.Opens) (hx : x.left t ∈ p.left ⁻¹ᵁ U)
    (hc : closure (orbit G.X x) ∩
      ((snd T X).left ⁻¹' (p.left ⁻¹ᵁ U : Set X.left)) ⊆ orbit G.X x) :
    IsClosed (orbit G.X x) := by
  apply isClosed_of_closure_subset
  intro w hw
  apply hc
  refine ⟨hw,?_⟩
  have he := congrArg (snd T Y).left (fiberClosure hi x t w hw)
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,← Over.comp_left,← Over.comp_left,
    lift_snd,lift_snd] at he
  change (snd T X ≫ p).left w ∈ U
  rw [he]
  exact hx

theorem projectiveStable : Specs.GeoVolumeTwo.GIT03.projectiveStable.{u} := by
  intro k _ _ H _ R _ _ _ ρ A _ h red G e hg
  obtain ⟨grad⟩ := grading ρ A h
  obtain ⟨p,hp⟩ := glue ρ A h
  obtain ⟨m,ha,hu⟩ := GitProj.quotient ρ A h red G e p hp
  refine ⟨grad,p,m,hp,ha,hu,?_⟩
  haveI : LocallyOfFiniteType (target ρ A h).hom := by
    let := (invScalar ρ A h).toAlgebra
    let : IsScalarTower k (gr ρ A 0) (B ρ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have := (GIT01.reynoldsHilbert red).1.1 ρ
    have ft : Algebra.FiniteType (gr ρ A 0) (B ρ) :=
      Algebra.FiniteType.of_restrictScalars_finiteType k _ _
    haveI := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (invScalar ρ A h))
      (GitProj.projective ρ A h red).1
    unfold target
    dsimp only [Over.mk_hom]
    infer_instance
  let := (scalar ρ A h).toAlgebra
  have : IsScalarTower k (A 0) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (A 0) R := Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  haveI := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (scalar ρ A h))
    (by intro x; obtain ⟨a,ha'⟩ := h.constants _ x.property; exact ⟨a,Subtype.ext ha'⟩)
  haveI := ftNoeth (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (scalar ρ A h)))
  haveI : LocallyOfFiniteType (source ρ A h).hom := by
    unfold source
    dsimp only [Over.mk_hom]
    infer_instance
  haveI : QuasiCompact (source ρ A h).hom := by
    unfold source
    dsimp only [Over.mk_hom]
    infer_instance
  obtain ⟨Z,hz,test⟩ := stabilizerLocus G (source ρ A h) hg inferInstance inferInstance
  have hs := invBad hg Z hz (fun x t => test x t)
  let V : (target ρ A h).left.Opens :=
    ⟨(p.left '' Z)ᶜ,(hu.1.2.2.2.1 Z hz hs).isOpen_compl⟩
  refine ⟨Z,V,hz,hs,rfl,?_⟩
  intro K _ _ _ x t D O
  have iff' := stableIff hg hu Z hz (fun z s => test z s) x t
  refine ⟨test x t,?_,fun hmem => fullFiber hg hu x (iff'.mp hmem).2 (iff'.mp hmem).1⟩
  refine iff'.trans ⟨?_,?_⟩
  · rintro ⟨hd,hc⟩
    obtain ⟨i,hi⟩ := targetCover ρ A (p.left (x.left t))
    refine ⟨hd,i.1.val,i.1.property,i.2.val,i.2.property,?_,?_⟩
    · rw [← (hp _ i.1.property _ i.2.property).1]
      exact hi
    · exact fun w hw => hc.closure_eq.subset hw.1
  · rintro ⟨hd,d,hpos,f,hf,hx,hc⟩
    refine ⟨hd,closedOnChart hu.1.1.choose x t (Proj.basicOpen (gr ρ A) f) ?_ ?_⟩
    · rw [(hp d hpos f hf).1]
      exact hx
    · rw [(hp d hpos f hf).1]
      exact hc

end GeoVolumeTwo.GIT03
