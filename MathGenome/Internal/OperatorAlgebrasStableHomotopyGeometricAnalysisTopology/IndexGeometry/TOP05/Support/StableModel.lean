import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StableModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableTests
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableCones

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open HomotopicalAlgebra
open scoped unitInterval
namespace IndexGeometry.TOP05.StableModel
open LevelSpec OrthogonalSpec IndexGeometry.TOP05.Sequential StableModelSpec
universe u
variable {D : Type (u+1)} [Category.{u} D] {E : Levels D} {U : D ⥤ Seq.{u}}

theorem stableTwo (U : D ⥤ Seq.{u}) : (stable U).HasTwoOutOfThreeProperty := by
  refine { comp_mem := ?_, of_postcomp := ?_, of_precomp := ?_ }
  · intro X Y Z f g hf hg j
    let P := U ⋙ stableGroupFunctor j
    have : IsIso (P.map f) := hf j
    have : IsIso (P.map g) := hg j
    change IsIso (P.map (f ≫ g))
    rw [P.map_comp]
    infer_instance
  · intro X Y Z f g hg h j
    let P := U ⋙ stableGroupFunctor j
    have : IsIso (P.map g) := hg j
    change IsIso (P.map f)
    rw [← isIso_comp_right_iff _ (P.map g), ← P.map_comp]
    exact h j
  · intro X Y Z f g hf h j
    let P := U ⋙ stableGroupFunctor j
    have : IsIso (P.map f) := hf j
    change IsIso (P.map g)
    rw [← isIso_comp_left_iff (P.map f), ← P.map_comp]
    exact h j

theorem stableRetracts (U : D ⥤ Seq.{u}) : (stable U).IsStableUnderRetracts := by
  constructor
  intro A B X Y f g h hg j
  let P := (isomorphisms _).inverseImage (U ⋙ stableGroupFunctor j)
  exact of_retract (P := P) h (hg j)

theorem factors (J : MorphismProperty D) [HasSmallObjectArgument.{u} J] :
    HasFunctorialFactorization (cells J) J.rlp := by
  obtain ⟨κ,hκ,oκ,hI⟩ := HasSmallObjectArgument.exists_cardinal.{u} («I» := J)
  let F := SmallObject.functorialFactorizationData J κ
  refine ⟨⟨⟨F.Z,F.i,F.p,F.fac,?_,F.hp⟩⟩⟩
  intro f
  exact transfiniteCompositionsOfShape_le_transfiniteCompositions _ κ.ord.ToType _
    (SmallObject.transfiniteCompositionsOfShape_ιObj J κ f.hom)

theorem levelFib (G : Generators E U) : (arrows G).rlp ≤ fib E := by
  rw [← LevelModel.cylinderRight G.levelJ]
  exact antitone_rlp le_sup_left

/-- MMSS 9.9. The stable acyclic right class is determined by 9.8 and
the lifting of level acyclic fibrations against the cells. -/
theorem recognize {J : MorphismProperty D}
    (fac : HasFunctorialFactorization (cells J) J.rlp)
    (cell : cells J ≤ cof E ⊓ stable U)
    (detect : J.rlp ⊓ stable U ≤ fib E ⊓ weak E) :
    J.rlp.llp = cof E ⊓ stable U := by
  have := stableTwo U
  have := stableRetracts U
  have incl : cells J ≤ J.rlp.llp :=
    transfiniteCompositions_pushouts_coproducts_le_llp_rlp _
  apply le_antisymm
  · intro A B i hi
    let F := fac.nonempty_functorialFactorizationData.some.factorizationData i
    have : HasLiftingProperty i F.p := hi _ F.hp
    have h := RetractArrow.ofLeftLiftingProperty F.fac
    exact ⟨of_retract (P := (fib E ⊓ weak E).llp) h (cell _ F.hi).1,
      of_retract h (cell _ F.hi).2⟩
  · intro A B i hi
    let F := fac.nonempty_functorialFactorizationData.some.factorizationData i
    have hp := (stable U).of_precomp F.i F.p (cell _ F.hi).2 (F.fac.symm ▸ hi.2)
    have : HasLiftingProperty i F.p := hi.1 _ (detect _ ⟨F.hp,hp⟩)
    exact of_retract (RetractArrow.ofLeftLiftingProperty F.fac) (incl _ F.hi)

theorem assemble {C : Type (u+1)} [Category.{u+1} C] (L : D ⥤ C)
    [L.IsLocalization (stable U)] (lev : level E) (w : weak E ≤ stable U)
    (G : Generators E U) (st : ∀ n, stable U (G.lambda n).map)
    (cell : cells (arrows G) ≤ cof E ⊓ stable U)
    (fac : HasFunctorialFactorization (cells (arrows G)) (arrows G).rlp)
    (detect : (arrows G).rlp ⊓ stable U ≤ fib E ⊓ weak E)
    (pr : proper E U (arrows G).rlp)
    (omega : ∀ (T : D), IsTerminal T → ∀ (X : D) (f : X ⟶ T),
      (arrows G).rlp f ↔ isOmegaSpectrum (U.obj X))
    (top : ∃ H : Mapping E, enriched H ∧ StableModelSpec.mappingAxiom E U (arrows G).rlp H) :
    result E U L := by
  let J := arrows G
  have eq := recognize fac cell detect
  refine ⟨G,st,cell,fac,eq,pr,omega,top,?_⟩
  obtain ⟨lim,col,_,⟨I₀,_,gen,_,_⟩,_⟩ := lev
  let _ : CategoryWithFibrations D := ⟨J.rlp⟩
  let _ : CategoryWithCofibrations D := ⟨cof E⟩
  let _ : CategoryWithWeakEquivalences D := ⟨stable U⟩
  have right : J.rlp ⊓ stable U = fib E ⊓ weak E := by
    refine le_antisymm detect ?_
    intro X Y p hp
    refine ⟨?_,w _ hp.2⟩
    rw [← rlp_llp_rlp J, show J.rlp.llp = _ from eq]
    exact fun _ _ i hi => hi.1 _ hp
  have a : IsWeakFactorizationSystem (cof E) (J.rlp ⊓ stable U) := by
    rw [right]
    exact LevelModel.weakSystem gen
  have b : IsWeakFactorizationSystem (cof E ⊓ stable U) J.rlp := by
    rw [← eq]
    have : HasFunctorialFactorization J.rlp.llp J.rlp :=
      ⟨⟨fac.nonempty_functorialFactorizationData.some.ofLE
        (transfiniteCompositions_pushouts_coproducts_le_llp_rlp J) le_rfl⟩⟩
    exact .mk' _ _ (fun i p hi hp => hi p hp)
  exact ⟨@ModelCategory.mk' D _ _ _ _ _ _ (stableTwo U) a b,rfl,rfl,rfl,
    inferInstanceAs (L.IsLocalization (stable U))⟩


section
open LevelModel
variable {A B X Y : D} {K : Type} [TopologicalSpace K] {t : Test}

theorem tagged (P : Parameter E A K) (f : P.obj ⟶ X) :
    family E (fun k => P.tag k ≫ f) := by
  intro n
  apply ((E.map f n).hom.continuous.comp (P.cont n)).congr
  intro z
  rw [E.comp]
  rfl

theorem tagExt (P : Parameter E A K) {f g : P.obj ⟶ X}
    (h : ∀ k, P.tag k ≫ f = P.tag k ≫ g) : f = g :=
  (P.universal X (fun k => P.tag k ≫ g) (tagged P g)).unique h (fun _ => rfl)

/-- The pushout product adjunction, in the compact parameter formulation
used for the level model structure. -/
theorem boxLift {i : A ⟶ B} (Q : Box E i t) (p : X ⟶ Y) :
    HasLiftingProperty Q.arrow p ↔ paramLift E i p t := by
  constructor
  · intro hp a b d ha hb hd e u v
    obtain ⟨f,hf,_⟩ := Q.b.universal X a ha
    obtain ⟨g,hg,_⟩ := Q.c.universal X b hb
    obtain ⟨k,hk,_⟩ := Q.d.universal Y d hd
    have w : Q.ab ≫ f = Q.ac ≫ g := by
      apply tagExt Q.a
      intro x
      rw [← Category.assoc, Q.hab, Category.assoc, hf, ← Category.assoc (Q.a.tag x),
        Q.hac,hg,u]
    let j := Q.square.desc f g w
    have jl : Q.l ≫ j = f := Q.square.inl_desc _ _ _
    have jr : Q.r ≫ j = g := Q.square.inr_desc _ _ _
    have sq : CommSq j Q.arrow p k := by
      constructor
      apply Q.square.hom_ext
      · rw [← Category.assoc, jl, ← Category.assoc, Q.left]
        apply tagExt Q.b
        intro x
        rw [← Category.assoc,hf,← Category.assoc,Q.hbd,hk,v]
      · rw [← Category.assoc, jr, ← Category.assoc, Q.right]
        apply tagExt Q.c
        intro x
        rw [← Category.assoc,hg,← Category.assoc,Q.hcd,Category.assoc,hk,e]
    refine ⟨_,tagged Q.d sq.lift,?_,?_,?_⟩
    · intro x
      rw [← Q.hbd, ← Q.left, Category.assoc, Category.assoc, sq.fac_left, jl, hf]
    · intro x
      rw [← Category.assoc, ← Q.hcd, ← Q.right, Category.assoc, Category.assoc,
        sq.fac_left, jr, hg]
    · intro x
      rw [Category.assoc,sq.fac_right,hk]
  · intro h
    refine ⟨fun {f g} sq => ?_⟩
    obtain ⟨l,hl,ha,hb,hd⟩ := h _ _ _ (tagged Q.b (Q.l ≫ f))
      (tagged Q.c (Q.r ≫ f)) (tagged Q.d g)
      (by intro x; rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc Q.r,
          Q.right, ← Category.assoc, Q.hcd, Category.assoc])
      (by intro x; rw [← Category.assoc, ← Q.hab, Category.assoc,
          ← Category.assoc Q.ab, Q.square.w, Category.assoc, ← Category.assoc, Q.hac])
      (by intro x; rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc Q.l,
          Q.left, ← Category.assoc, Q.hbd])
    obtain ⟨k,hk,_⟩ := Q.d.universal X l hl
    refine ⟨⟨⟨k,?_,?_⟩⟩⟩
    · apply Q.square.hom_ext
      · rw [← Category.assoc,Q.left]
        apply tagExt Q.b
        intro x
        rw [← Category.assoc,Q.hbd,hk,ha]
      · rw [← Category.assoc,Q.right]
        apply tagExt Q.c
        intro x
        rw [← Category.assoc,Q.hcd,Category.assoc,hk,hb]
    · apply tagExt Q.d
      intro x
      rw [← Category.assoc,hk,hd]

theorem rightIff (G : Generators E U) (p : X ⟶ Y) :
    (arrows G).rlp p ↔ fib E p ∧ ∀ n m, paramLift E (G.cylinder n).inc p (bd m) := by
  constructor
  · intro hp
    exact ⟨levelFib G p hp,fun n m => (boxLift (G.box n m) p).mp (hp _ (.inr ⟨(n,m)⟩))⟩
  · rintro ⟨hp,h⟩ _ _ i (hi|⟨⟨n,m⟩⟩)
    · rw [← cylinderRight G.levelJ] at hp
      exact hp i hi
    · exact (boxLift (G.box n m) p).mpr (h n m)
end

open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open LevelModel

theorem plusCG (K : TopCat.{0}) [FirstCountableTopology K] [T2Space K] :
    IsCGWH (plusLift.{u} K) := by
  change UCompactlyGeneratedSpace.{u} (ULift.{u} K ⊕ (PUnit : Type u)) ∧
    WeakHausdorff.{u} (ULift.{u} K ⊕ (PUnit : Type u))
  let : FirstCountableTopology (ULift.{u} K) := Homeomorph.ulift.isEmbedding.firstCountableTopology
  exact ⟨inferInstance,weakHausdorff_of_t2⟩

abbrev zeroSphere := plusLift.{u} (TopCat.of Unit)
def north : zeroSphere.{u} := Sum.inl (ULift.up ())

theorem pointBij (Z : BasedSpace.{u}) :
    Function.Bijective (fun f : BasedMap zeroSphere Z => f north) := by
  have h : Function.Bijective (fun f : C(Unit,Z) => f ()) := by
    constructor
    · exact fun f g h => ContinuousMap.ext fun | () => h
    · exact fun z => ⟨ContinuousMap.const _ z,rfl⟩
  exact h.comp (plusUniversal (K := TopCat.of Unit) Z)

theorem loopBij (Z : BasedSpace.{u}) :
    Function.Bijective (fun f : BasedMap (suspension zeroSphere) Z => adjoint f north) := by
  constructor
  · intro f g h
    have eq : adjoint f = adjoint g := (pointBij _).1 h
    apply BasedMap.ext
    intro z
    induction z using Quot.inductionOn with
    | h p => exact congrArg (fun a : BasedMap zeroSphere (loops Z) =>
        asPath (a p.2) p.1) eq
  · intro z
    obtain ⟨a,ha⟩ := (pointBij (loops Z)).2 z
    let b : C(I × zeroSphere,Z) := ⟨fun p => asPath (a p.2) p.1,
      (continuous_induced_dom.comp (a.hom.continuous.comp continuous_snd)).eval continuous_fst⟩
    have e (p : I × zeroSphere) (hp : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = zeroSphere.point) :
        b p = Z.point := by
      change asPath (a p.2) p.1 = _
      rcases hp with h|h|h
      · rw [h]; exact (asPath _).source
      · rw [h]; exact (asPath _).target
      · rw [h,a.point_eq]; rfl
    exact ⟨suspDesc b e, (loop_ext (fun _ => rfl) : adjoint (suspDesc b e) north = a north).trans ha⟩

def underlying (U : D ⥤ Seq.{u}) : Levels D where
  obj X := (U.obj X).obj.stage
  map f := (U.map f).hom.level
  comp f g n := by rw [U.map_comp]; rfl
  ident X n := by rw [U.map_id]; rfl

theorem stabilizer (h : hasBasedFree (underlying U)) (n : ℕ) :
    Nonempty (Stabilizer U n) := by
  have hc : IsCGWH zeroSphere.{u} :=
    @plusCG.{u} (TopCat.of Unit) (inferInstanceAs (FirstCountableTopology Unit))
      (inferInstanceAs (T2Space Unit))
  obtain ⟨B,b,hb⟩ := h n ⟨_,hc⟩
  obtain ⟨A,a,ha⟩ := h (n+1) ⟨_,suspension_isCGWH _ hc⟩
  let pt (X : D) : (B ⟶ X) ≃ (U.obj X).obj.stage n :=
    Equiv.ofBijective _ ((pointBij _).comp (hb X))
  let lp (X : D) : (A ⟶ X) ≃ loops ((U.obj X).obj.stage (n+1)) :=
    Equiv.ofBijective _ ((loopBij _).comp (ha X))
  let k := (lp B).symm (adjoint ((U.obj B).obj.structureMap n) (b north))
  have nat {X Y : D} (f : A ⟶ X) (g : X ⟶ Y) (t : I) :
      asPath (lp Y (f ≫ g)) t = (U.map g).hom.level (n+1) (asPath (lp X f) t) := by
    change (U.map (f ≫ g)).hom.level (n+1) _ = _
    rw [U.map_comp]
    rfl
  refine ⟨⟨A,B,k,pt,lp,?_,nat,?_⟩⟩
  · intro X Y f g
    change (U.map (f ≫ g)).hom.level n (b north) = _
    rw [U.map_comp]
    rfl
  · intro X f
    apply loop_ext
    intro t
    rw [nat]
    unfold k
    rw [Equiv.apply_symm_apply]
    exact (U.map f).hom.commute n t (b north)

theorem parameter (lev : level E) (A : D) (K : TopCat.{0})
    [FirstCountableTopology K] [T2Space K] [CompactSpace K] :
    Nonempty (Parameter E A K) := by
  obtain ⟨H,hH,_⟩ := lev.2.2.2.2
  obtain ⟨B,a,ha⟩ := (hH.2 ⟨_,plusCG K⟩ A).1
  let tag : K → (A ⟶ B) := fun k => a (plusIn K k)
  refine ⟨⟨B,tag,(familyContinuous H tag).mp (a.hom.continuous.comp (plusIn K).continuous),?_⟩⟩
  intro X f hf
  obtain ⟨e,he⟩ := ha X
  let eval : (B ⟶ X) → C(K,H.space A X) :=
    fun g => (show BasedMap _ _ from e g).hom.comp (plusIn K)
  have bij : Function.Bijective eval :=
    (plusUniversal (K := K) (H.space A X)).comp e.bijective
  obtain ⟨g,hg⟩ := bij.2 ⟨f,(familyContinuous H f).mpr hf⟩
  refine ⟨g,fun k => (he g (plusIn K k)).symm.trans (DFunLike.congr_fun hg k),?_⟩
  intro l hl
  apply bij.1
  rw [hg]
  exact ContinuousMap.ext fun k => (he l (plusIn K k)).trans (hl k)

variable {A B : D}

theorem cylinderExists (lev : level E) (i : A ⟶ B) :
    Nonempty (StableModelSpec.Cylinder E i) := by
  have := lev.2.1
  obtain ⟨P⟩ := @parameter D _ E lev A (TopCat.of I)
    (inferInstanceAs (FirstCountableTopology I)) (inferInstanceAs (T2Space I))
    (inferInstanceAs (CompactSpace I))
  exact ⟨⟨P,_,_,_,IsPushout.of_hasPushout i (P.tag 0)⟩⟩

theorem parameterMap {K : Type} [TopologicalSpace K] (P : Parameter E A K)
    (Q : Parameter E B K) (i : A ⟶ B) :
    ∃ f : P.obj ⟶ Q.obj, ∀ k, P.tag k ≫ f = i ≫ Q.tag k := by
  apply ExistsUnique.exists
  apply P.universal
  intro n
  apply ((Q.cont n).comp (((E.map i n).hom.continuous.comp continuous_fst).prodMk
    continuous_snd)).congr
  intro z
  rw [E.comp]
  rfl

theorem parameterChange {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
    (P : Parameter E A K) (Q : Parameter E A L) (i : C(K,L)) :
    ∃ f : P.obj ⟶ Q.obj, ∀ k, P.tag k ≫ f = Q.tag (i k) := by
  apply ExistsUnique.exists
  apply P.universal
  intro n
  exact (Q.cont n).comp (continuous_fst.prodMk (i.continuous.comp continuous_snd))

theorem boxExists (lev : level E) (i : A ⟶ B) (m : ℕ) :
    Nonempty (Box E i (bd m)) := by
  have := lev.2.1
  let : CompactSpace (bd m).src := isCompact_iff_compactSpace.mp (closedBoundary m).isCompact
  let : T2Space (bd m).src := inferInstanceAs (T2Space (Cube.boundary (Fin m)))
  let : FirstCountableTopology (bd m).src :=
    inferInstanceAs (FirstCountableTopology (Cube.boundary (Fin m)))
  let : CompactSpace (bd m).tgt := inferInstanceAs (CompactSpace (Disk m))
  let : T2Space (bd m).tgt := inferInstanceAs (T2Space (Disk m))
  let : FirstCountableTopology (bd m).tgt := inferInstanceAs (FirstCountableTopology (Disk m))
  obtain ⟨a⟩ := parameter lev A (bd m).src
  obtain ⟨b⟩ := parameter lev B (bd m).src
  obtain ⟨c⟩ := parameter lev A (bd m).tgt
  obtain ⟨d⟩ := parameter lev B (bd m).tgt
  obtain ⟨ab,hab⟩ := parameterMap a b i
  obtain ⟨ac,hac⟩ := parameterChange a c (bd m).inc
  obtain ⟨bd',hbd⟩ := parameterChange b d (bd m).inc
  obtain ⟨cd,hcd⟩ := parameterMap c d i
  have w : ab ≫ bd' = ac ≫ cd := by
    apply tagExt a
    intro k
    rw [← Category.assoc,hab,Category.assoc,hbd,← Category.assoc (a.tag k),hac,hcd]
  have s := IsPushout.of_hasPushout ab ac
  exact ⟨⟨a,b,c,d,ab,ac,bd',cd,hab,hac,hbd,hcd,_,_,_,s,
    s.desc _ _ w,s.inl_desc _ _ _,s.inr_desc _ _ _⟩⟩

theorem generators (lev : level E) (h : hasBasedFree E) (hu : hasBasedFree (underlying U)) :
    Nonempty (Generators E U) := by
  let L := fun n => Classical.choice (stabilizer hu n)
  let C := fun n => Classical.choice (cylinderExists lev (L n).map)
  exact ⟨⟨cylinders h,L,C,fun n m => Classical.choice (boxExists lev (C n).inc m)⟩⟩

theorem seqGenerators : Nonempty (Generators seq.{u} (𝟭 _)) :=
  generators LevelModel.both.1 seqFree seqFree

theorem orthGenerators : Nonempty (Generators orth.{u} restriction) :=
  generators LevelModel.both.2 orthFree orthFree


section Cofibrations
variable {X Y : D}

theorem diskTest (c : Concrete E) {p : X ⟶ Y} (hp : (fib E ⊓ weak E) p) (m n : ℕ) :
    lifts (bd n) (E.map p m).hom := by
  have := (c.cg X m).1
  have := (c.cg Y m).1
  exact boundaryTest.mpr ⟨hp.1 m,hp.2 m⟩ n

theorem liftParam [HasPullbacks D] (c : Concrete E) (W : Powers E) (free : hasBasedFree E)
    {i : A ⟶ B} {p : X ⟶ Y} (hi : cof E i) (hp : (fib E ⊓ weak E) p) (n : ℕ) :
    paramLift E i p (bd n) := by
  let : CompactSpace (bd n).src := isCompact_iff_compactSpace.mp (closedBoundary n).isCompact
  let : T2Space (bd n).src := inferInstanceAs (T2Space (Cube.boundary (Fin n)))
  let : CompactSpace (bd n).tgt := inferInstanceAs (CompactSpace (Disk n))
  let : T2Space (bd n).tgt := inferInstanceAs (T2Space (Disk n))
  apply paramGenerated c W (boundaries free) i p _ (by rw [bdRight c.cg]; exact hi)
  intro m k
  let : FirstCountableTopology (bd k).src :=
    inferInstanceAs (FirstCountableTopology (Cube.boundary (Fin k)))
  let : FirstCountableTopology (bd k).tgt := inferInstanceAs (FirstCountableTopology (Disk k))
  exact freeParam c W _ p (boundaryBox k n (diskTest c hp m))

theorem pointLift {n} (L : Stabilizer U n) (c : Concrete (underlying U))
    {p : X ⟶ Y} (hp : (fib (underlying U) ⊓ weak (underlying U)) p)
    (g : L.B ⟶ Y) : ∃ f, f ≫ p = g := by
  obtain ⟨a,_,ha⟩ := diskTest c hp n 0
    (ContinuousMap.const _ ((U.obj X).obj.stage n).point)
    (ContinuousMap.const _ (L.point Y g)) (by
      apply ContinuousMap.ext
      intro z
      obtain ⟨i,_⟩ := z.property
      exact Fin.elim0 i)
  refine ⟨(L.point X).symm (a (fun _ => 0)),(L.point Y).injective ?_⟩
  erw [L.naturalPoint,Equiv.apply_symm_apply]
  exact DFunLike.congr_fun ha (fun _ => 0)

theorem loopCof [HasInitial D] {n} (L : Stabilizer U n) (c : Concrete (underlying U)) :
    cof (underlying U) (initial.to L.A) := by
  intro X Y p hp
  refine ⟨fun {f g} _ => ?_⟩
  let z := L.loop Y g
  let b : C(Disk 1,(U.obj Y).obj.stage (n+1)) :=
    ⟨fun x => asPath z (x 0),(asPath z).continuous.comp (continuous_apply 0)⟩
  obtain ⟨a,ha,hb⟩ := diskTest c hp (n+1) 1
    (ContinuousMap.const _ ((U.obj X).obj.stage (n+1)).point) b (by
      apply ContinuousMap.ext
      intro x
      refine ((U.map p).hom.level (n+1)).point_eq.trans ?_
      change _ = asPath z (x.val 0)
      obtain ⟨j,h⟩ := x.property
      rw [Subsingleton.elim (0 : Fin 1) j]
      rcases h with h|h
      · rw [h]; exact (asPath z).source.symm
      · rw [h]; exact (asPath z).target.symm)
  let v : Path ((U.obj X).obj.stage (n+1)).point ((U.obj X).obj.stage (n+1)).point :=
    ⟨⟨fun t => a (fun _ => t),a.continuous.comp (continuous_pi fun _ => continuous_id)⟩,
      DFunLike.congr_fun ha ⟨fun _ => 0,0,.inl rfl⟩,
      DFunLike.congr_fun ha ⟨fun _ => 1,0,.inr rfl⟩⟩
  refine ⟨⟨⟨(L.loop X).symm v,initial.hom_ext _ _,(L.loop Y).injective ?_⟩⟩⟩
  apply loop_ext
  intro t
  erw [L.naturalLoop,Equiv.apply_symm_apply]
  exact DFunLike.congr_fun hb (fun _ => t)

open private vertex vertexSurj from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LevelModel

theorem relativePath [HasInitial D] [HasPullbacks D] (c : Concrete E) (W : Powers E)
    (free : hasBasedFree E) (hi : cof E (initial.to A))
    {p : X ⟶ Y} (hp : (fib E ⊓ weak E) p) (a b : A ⟶ X)
    (d : I → (A ⟶ Y)) (hd : family E d) (ha : a ≫ p = d 0) (hb : b ≫ p = d 1) :
    ∃ l : I → (A ⟶ X), family E l ∧ l 0 = a ∧ l 1 = b ∧ ∀ t, l t ≫ p = d t := by
  classical
  let S := P202Specs.Topology.CubeBoundary 1
  let : Finite ↥S := Finite.of_surjective vertex vertexSurj
  let r : ↥S → (A ⟶ X) := fun z => if z.val 0 = 0 then a else b
  have hr : family E r := by
    intro n
    apply continuous_prod_of_discrete_right.mpr
    intro k
    exact (E.map (r k) n).hom.continuous
  let e : Disk 1 → (A ⟶ Y) := fun z => d (z 0)
  have he : family E e := fun n =>
    (hd n).comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
  obtain ⟨l,hl,h₁,_,h₂⟩ := liftParam c W free hi hp 1 r (fun _ => initial.to X) e
    hr (fun n => (E.map (initial.to X) n).hom.continuous.comp continuous_fst) he
    (fun _ => initial.hom_ext _ _) (fun _ => initial.hom_ext _ _) (by
      intro z
      obtain ⟨k,rfl⟩ := vertexSurj z
      cases k
      · exact (congrArg (· ≫ p) (ite_eq_left (rfl : (vertex false).val 0 = 0))).trans ha
      · exact (congrArg (· ≫ p) (ite_eq_right (show (vertex true).val 0 ≠ 0 from one_ne_zero))).trans hb)
  refine ⟨fun t => l (fun _ => t),fun n =>
    (hl n).comp (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)),?_,?_,
    fun t => h₂ (fun _ => t)⟩
  · exact (h₁ (vertex false)).trans (ite_eq_left rfl)
  · exact (h₁ (vertex true)).trans (ite_eq_right one_ne_zero)

theorem cylinderCof [HasInitial D] [HasPullbacks D] (c : Concrete (underlying U))
    (W : Powers (underlying U)) (free : hasBasedFree (underlying U))
    {n} (L : Stabilizer U n) (C : StableModelSpec.Cylinder (underlying U) L.map) :
    cof (underlying U) C.inc := by
  intro X Y p hp
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨b,hb⟩ := pointLift L c hp (C.leg ≫ g)
  obtain ⟨l,hl,h₀,h₁,hp'⟩ := relativePath c W free (loopCof L c) hp
    (L.map ≫ b) f _ (tagged C.interval (C.track ≫ g))
    (by rw [Category.assoc,hb,← Category.assoc,C.square.w,Category.assoc])
    (by rw [sq.w,StableModelSpec.Cylinder.inc,Category.assoc])
  obtain ⟨a,ha,_⟩ := C.interval.universal X l hl
  have w : L.map ≫ b = C.interval.tag 0 ≫ a := by rw [ha,h₀]
  let k := C.square.desc b a w
  have e : C.track ≫ k = a := C.square.inr_desc _ _ _
  refine ⟨⟨⟨k,?_,?_⟩⟩⟩
  · rw [StableModelSpec.Cylinder.inc,Category.assoc,e,ha,h₁]
  · apply C.square.hom_ext
    · rw [← Category.assoc,show C.leg ≫ k = b from C.square.inl_desc _ _ _,hb]
    · rw [← Category.assoc,e]
      apply tagExt C.interval
      intro x
      rw [← Category.assoc,ha,hp']

theorem cellCof [HasInitial D] [HasPullbacks D] (c : Concrete (underlying U))
    (W : Powers (underlying U)) (free : hasBasedFree (underlying U))
    (G : Generators (underlying U) U) : cells (arrows G) ≤ cof (underlying U) := by
  refine le_trans (transfiniteCompositions_pushouts_coproducts_le_llp_rlp (arrows G)) ?_
  unfold cof
  refine antitone_llp ?_
  intro X Y p hp
  apply (rightIff G p).mpr
  exact ⟨hp.1,fun n m => liftParam c W free
    (cylinderCof c W free (G.lambda n) (G.cylinder n)) hp m⟩

theorem seqCellCof (G : Generators seq.{u} (𝟭 _)) : cells (arrows G) ≤ cof seq := by
  have := seqLimits.{u}
  have := seqColimits.{u}
  exact cellCof (U := 𝟭 _) seqConcrete seqPowers seqFree G

theorem orthCellCof (G : Generators orth.{u} restriction) : cells (arrows G) ≤ cof orth := by
  have := orthLimits.{u}
  have := orthColimits.{u}
  exact cellCof (U := restriction) orthConcrete orthPowers orthFree G
end Cofibrations

section Compact
open Topology
variable {S : Type u} [LinearOrder S] {F : S ⥤ D} {P : FinalLevels E F}

/-- A compactly parametrized family of maps factors pointwise through
one stage. The embedding condition then recovers joint continuity. -/
def bounded (P : FinalLevels E F) (A : D) : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] (f : K → (A ⟶ P.s.pt)),
    family E f → ∃ j, ∀ k, ∃ g : A ⟶ F.obj j, g ≫ P.s.ι.app j = f k

def embeddings (P : FinalLevels E F) : Prop :=
  ∀ j n, IsEmbedding (E.map (P.s.ι.app j) n).hom

theorem cancelStage (c : Concrete E) (h : embeddings P) {j : S}
    {f g : A ⟶ F.obj j} (e : f ≫ P.s.ι.app j = g ≫ P.s.ι.app j) : f = g := by
  apply c.ext
  intro n x
  apply (h j n).injective
  have w := congrArg (fun r : A ⟶ P.s.pt => E.map r n x) e
  rw [E.comp,E.comp] at w
  exact w

theorem boundedParameter (h : embeddings P) (ha : bounded P A)
    {K : Type} [TopologicalSpace K] [CompactSpace K] (Q : Parameter E A K) :
    bounded P Q.obj := by
  intro L _ _ f hf
  let b (z : K × L) := Q.tag z.1 ≫ f z.2
  have hb : family E b := by
    intro n
    apply ((hf n).comp (((Q.cont n).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      continuous_snd.snd)).congr
    intro z
    unfold b
    rw [E.comp]
    rfl
  obtain ⟨j,hj⟩ := ha _ b hb
  refine ⟨j,fun l => ?_⟩
  choose g hg using fun k => hj (k,l)
  have cg : family E g := by
    intro n
    apply (h j n).continuous_iff.mpr
    apply (tagged Q (f l) n).congr
    intro z
    have w := congrArg (fun r : A ⟶ P.s.pt => E.map r n z.1) (hg z.2)
    rw [E.comp] at w
    exact w.symm
  obtain ⟨a,he,_⟩ := Q.universal _ g cg
  refine ⟨a,tagExt Q ?_⟩
  intro k
  rw [← Category.assoc,he]
  exact hg k

theorem boundedPushout (c : Concrete E) (h : embeddings P) {Z Q : D}
    {a : Z ⟶ A} {b : Z ⟶ B} {i : A ⟶ Q} {k : B ⟶ Q}
    (sq : IsPushout a b i k) (ha : bounded P A) (hb : bounded P B) : bounded P Q := by
  intro L _ _ f hf
  have pre {X : D} (r : X ⟶ Q) : family E (fun l => r ≫ f l) := by
    intro n
    apply ((hf n).comp (((E.map r n).hom.continuous.comp continuous_fst).prodMk
      continuous_snd)).congr
    intro z
    rw [E.comp]
    rfl
  obtain ⟨j,hj⟩ := ha L _ (pre i)
  obtain ⟨m,hm⟩ := hb L _ (pre k)
  refine ⟨max j m,fun l => ?_⟩
  obtain ⟨x,hx⟩ := hj l
  obtain ⟨y,hy⟩ := hm l
  let r := x ≫ F.map (homOfLE (le_max_left j m))
  let s := y ≫ F.map (homOfLE (le_max_right j m))
  have hr : r ≫ P.s.ι.app (max j m) = i ≫ f l := by unfold r; rw [Category.assoc,P.s.w,hx]
  have hs : s ≫ P.s.ι.app (max j m) = k ≫ f l := by unfold s; rw [Category.assoc,P.s.w,hy]
  have w : a ≫ r = b ≫ s := by
    apply cancelStage c h
    rw [Category.assoc,hr,Category.assoc,hs,← Category.assoc,sq.w,Category.assoc]
  exact ⟨sq.desc r s w,sq.hom_ext
    (by rw [← Category.assoc,sq.inl_desc,hr]) (by rw [← Category.assoc,sq.inr_desc,hs])⟩

variable {T : FinalLevels (underlying U) F}

theorem boundedPoint (c : Concrete (underlying U)) (e : ℕ ≃o S)
    {n} (L : Stabilizer U n) : bounded T L.B := by
  intro K _ _ f hf
  let x := L.point L.B (𝟙 _)
  let a : C(K,(underlying U).obj T.s.pt n) :=
    ⟨fun k => (underlying U).map (f k) n x,(hf n).comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨j,hj⟩ := boundedImage c e T n a
  refine ⟨j,fun k => ?_⟩
  obtain ⟨y,hy⟩ := hj k
  refine ⟨(L.point _).symm y,(L.point _).injective ?_⟩
  erw [L.naturalPoint,Equiv.apply_symm_apply]
  exact hy.trans ((L.naturalPoint (𝟙 _) (f k)).symm.trans
    (congrArg (L.point _) (Category.id_comp _)))

theorem boundedLoop (c : Concrete (underlying U)) (e : ℕ ≃o S) (h : embeddings T)
    {n} (L : Stabilizer U n) : bounded T L.A := by
  intro K _ _ f hf
  let x := asPath (L.loop L.A (𝟙 _))
  let a : C(I × K,(underlying U).obj T.s.pt (n+1)) :=
    ⟨fun z => (underlying U).map (f z.2) (n+1) (x z.1),
     (hf _).comp ((x.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨j,hj⟩ := boundedImage c e T (n+1) a
  refine ⟨j,fun k => ?_⟩
  choose g hg using fun t => hj (t,k)
  let r := (underlying U).map (T.s.ι.app j) (n+1)
  have cg : Continuous g := (h j _).continuous_iff.mpr
    ((a.continuous.comp (continuous_id.prodMk continuous_const)).congr fun t => (hg t).symm)
  have eq (t : I) : r (g t) = asPath (L.loop _ (f k)) t := by
    have w := L.naturalLoop (𝟙 _) (f k) t
    rw [Category.id_comp] at w
    exact (hg t).trans w.symm
  let v : Path ((U.obj (F.obj j)).obj.stage (n+1)).point
      ((U.obj (F.obj j)).obj.stage (n+1)).point :=
    ⟨⟨g,cg⟩,(h j _).injective ((eq 0).trans ((asPath _).source.trans r.point_eq.symm)),
      (h j _).injective ((eq 1).trans ((asPath _).target.trans r.point_eq.symm))⟩
  refine ⟨(L.loop _).symm v,(L.loop _).injective (loop_ext ?_)⟩
  intro t
  erw [L.naturalLoop,Equiv.apply_symm_apply]
  exact eq t

theorem boundedDomain (c : Concrete (underlying U)) (e : ℕ ≃o S) (h : embeddings T)
    (G : Generators (underlying U) U) (n m : ℕ) : bounded T (G.box n m).src := by
  let Q := G.box n m
  let C := G.cylinder n
  have ha := boundedLoop c e h (G.lambda n)
  have hb := boundedPoint (T := T) c e (G.lambda n)
  have hc := boundedPushout c h C.square hb (boundedParameter h ha C.interval)
  let : CompactSpace (bd m).src := isCompact_iff_compactSpace.mp (closedBoundary m).isCompact
  let : CompactSpace (bd m).tgt := inferInstanceAs (CompactSpace (Disk m))
  exact boundedPushout c h Q.square (boundedParameter h hc Q.b) (boundedParameter h ha Q.c)

theorem preserveBounded (c : Concrete E) (h : embeddings P) (ha : bounded P A) :
    PreservesColimit F (coyoneda.obj (Opposite.op A)) := by
  apply preservesColimit_of_preserves_colimit_cocone P.hc
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    change A ⟶ P.s.pt at x
    obtain ⟨j,hj⟩ := ha Unit (fun _ => x)
      (fun n => (E.map x n).hom.continuous.comp continuous_fst)
    obtain ⟨g,hg⟩ := hj ()
    exact ⟨j,g,hg.symm⟩
  · intro j x y he
    change A ⟶ F.obj j at x y
    have w : x = y := cancelStage c h he
    subst y
    exact ⟨j,𝟙 j,rfl⟩
end Compact

theorem smallUnion (V W : MorphismProperty D) [IsSmall.{u} V] [IsSmall.{u} W] :
    IsSmall.{u} (V ⊔ W) := by
  let f : V.toSet ⊕ W.toSet → (V ⊔ W).toSet :=
    Sum.elim (fun x => ⟨x.val,.inl x.property⟩) (fun x => ⟨x.val,.inr x.property⟩)
  have h : Function.Surjective f := by
    rintro ⟨x,hx|hx⟩
    · exact ⟨.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨.inr ⟨x,hx⟩,rfl⟩
  exact ⟨small_of_surjective h⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

theorem stableSmall [HasColimitsOfSize.{u,u} D] [HasLimitsOfSize.{u,u} D]
    (c : Concrete (underlying U)) (W : Powers (underlying U))
    (t : ConeTargets (underlying U)) (free : hasBasedFree (underlying U))
    (P : ∀ F : Cardinal.aleph0.{u}.ord.ToType ⥤ D, FinalLevels (underlying U) F)
    (G : Generators (underlying U) U) : HasSmallObjectArgument.{u} (arrows G) := by
  let E := underlying U
  let J := arrows G
  let e : ℕ ≃o Cardinal.aleph0.{u}.ord.ToType :=
    ULift.orderIso.{u}.symm.trans
      (OrderIso.ofRelIsoLT (Nonempty.some (by simp [← Ordinal.type_eq])))
  refine ⟨⟨Cardinal.aleph0.{u}, inferInstance, inferInstance, {
    isSmall := by unfold arrows gens; exact @smallUnion D _ _ _ (isSmall_ofHoms _) (isSmall_ofHoms _)
    preservesColimit := ?_ }⟩⟩
  intro A B X Y i hi f hf
  let Q := P hf.F
  have inc (j) : cof E (Q.s.ι.app j) := by
    have le : (coproducts.{u} (ofHoms J.homFamily)).pushouts ≤
        (fib E ⊓ weak E).llp := by
      rw [ofHoms_homFamily]
      refine le_trans (pushouts_le_llp_rlp (coproducts.{u} J)) ?_
      rw [rlp_coproducts]
      refine antitone_llp ?_
      intro X Y p hp
      exact (rightIff G p).mpr ⟨hp.1,fun n m => liftParam c W free
        (cylinderCof c W free (G.lambda n) (G.cylinder n)) hp m⟩
    let h := (hf.transfiniteCompositionOfShape J.homFamily).ofLE le
    have he : (fib E ⊓ weak E).llp (hf.incl.app j) := h.mem_incl_app j
    let iso := hf.isColimit.coconePointUniqueUpToIso Q.hc
    have eq : hf.incl.app j ≫ iso.hom = Q.s.ι.app j :=
      hf.isColimit.comp_coconePointUniqueUpToIso_hom Q.hc j
    rw [← eq]
    exact (fib E ⊓ weak E).llp.comp_mem _ _ he (MorphismProperty.of_isIso _ _)
  rcases hi with ⟨⟨m,n⟩⟩|⟨⟨m,n⟩⟩
  · let : CompactSpace (cyl n).src := inferInstanceAs (CompactSpace (Disk n))
    exact preserveTower c W t e Q inc (G.levelJ m n).left
  · have h : embeddings Q := fun j => cofEmbedding c W t _ (inc j)
    exact preserveBounded c h (boundedDomain c e h G m n)

theorem seqFactors (G : Generators seq.{u} (𝟭 _)) :
    HasFunctorialFactorization (cells (arrows G)) (arrows G).rlp := by
  have := seqLimits.{u}
  have := seqColimits.{u}
  have : HasSmallObjectArgument.{u} (arrows G) :=
    stableSmall (U := 𝟭 _) seqConcrete seqPowers seqTargets seqFree seqFinal G
  exact factors _

theorem orthFactors (G : Generators orth.{u} restriction) :
    HasFunctorialFactorization (cells (arrows G)) (arrows G).rlp := by
  have := orthLimits.{u}
  have := orthColimits.{u}
  have : HasSmallObjectArgument.{u} (arrows G) :=
    stableSmall (U := restriction) orthConcrete orthPowers orthTargets orthFree orthFinal G
  exact factors _


section Topological
variable {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
    {X Y Z : D}

theorem twoFamily (Q : Parameter E A K) (i : Q.obj ⟶ B)
    {f : L → (B ⟶ X)} (hf : family E f) :
    family E (fun z : K × L => Q.tag z.1 ≫ i ≫ f z.2) := by
  intro n
  apply ((hf n).comp (((E.map i n).hom.continuous.comp
    ((Q.cont n).comp (continuous_fst.prodMk continuous_snd.fst))).prodMk continuous_snd.snd)).congr
  intro z
  rw [E.comp,E.comp]
  rfl

theorem twoFamily' (Q : Parameter E A K)
    {f : L → (Q.obj ⟶ X)} (hf : family E f) :
    family E (fun z : K × L => Q.tag z.1 ≫ f z.2) := by
  simpa only [Category.id_comp] using twoFamily Q (𝟙 _) hf

theorem collectFamily [CompactSpace K] [T2Space K] [CompactSpace L] [T2Space L] (c : Concrete E) (W : Powers E)
    (Q : Parameter E A K) {f : K × L → (A ⟶ X)} (hf : family E f) :
    ∃ g : L → (Q.obj ⟶ X), family E g ∧ ∀ k l, Q.tag k ≫ g l = f (k,l) := by
  let P := W X L
  have ex (k : K) : ∃ a : A ⟶ P.obj, ∀ l, a ≫ P.ev l = f (k,l) := by
    apply (family_iff c P (fun l => f (k,l))).mp
    exact fun n => (hf n).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  choose a ha using ex
  have ca : family E a := by
    intro n
    have := (c.cg A n).1
    have : UCompactlyGeneratedSpace.{u} (E.obj A n × K) := by
      have := compactLeft K (E.obj A n)
      let e := Homeomorph.prodComm K (E.obj A n)
      exact uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced
    let b := curryK (K := L) (A := E.obj X n)
      (fun z : E.obj A n × K => fun l => E.map (f (z.2,l)) n z.1)
      ((hf n).comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
    apply (P.coord n).isEmbedding.continuous_iff.mpr
    apply b.continuous.congr
    intro z
    apply ContinuousMap.ext
    intro l
    have e := congrArg (fun r : A ⟶ X => E.map r n z.1) (ha z.2 l)
    rw [E.comp] at e
    exact e.symm.trans (P.eval l n _)
  obtain ⟨g,hg,_⟩ := Q.universal _ a ca
  exact ⟨_,evalFamily c P g,fun k l => by rw [← Category.assoc,hg,ha]⟩

open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
theorem squareFamily [FirstCountableTopology K] (H : Mapping E) (i : A ⟶ B) (p : X ⟶ Y)
    [CompactSpace K] [T2Space K] {a : K → (A ⟶ X)} {b : K → (B ⟶ Y)}
    (ha : family E a) (hb : family E b) (w : ∀ k, a k ≫ p = i ≫ b k) :
    @Continuous K (squares H i p) _ (squareTop H i p)
      (fun k => (⟨(a k,b k),w k⟩ : squares H i p)) := by
  let := H.top A X
  let := H.top B Y
  have ca : Continuous a := (familyContinuous H _).mpr ha
  have cb : Continuous b := (familyContinuous H _).mpr hb
  exact intoK ((ca.prodMk cb).subtype_mk w)

set_option maxHeartbeats 700000 in
theorem boxParam (c : Concrete E) (W : Powers E) (H : Mapping E)
    {i : A ⟶ B} (p : X ⟶ Y) {s t : Test} (Q : Box E i s)
    [CompactSpace s.src] [CompactSpace s.tgt] [T2Space s.src] [T2Space s.tgt]
    [CompactSpace t.src] [CompactSpace t.tgt] [T2Space t.src] [T2Space t.tgt]
    [FirstCountableTopology s.tgt] [FirstCountableTopology t.tgt]
    (h : letI := H.top B X
         letI := squareTop H i p
         spaceBox (squareMap H i p) s t) : paramLift E Q.arrow p t := by
  let := H.top B X
  let := squareTop H i p
  intro a b d ha hb hd e u v
  let f : C(s.tgt × t.src,(B ⟶ X)) :=
    ⟨_,(familyContinuous H _).mpr (twoFamily' Q.d ha)⟩
  let g : C(s.src × t.tgt,(B ⟶ X)) :=
    ⟨_,(familyContinuous H _).mpr (twoFamily Q.b Q.l hb)⟩
  have w (z : s.tgt × t.tgt) :
      (Q.c.tag z.1 ≫ Q.r ≫ b z.2) ≫ p = i ≫ Q.d.tag z.1 ≫ d z.2 := by
    rw [Category.assoc,Category.assoc,e,← Category.assoc Q.r,Q.right,
      ← Category.assoc,Q.hcd,Category.assoc]
  let j : C(s.tgt × t.tgt,squares H i p) :=
    ⟨_,squareFamily H i p (twoFamily Q.c Q.r hb) (twoFamily' Q.d hd) w⟩
  obtain ⟨l,hl,hg,hj⟩ := h f g j (by
    intro x y
    apply Subtype.ext
    apply Prod.ext
    · change i ≫ Q.b.tag x ≫ Q.l ≫ b y = Q.c.tag (s.inc x) ≫ Q.r ≫ b y
      rw [← Category.assoc,← Q.hab,Category.assoc,← Category.assoc Q.ab,Q.square.w,
        Category.assoc,← Category.assoc,Q.hac]
    · change (Q.b.tag x ≫ Q.l ≫ b y) ≫ p = Q.d.tag (s.inc x) ≫ d y
      rw [Category.assoc,Category.assoc,e,← Category.assoc Q.l,Q.left,
        ← Category.assoc,Q.hbd]) (by
    intro x y
    change Q.d.tag (s.inc x) ≫ a y = Q.b.tag x ≫ Q.l ≫ b (t.inc y)
    rw [← u,← Category.assoc Q.l,Q.left,← Category.assoc,Q.hbd]) (by
    intro x y
    apply Subtype.ext
    apply Prod.ext
    · change i ≫ Q.d.tag x ≫ a y = Q.c.tag x ≫ Q.r ≫ b (t.inc y)
      rw [← u,← Category.assoc Q.r,Q.right,← Category.assoc (Q.c.tag x),Q.hcd,Category.assoc]
    · change (Q.d.tag x ≫ a y) ≫ p = Q.d.tag x ≫ d (t.inc y)
      rw [Category.assoc,v])
  obtain ⟨m,hm,hm'⟩ := collectFamily c W Q.d ((familyContinuous H l).mp l.continuous)
  refine ⟨m,hm,fun y => tagExt Q.d ?_,fun y => Q.square.hom_ext ?_ ?_,
    fun y => tagExt Q.d ?_⟩
  · intro x
    rw [hm']
    exact hl x y
  · rw [← Category.assoc,Q.left]
    apply tagExt Q.b
    intro x
    rw [← Category.assoc,Q.hbd,hm']
    exact hg x y
  · rw [← Category.assoc,Q.right]
    apply tagExt Q.c
    intro x
    rw [← Category.assoc,Q.hcd,Category.assoc,hm']
    exact congrArg (fun z : squares H i p => z.val.1) (DFunLike.congr_fun hj (x,y))
  · intro x
    rw [← Category.assoc,hm']
    exact congrArg (fun z : squares H i p => z.val.2) (DFunLike.congr_fun hj (x,y))

local instance bdCompact (n : ℕ) : CompactSpace (bd n).src :=
  isCompact_iff_compactSpace.mp (closedBoundary n).isCompact
local instance bdHaus (n : ℕ) : T2Space (bd n).src :=
  inferInstanceAs (T2Space (Cube.boundary (Fin n)))
local instance bdFirst (n : ℕ) : FirstCountableTopology (bd n).src :=
  inferInstanceAs (FirstCountableTopology (Cube.boundary (Fin n)))
local instance diskCompact (n : ℕ) : CompactSpace (bd n).tgt := inferInstanceAs (CompactSpace (Disk n))
local instance diskHaus (n : ℕ) : T2Space (bd n).tgt := inferInstanceAs (T2Space (Disk n))
local instance diskFirst (n : ℕ) : FirstCountableTopology (bd n).tgt :=
  inferInstanceAs (FirstCountableTopology (Disk n))

theorem rightParam [HasPullbacks D] (c : Concrete E) (W : Powers E)
    (G : Generators E U) (H : Mapping E) {i : A ⟶ B} {p : X ⟶ Y}
    (hi : (arrows G).rlp.llp i) (hp : (arrows G).rlp p) (n : ℕ) :
    paramLift E i p (bd n) := by
  obtain ⟨R,S,r,e⟩ := paramArrow c W p (bd n)
  apply (e i).mpr
  apply hi r
  let dom := X
  rintro _ _ _ (⟨⟨m,k⟩⟩|⟨⟨m,k⟩⟩)
  · let : FirstCountableTopology (cyl k).src := inferInstanceAs (FirstCountableTopology (Disk k))
    let : FirstCountableTopology (cyl k).tgt :=
      inferInstanceAs (FirstCountableTopology (Disk k × I))
    exact (e _).mp (freeParam c W (G.levelJ m k) p
      (cylBox' k n (levelFib G p hp m)))
  · apply (e _).mp
    apply boxParam c W H p (G.box m k)
    let := H.top (G.cylinder m).obj dom
    let := squareTop H (G.cylinder m).inc p
    apply boundaryBox
    intro j
    exact squareLift H _ _ _ (((rightIff G p).mp hp).2 m j)

theorem stableTop [HasPullbacks D] (c : Concrete E) (W : Powers E)
    (lev : level E) (G : Generators E U)
    (eq : (arrows G).rlp.llp = cof E ⊓ stable U)
    (detect : (arrows G).rlp ⊓ stable U ≤ fib E ⊓ weak E) :
    ∃ H : Mapping E, enriched H ∧ StableModelSpec.mappingAxiom E U (arrows G).rlp H := by
  obtain ⟨H,hen,hsm⟩ := lev.2.2.2.2
  refine ⟨H,hen,?_⟩
  intro A B X Y i p hi hp
  let := H.top A X
  let := H.top B Y
  let := H.top B X
  let := squareTop H i p
  obtain ⟨r,hr,hs,hw⟩ := hsm i p hi (levelFib G p hp)
  refine ⟨r,hr,hs,?_⟩
  rintro (wi|wp)
  · have left : (arrows G).rlp.llp i := by rw [eq]; exact ⟨hi,wi⟩
    have er : r = squareMap H i p := ContinuousMap.ext fun f => Subtype.ext (hr f)
    rw [er]
    apply weakOfBoundary
    intro n
    exact squareLift H i p (bd n) (rightParam c W G H left hp n)
  · exact hw (.inr (detect p ⟨hp,wp⟩).2)
end Topological


section Acyclicity
open scoped Topology.Homotopy
open private firstIso from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableTests

theorem homotopicMaps (f g : A ⟶ B) (l : I → (A ⟶ B)) (hl : family (underlying U) l)
    (h₀ : l 0 = f) (h₁ : l 1 = g) (j : ℤ) :
    (U ⋙ stableGroupFunctor j).map f = (U ⋙ stableGroupFunctor j).map g := by
  subst f g
  apply JointGeometry.StableModels.stablePiMap_eq_of_homotopy
  exact {
    level := fun n => {
      toFun := fun z => (U.map (l z.1)).hom.level n z.2
      continuous_toFun := (hl n).comp continuous_swap
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl
      prop' := by
        intro t x hx
        change x = ((U.obj A).obj.stage n).point at hx
        subst x
        exact ((U.map (l t)).hom.level n).point_eq.trans
          ((U.map (l 0)).hom.level n).point_eq.symm }
    commute := fun n s t x => (U.map (l s)).hom.commute n t x }

def Replaces (U : D ⥤ Seq.{u}) : Prop :=
  ∃ Q : D ⥤ D, ∃ η : 𝟭 _ ⟶ Q, ∀ X, isOmegaSpectrum (U.obj (Q.obj X)) ∧ stable U (η.app X)

def OmegaRight (G : Generators E U) : Prop :=
  ∀ (T : D), IsTerminal T → ∀ (X : D) (p : X ⟶ T),
    isOmegaSpectrum (U.obj X) → (arrows G).rlp p

open private vertex vertexSurj from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LevelModel
theorem agreeStable [HasPullbacks D] [HasTerminal D] (c : Concrete (underlying U))
    (W : Powers (underlying U)) (G : Generators (underlying U) U)
    (omega : OmegaRight G) {i : A ⟶ B} (hi : (arrows G).rlp.llp i)
    {X : D} (hx : isOmegaSpectrum (U.obj X)) (a b : B ⟶ X)
    (e : i ≫ a = i ≫ b) (j : ℤ) :
    (U ⋙ stableGroupFunctor j).map a = (U ⋙ stableGroupFunctor j).map b := by
  classical
  let S := P202Specs.Topology.CubeBoundary 1
  let : Finite ↥S := Finite.of_surjective vertex vertexSurj
  let r : ↥S → (B ⟶ X) := fun z => if z.val 0 = 0 then a else b
  have hr : family (underlying U) r := fun n => continuous_prod_of_discrete_right.mpr
    fun k => ((underlying U).map (r k) n).hom.continuous
  have hp := omega _ terminalIsTerminal X (terminal.from X) hx
  obtain ⟨l,hl,he,_,_⟩ := rightParam c W G (mapping c) hi hp 1 r (fun _ => i ≫ a)
    (fun _ => terminal.from B) hr
    (fun n => ((underlying U).map (i ≫ a) n).hom.continuous.comp continuous_fst)
    (fun n => ((underlying U).map (terminal.from B) n).hom.continuous.comp continuous_fst)
    (fun _ => terminal.hom_ext _ _) (by intro z; unfold r; split; rfl; exact e.symm)
    (fun _ => terminal.hom_ext _ _)
  exact homotopicMaps a b (fun t => l (fun _ => t))
    (fun n => (hl n).comp (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)))
    ((he (vertex false)).trans (ite_eq_left rfl))
    ((he (vertex true)).trans (ite_eq_right one_ne_zero)) j

/-- Extend the actual replacement unit, even when A is not cofibrant.
Uniqueness up to homotopy and two-out-of-six on stable groups suffice. -/
theorem leftStable [HasPullbacks D] [HasTerminal D] (c : Concrete (underlying U))
    (W : Powers (underlying U)) (G : Generators (underlying U) U)
    (rep : Replaces U) (omega : OmegaRight G) :
    (arrows G).rlp.llp ≤ stable U := by
  obtain ⟨Q,η,r⟩ := rep
  intro X Y i hi j
  have := hi (terminal.from (Q.obj X))
    (omega _ terminalIsTerminal _ _ (r X).1)
  have sq : CommSq (η.app X) i (terminal.from (Q.obj X)) (terminal.from Y) :=
    ⟨terminal.hom_ext _ _⟩
  let P := U ⋙ stableGroupFunctor j
  have h : i ≫ sq.lift ≫ Q.map i = i ≫ η.app Y := by
    rw [← Category.assoc,sq.fac_left,← η.naturality]
    rfl
  have : IsIso (P.map i ≫ P.map sq.lift) := by
    rw [← P.map_comp,sq.fac_left]
    exact (r X).2 j
  have : IsIso (P.map sq.lift ≫ P.map (Q.map i)) := by
    rw [← P.map_comp,agreeStable c W G omega hi (r Y).1 _ _ h j]
    exact (r Y).2 j
  exact firstIso (P.map i) (P.map sq.lift) (P.map (Q.map i))

theorem cylinderLeft (G : Generators E U) (n : ℕ) :
    (arrows G).rlp.llp (G.cylinder n).inc := by
  intro X Y p hp
  refine ⟨fun {a b} sq => ?_⟩
  have emp : IsEmpty (bd 0).src := ⟨fun z => by
    obtain ⟨i,_⟩ := z.property
    exact Fin.elim0 i⟩
  obtain ⟨l,_,_,hl,hr⟩ := ((rightIff G p).mp hp).2 n 0
    (fun x => isEmptyElim x) (fun _ => a) (fun _ => b)
    (fun _ => continuous_of_discreteTopology)
    (fun k => (E.map a k).hom.continuous.comp continuous_fst)
    (fun k => (E.map b k).hom.continuous.comp continuous_fst)
    (fun _ => sq.w) (fun x => isEmptyElim x) (fun x => isEmptyElim x)
  let z : (bd 0).tgt := fun _ => 0
  exact ⟨⟨⟨l z,hl z,hr z⟩⟩⟩

theorem lambdaStable (G : Generators (underlying U) U)
    (left : (arrows G).rlp.llp ≤ stable U) (n : ℕ) :
    stable U (G.lambda n).map := by
  let L := G.lambda n
  let C := G.cylinder n
  obtain ⟨a,ha,_⟩ := C.interval.universal L.B (fun _ => L.map)
    (fun k => ((underlying U).map L.map k).hom.continuous.comp continuous_fst)
  have e : L.map ≫ 𝟙 L.B = C.interval.tag 0 ≫ a := by rw [ha,Category.comp_id]
  let r := C.square.desc _ _ e
  intro j
  let P := U ⋙ stableGroupFunctor j
  have : IsIso (P.map L.map ≫ P.map C.leg) := by
    rw [← P.map_comp,homotopicMaps _ C.inc _ (tagged C.interval C.track) C.square.w.symm rfl j]
    exact left _ (cylinderLeft G n) j
  have : IsIso (P.map C.leg ≫ P.map r) := by
    rw [← P.map_comp,show C.leg ≫ r = 𝟙 L.B from C.square.inl_desc _ _ _,P.map_id]
    infer_instance
  exact firstIso (P.map L.map) (P.map C.leg) (P.map r)

end Acyclicity
section Fibrancy
attribute [local instance] bdCompact bdHaus bdFirst diskCompact diskHaus diskFirst
open JointTopology.Homotopy
variable {X Y T : D} {n : ℕ}

def pre (c : Concrete E) (H : Mapping E) (i : A ⟶ B) (X : D) :
    C(H.space B X,H.space A X) :=
  have : UCompactlyGeneratedSpace.{u} (H.space B X) := (H.convenient B X).1
  ⟨fun f => i ≫ f,prePost c H (fun _ : H.space B X => i) (fun f => f)
    continuous_const continuous_id⟩

def evalPoint (H : Mapping (underlying U)) (L : Stabilizer U n) (X : D) :
    C(H.space L.B X,(U.obj X).obj.stage n) := by
  refine ⟨L.point X,?_⟩
  have : UCompactlyGeneratedSpace.{u} (H.space L.B X) := (H.convenient L.B X).1
  apply continuous_from_uCompactlyGeneratedSpace.{u}
  intro K f
  apply (((H.probes L.B X K f).mp f.continuous n).comp
    (continuous_id.prodMk (continuous_const (y := L.point L.B (𝟙 _))))).congr
  intro k
  exact (L.naturalPoint (𝟙 _) (f k)).symm.trans (congrArg (L.point X) (Category.id_comp _))

def evalLoop (H : Mapping (underlying U)) (L : Stabilizer U n) (X : D) :
    C(H.space L.A X,loops ((U.obj X).obj.stage (n+1))) := by
  refine ⟨L.loop X,?_⟩
  have : UCompactlyGeneratedSpace.{u} (H.space L.A X) := (H.convenient L.A X).1
  apply continuous_from_uCompactlyGeneratedSpace.{u}
  intro K f
  let v := asPath (L.loop L.A (𝟙 _))
  apply continuous_induced_rng.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply (((H.probes L.A X K f).mp f.continuous (n+1)).comp
    (continuous_fst.prodMk (v.continuous.comp continuous_snd))).congr
  intro z
  have h := L.naturalLoop (𝟙 _) (f z.1) z.2
  erw [Category.id_comp] at h
  exact h.symm

theorem weakEval {Z : Type u} [TopologicalSpace Z] (H : Mapping E)
    (f : C(H.space A X,Z)) (inj : Function.Injective f)
    (cover : ∀ m (b : C(Disk m,Z)), ∃ l : Disk m → (A ⟶ X),
      family E l ∧ ∀ k, f (l k) = b k) : HPi.Spec.weakEquivalence f := by
  apply weakOfBoundary
  intro m a b w
  obtain ⟨l,hl,e⟩ := cover m b
  exact ⟨⟨l,(familyContinuous H l).mpr hl⟩,ContinuousMap.ext fun x =>
    inj ((e _).trans (DFunLike.congr_fun w x).symm),ContinuousMap.ext e⟩

theorem pointFamily (c : Concrete (underlying U)) (W : Powers (underlying U))
    (L : Stabilizer U n) (X : D) (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (b : C(K,(U.obj X).obj.stage n)) :
    ∃ l : K → (L.B ⟶ X), family (underlying U) l ∧ ∀ k, L.point X (l k) = b k := by
  let P := W X K
  let y : powerSpace K ((U.obj X).obj.stage n) := b
  let f := (L.point P.obj).symm ((P.coord n).symm y)
  refine ⟨_,evalFamily c P f,fun k => ?_⟩
  rw [L.naturalPoint]
  exact (P.eval _ _ _).trans (congrArg (fun z => value z k)
    ((congrArg (P.coord n) ((L.point _).apply_symm_apply _)).trans
      ((P.coord n).apply_symm_apply y)))

theorem pointWeak (c : Concrete (underlying U)) (W : Powers (underlying U))
    (H : Mapping (underlying U)) (L : Stabilizer U n) (X : D) :
    HPi.Spec.weakEquivalence (evalPoint H L X) := by
  apply weakEval H _ (L.point X).injective
  exact fun m => pointFamily c W L X (Disk m)

theorem loopFamily (c : Concrete (underlying U)) (W : Powers (underlying U))
    (L : Stabilizer U n) (X : D) (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (b : C(K,loops ((U.obj X).obj.stage (n+1)))) :
    ∃ l : K → (L.A ⟶ X), family (underlying U) l ∧ ∀ k, L.loop X (l k) = b k := by
  let P := W X K
  let y := curryK (A := (U.obj X).obj.stage (n+1)) (K := K)
    (fun t k => asPath (b k) t)
    ((continuous_induced_dom.comp (b.continuous.comp continuous_snd)).eval continuous_fst)
  let e := P.coord (n+1)
  let o := ((U.obj P.obj).obj.stage (n+1)).point
  have base (k : K) : value (e o) k = ((U.obj X).obj.stage (n+1)).point :=
    (P.eval k _ o).symm.trans ((U.map (P.ev k)).hom.level _).point_eq
  let a : Path o o := {
    toFun := fun t => e.symm (y t)
    continuous_toFun := e.symm.continuous.comp y.continuous
    source' := e.injective ((e.apply_symm_apply _).trans
      (ContinuousMap.ext fun k => (asPath (b k)).source.trans (base k).symm))
    target' := e.injective ((e.apply_symm_apply _).trans
      (ContinuousMap.ext fun k => (asPath (b k)).target.trans (base k).symm)) }
  let f := (L.loop P.obj).symm a
  refine ⟨_,evalFamily c P f,fun k => loop_ext ?_⟩
  intro t
  erw [L.naturalLoop,show L.loop _ f = a from (L.loop _).apply_symm_apply _]
  exact (P.eval _ _ _).trans (congrArg (fun z => value z k) (e.apply_symm_apply (y t)))

theorem loopWeak (c : Concrete (underlying U)) (W : Powers (underlying U))
    (H : Mapping (underlying U)) (L : Stabilizer U n) (X : D) :
    HPi.Spec.weakEquivalence (evalLoop H L X) := by
  apply weakEval H _ (L.loop X).injective
  exact fun m => loopFamily c W L X (Disk m)

theorem terminalLevel (G : Generators (underlying U) U) (hT : IsTerminal T)
    (p : X ⟶ T) : fib (underlying U) p := by
  intro m k a b w
  let L := G.lambda m
  have sub (x y : (U.obj T).obj.stage m) : x = y :=
    (L.point T).symm.injective (hT.hom_ext _ _)
  exact ⟨⟨fun z => a z.1,a.continuous.comp continuous_fst⟩,rfl,
    ContinuousMap.ext fun _ => sub _ _⟩

theorem terminalParam (hT : IsTerminal T) (c : Concrete E) (H : Mapping E)
    (i : A ⟶ B) (p : X ⟶ T) (s : Test)
    [CompactSpace s.src] [T2Space s.src] [CompactSpace s.tgt] [T2Space s.tgt] :
    paramLift E i p s ↔ lifts s (pre c H i X) := by
  constructor
  · intro h a b e
    obtain ⟨l,hl,ha,hb,_⟩ := h a b (fun _ => hT.from B)
      ((familyContinuous H _).mp a.continuous) ((familyContinuous H _).mp b.continuous)
      (fun n => (E.map (hT.from B) n).hom.continuous.comp continuous_fst)
      (fun _ => hT.hom_ext _ _) (DFunLike.congr_fun e) (fun _ => hT.hom_ext _ _)
    exact ⟨⟨l,(familyContinuous H _).mpr hl⟩,ContinuousMap.ext ha,ContinuousMap.ext hb⟩
  · intro h a b d ha hb _ _ e _
    obtain ⟨l,hl,hr⟩ := h ⟨a,(familyContinuous H _).mpr ha⟩
      ⟨b,(familyContinuous H _).mpr hb⟩ (ContinuousMap.ext e)
    exact ⟨l,(familyContinuous H _).mp l.continuous,DFunLike.congr_fun hl,
      DFunLike.congr_fun hr,fun _ => hT.hom_ext _ _⟩

theorem preSerre [HasPullbacks D] (c : Concrete E) (W : Powers E) (free : hasBasedFree E)
    (H : Mapping E) (hT : IsTerminal T) {p : X ⟶ T} (hp : fib E p)
    {i : A ⟶ B} (hi : cof E i) : serre (pre c H i X) := by
  intro m
  let : CompactSpace (cyl m).src := inferInstanceAs (CompactSpace (Disk m))
  let : T2Space (cyl m).src := inferInstanceAs (T2Space (Disk m))
  let : CompactSpace (cyl m).tgt := inferInstanceAs (CompactSpace (Disk m × I))
  let : T2Space (cyl m).tgt := inferInstanceAs (T2Space (Disk m × I))
  apply (terminalParam hT c H i p _).mp
  apply paramGenerated c W (boundaries free) i p _ (by rw [bdRight c.cg]; exact hi)
  intro n k
  exact freeParam c W _ p (cylBox k m (hp n))

theorem weakLeg [HasPullbacks D] [HasInitial D] (c : Concrete E) (W : Powers E)
    (free : hasBasedFree E) (H : Mapping E) (hT : IsTerminal T)
    {p : X ⟶ T} (hp : fib E p) {f : A ⟶ B} (C : StableModelSpec.Cylinder E f)
    (ha : cof E (initial.to A)) : HPi.Spec.weakEquivalence (pre c H C.leg X) := by
  have hleg : (fib E).llp C.leg := by
    intro Y Z q hq
    refine ⟨fun {a b} sq => ?_⟩
    let : CompactSpace (cyl 0).src := inferInstanceAs (CompactSpace (Disk 0))
    let : T2Space (cyl 0).src := inferInstanceAs (T2Space (Disk 0))
    let : CompactSpace (cyl 0).tgt := inferInstanceAs (CompactSpace (Disk 0 × I))
    let : T2Space (cyl 0).tgt := inferInstanceAs (T2Space (Disk 0 × I))
    have hl : paramLift E (initial.to A) q (cyl 0) := by
      apply paramGenerated c W (boundaries free) _ _ _ (by rw [bdRight c.cg]; exact ha)
      intro n k
      exact freeParam c W _ _ (cylBox k 0 (hq n))
    obtain ⟨l,h,h₀,_,hr⟩ := hl (fun _ => f ≫ a) (fun _ => initial.to Y)
      (fun z => C.interval.tag z.2 ≫ C.track ≫ b)
      (fun n => (E.map (f ≫ a) n).hom.continuous.comp continuous_fst)
      (fun n => (E.map (initial.to Y) n).hom.continuous.comp continuous_fst)
      (fun n => (tagged C.interval (C.track ≫ b) n).comp
        (continuous_fst.prodMk continuous_snd.snd))
      (fun _ => initial.hom_ext _ _) (fun _ => initial.hom_ext _ _)
      (fun _ => by rw [Category.assoc,sq.w,← Category.assoc,C.square.w,Category.assoc]; rfl)
    let z : Disk 0 := fun _ => 0
    obtain ⟨g,hg,_⟩ := C.interval.universal Y (fun t => l (z,t))
      (fun n => (h n).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    have w : f ≫ a = C.interval.tag 0 ≫ g := by rw [hg]; exact (h₀ z).symm
    refine ⟨⟨⟨C.square.desc a g w,C.square.inl_desc _ _ _,C.square.hom_ext ?_ ?_⟩⟩⟩
    · rw [← Category.assoc,C.square.inl_desc,sq.w]
    · rw [← Category.assoc,C.square.inr_desc]
      apply tagExt C.interval
      intro t
      rw [← Category.assoc,hg]
      exact hr (z,t)
  apply weakOfBoundary
  intro m
  apply (terminalParam hT c H C.leg p (bd m)).mp
  apply paramGenerated c W (cylinders free) _ _ _ (by rw [cylinderRight]; exact hleg)
  intro n k
  let : FirstCountableTopology (cyl k).src := inferInstanceAs (FirstCountableTopology (Disk k))
  let : FirstCountableTopology (cyl k).tgt :=
    inferInstanceAs (FirstCountableTopology (Disk k × I))
  exact freeParam c W _ _ (cylBox' k m (hp n))

theorem cylinderWeakIff (c : Concrete E) (H : Mapping E)
    {f : A ⟶ B} (C : StableModelSpec.Cylinder E f)
    (h : HPi.Spec.weakEquivalence (pre c H C.leg X)) :
    HPi.Spec.weakEquivalence (pre c H C.inc X) ↔ HPi.Spec.weakEquivalence (pre c H f X) := by
  have : UCompactlyGeneratedSpace.{u} (H.space C.obj X) := (H.convenient C.obj X).1
  have := compactLeft I (H.space C.obj X)
  have e : ((pre c H f X).comp (pre c H C.leg X)).Homotopic (pre c H C.inc X) := by
    refine ⟨{
      toFun := fun z => (C.interval.tag z.1 ≫ C.track) ≫ z.2
      continuous_toFun := prePost c H _ _ (((familyContinuous H _).mpr
        (tagged C.interval C.track)).comp continuous_fst) continuous_snd
      map_zero_left := ?_
      map_one_left := fun _ => rfl }⟩
    intro g
    change (C.interval.tag 0 ≫ C.track) ≫ g = f ≫ C.leg ≫ g
    erw [← C.square.w,Category.assoc]
  rw [← HWeakLaws.homotopyInvariant e]
  exact ⟨(HWeakLaws.twoOfThree _ _).2.2 h,(HWeakLaws.twoOfThree _ _).1 h⟩

theorem adjointIff (c : Concrete (underlying U)) (W : Powers (underlying U))
    (H : Mapping (underlying U)) (L : Stabilizer U n) (X : D) :
    HPi.Spec.weakEquivalence (pre c H L.map X) ↔
      HPi.Spec.weakEquivalence (adjoint ((U.obj X).obj.structureMap n)).hom := by
  have e : (evalLoop H L X).comp (pre c H L.map X) =
      (adjoint ((U.obj X).obj.structureMap n)).hom.comp (evalPoint H L X) :=
    ContinuousMap.ext (L.adj X)
  have a := HWeakLaws.twoOfThree (pre c H L.map X) (evalLoop H L X)
  have b := HWeakLaws.twoOfThree (evalPoint H L X) (adjoint ((U.obj X).obj.structureMap n)).hom
  have hp := pointWeak c W H L X
  have hl := loopWeak c W H L X
  exact ⟨fun h => b.2.2 hp (e ▸ a.1 h hl),fun h => a.2.1 hl (e.symm ▸ b.1 hp h)⟩

theorem fibrantIff [HasPullbacks D] [HasInitial D] (c : Concrete (underlying U))
    (W : Powers (underlying U)) (free : hasBasedFree (underlying U))
    (G : Generators (underlying U) U) (hT : IsTerminal T) (p : X ⟶ T) :
    (arrows G).rlp p ↔ isOmegaSpectrum (U.obj X) := by
  let H := mapping c
  have hp := terminalLevel G hT p
  rw [rightIff,and_iff_right hp]
  apply forall_congr'
  intro k
  let L := G.lambda k
  let C := G.cylinder k
  have hc := cylinderCof c W free L C
  have hleg := weakLeg c W free H hT hp C (loopCof L c)
  have : CompactlyGeneratedSpace (H.space C.obj X) := (H.convenient C.obj X).1
  have : CompactlyGeneratedSpace (H.space L.A X) := (H.convenient L.A X).1
  exact (forall_congr' (fun m => terminalParam hT c H C.inc p (bd m))).trans
    (boundaryTest.trans ((and_iff_right (preSerre c W free H hT hp hc)).trans
      ((cylinderWeakIff c H C hleg).trans (adjointIff c W H L X))))

end Fibrancy
/-- The generating cells are stably acyclic, including arbitrary
transfinite composites of pushouts of coproducts. -/
theorem seqLeft (G : Generators seq.{u} (𝟭 _)) :
    (arrows G).rlp.llp ≤ stable (𝟭 _) := by
  have := seqLimits.{u}
  have := seqColimits.{u}
  exact leftStable (U := 𝟭 _) seqConcrete seqPowers G spectrification
    (fun _ hT _ p => (fibrantIff (U := 𝟭 _) seqConcrete seqPowers seqFree G hT p).mpr)

theorem orthLeft (G : Generators orth.{u} restriction) :
    (arrows G).rlp.llp ≤ stable restriction := by
  have := orthLimits.{u}
  have := orthColimits.{u}
  exact leftStable (U := restriction) orthConcrete orthPowers G StableTests.replacement
    (fun _ hT _ p => (fibrantIff (U := restriction) orthConcrete orthPowers orthFree G hT p).mpr)

theorem seqCells (G : Generators seq.{u} (𝟭 _)) :
    cells (arrows G) ≤ cof seq ⊓ stable (𝟭 _) :=
  le_inf (seqCellCof G) (le_trans (transfiniteCompositions_pushouts_coproducts_le_llp_rlp _)
    (seqLeft G))

theorem orthCells (G : Generators orth.{u} restriction) :
    cells (arrows G) ≤ cof orth ⊓ stable restriction :=
  le_inf (orthCellCof G) (le_trans (transfiniteCompositions_pushouts_coproducts_le_llp_rlp _)
    (orthLeft G))

def AcyclicRight (G : Generators E U) : Prop :=
  (arrows G).rlp ⊓ stable U ≤ fib E ⊓ weak E

theorem sequential (G : Generators seq.{u} (𝟭 _))
    (det : AcyclicRight G) (pr : proper seq (𝟭 _) (arrows G).rlp) :
    result seq (𝟭 _) localizeSpectrum.{u} := by
  have := seqLimits.{u}
  have := seqColimits.{u}
  have : localizeSpectrum.{u}.IsLocalization (stable (𝟭 _)) :=
    inferInstanceAs (stableEquivalences.{u}.Q.IsLocalization stableEquivalences)
  exact assemble _ LevelModel.both.1
    (fun _ _ f hf => JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
      f.hom hf) G (lambdaStable (U := 𝟭 _) G (seqLeft G)) (seqCells G) (seqFactors G) det pr
    (fun _ hT _ => fibrantIff (U := 𝟭 _) seqConcrete seqPowers seqFree G hT)
    (stableTop seqConcrete seqPowers LevelModel.both.1 G
      (recognize (seqFactors G) (seqCells G) det) det)

theorem orthogonal (G : Generators orth.{u} restriction)
    (det : AcyclicRight G) (pr : proper orth restriction (arrows G).rlp) :
    result orth.{u} restriction (stable restriction).Q := by
  have := orthLimits.{u}
  have := orthColimits.{u}
  exact assemble _ LevelModel.both.2
    (fun _ _ f hf => JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
      (restriction.map f).hom hf) G (lambdaStable (U := restriction) G (orthLeft G))
    (orthCells G) (orthFactors G) det pr
    (fun _ hT _ => fibrantIff (U := restriction) orthConcrete orthPowers orthFree G hT)
    (stableTop orthConcrete orthPowers LevelModel.both.2 G
      (recognize (orthFactors G) (orthCells G) det) det)


section LeftProper
open JointGeometry.StableModels.Specs (suspendedSpectrum)
open JointGeometry.StableExcision JointGeometry.StableExcision.Specs
open private cofiberInclusion_natural cofiberBoundary_natural from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision

def delta (e : ∀ (X : Spectrum.{u}) (j : ℤ), stablePi X j ≅ stablePi (suspendedSpectrum X) (j+1))
    {X Y : Spectrum.{u}} (f : X ⟶ Y) (j : ℤ) :=
  stablePiMap (cofiberBoundary f) (j+1) ≫ (e X j).inv

theorem middleStable {X Y Z T : Spectrum.{u}} {i : X ⟶ Y} {k : Z ⟶ T}
    (f : X ⟶ Z) (g : Y ⟶ T) (w : i ≫ g = f ≫ k)
    (hf : stableEquivalence f) (hc : stableEquivalence (cofiberMap f g w)) :
    stableEquivalence g := by
  obtain ⟨e,he,_⟩ := stableSuspensionComparison.{u}
  have invNat {M N : Spectrum.{u}} (a : M ⟶ N) (j : ℤ) :
      (e M j).inv ≫ stablePiMap a j =
        stablePiMap (suspendedMap a) (j+1) ≫ (e N j).inv := by
    erw [Iso.inv_comp_eq,← Category.assoc,Iso.eq_comp_inv]
    exact he a j
  have ex {M N : Spectrum.{u}} (a : M ⟶ N) (j : ℤ) :
      Function.Exact (stablePiMap (cofiberInclusion a) (j+1)) (delta e a j) ∧
      Function.Exact (delta e a j) (stablePiMap a j) := by
    constructor
    · exact Function.Exact.of_ladder_addEquiv_of_exact (AddEquiv.refl _) (AddEquiv.refl _)
        (e M j).symm.addCommGroupIsoToAddEquiv rfl rfl (stableCofiber_exact_at_cone a (j+1))
    · exact Function.Exact.of_ladder_addEquiv_of_exact (AddEquiv.refl _)
        (e M j).symm.addCommGroupIsoToAddEquiv (e N j).symm.addCommGroupIsoToAddEquiv
        rfl (congrArg AddCommGrpCat.Hom.hom (invNat a j)) (stableCofiber_exact_at_suspension a (j+1))
  let a := cofiberMap f g w
  have nat (j : ℤ) : delta e i j ≫ stablePiMap f j = stablePiMap a (j+1) ≫ delta e k j := by
    unfold delta
    erw [Category.assoc,invNat,← Category.assoc,← Category.assoc]
    exact congrArg (fun r => r ≫ (e Z j).inv)
      (((stablePiFunctor (j+1)).map_comp _ _).symm.trans
        ((congrArg (stablePiFunctor (j+1)).map (cofiberBoundary_natural f g w)).trans
          ((stablePiFunctor (j+1)).map_comp _ _)))
  have square {M N O R : Spectrum.{u}} (x : M ⟶ N) (y : N ⟶ R)
      (z : M ⟶ O) (v : O ⟶ R) (h : x ≫ y = z ≫ v) (j : ℤ) :
      stablePiMap x j ≫ stablePiMap y j = stablePiMap z j ≫ stablePiMap v j :=
    ((stablePiFunctor j).map_comp _ _).symm.trans
      ((congrArg (stablePiFunctor j).map h).trans ((stablePiFunctor j).map_comp _ _))
  intro j
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hF (l : ℤ) := (ConcreteCategory.isIso_iff_bijective _).mp (hf l)
  have hC (l : ℤ) := (ConcreteCategory.isIso_iff_bijective _).mp (hc l)
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (delta e i j).hom (stablePiMap i j).hom (stablePiMap (cofiberInclusion i) j).hom
    (stablePiMap (cofiberBoundary i) j).hom
    (delta e k j).hom (stablePiMap k j).hom (stablePiMap (cofiberInclusion k) j).hom
    (stablePiMap (cofiberBoundary k) j).hom
    (stablePiMap a (j+1)).hom (stablePiMap f j).hom (stablePiMap g j).hom
    (stablePiMap a j).hom (stablePiMap (suspendedMap f) j).hom
    (congrArg AddCommGrpCat.Hom.hom (nat j).symm)
    (congrArg AddCommGrpCat.Hom.hom (square _ _ _ _ w.symm j))
    (congrArg AddCommGrpCat.Hom.hom (square _ _ _ _ (cofiberInclusion_natural f g w).symm j))
    (congrArg AddCommGrpCat.Hom.hom (square _ _ _ _ (cofiberBoundary_natural f g w).symm j))
    (ex i j).2 (stableCofiber_exact_at_target i j) (stableCofiber_exact_at_cone i j)
    (ex k j).2 (stableCofiber_exact_at_target k j) (stableCofiber_exact_at_cone k j)
    (hC (j+1)).2 (hF j) (hC j) (by
      obtain ⟨l,rfl⟩ : ∃ l : ℤ, j = l+1 := ⟨j-1,by omega⟩
      apply ((ConcreteCategory.isIso_iff_bijective _).mp ?_).1
      have := hf l
      rw [← isIso_comp_left_iff (e X l).hom,← he]
      infer_instance)
end LeftProper

section Glue
open JointTopology.Homotopy JointGeometry.SpaceCofibers.Specs
open private coneFamily from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExcision

variable {X Y Z T : D}

theorem coneContract {V W : BasedSpace.{u}} (i : BasedMap V W)
    (d : C(mappingCone i,mappingCone i)) (H : C(I × W,mappingCone i))
    (h₀ : ∀ y, H (0,y) = coneInclusion i y)
    (h₁ : ∀ y, H (1,y) = d (coneInclusion i y))
    (hi : ∀ t x, H (t,i x) = coneCylinder i (t,x))
    (hd : ∀ t x, d (coneCylinder i (t,x)) = (mappingCone i).point) :
    d.Homotopic (ContinuousMap.id _) := by
  have hp (t : I) : H (t,W.point) = (mappingCone i).point := by
    rw [← i.point_eq,hi,coneCylinder_point]
  let F : C(I × (I × V),mappingCone i) :=
    ⟨fun z => coneCylinder i (max z.1 z.2.1,z.2.2),
      (coneCylinder i).continuous.comp
        ((continuous_fst.max continuous_snd.fst).prodMk continuous_snd.snd)⟩
  let L := coneFamily i H F (by
      intro s x
      change coneCylinder i (max s 0,x) = _
      rw [max_eq_left (show (0 : I) ≤ s from s.property.1),hi])
    (by
      intro s x
      change coneCylinder i (max s 1,x) = _
      rw [max_eq_right (show s ≤ (1 : I) from s.property.2),coneCylinder_one,hp])
    (fun s t => (coneCylinder_point i _).trans (hp s).symm)
  apply ContinuousMap.Homotopic.symm
  refine ⟨⟨L,?_,?_⟩⟩
  · intro z
    refine Quot.inductionOn z ?_
    rintro (y|⟨t,x⟩)
    · exact h₀ y
    · exact congrArg (fun r => coneCylinder i (r,x)) (max_eq_right (show (0 : I) ≤ t from t.property.1))
  · intro z
    refine Quot.inductionOn z ?_
    rintro (y|⟨t,x⟩)
    · exact h₁ y
    · change coneCylinder i (max 1 t,x) = d (coneCylinder i (t,x))
      rw [max_eq_left (show t ≤ (1 : I) from t.property.2),coneCylinder_one,hd]

structure ConeData (E : Levels D) {A B : D} (i : A ⟶ B) where
  obj : D
  inc : B ⟶ obj
  path : I → (A ⟶ obj)
  cont : family E path
  start : path 0 = i ≫ inc
  finish : ∀ n x, E.map (path 1) n x = (E.obj obj n).point
  out : ∀ n, BasedMap (E.obj obj n) (mappingCone (E.map i n))
  onInc : ∀ n x, out n (E.map inc n x) = coneInclusion (E.map i n) x
  onPath : ∀ n t x, out n (E.map (path t) n x) = coneCylinder (E.map i n) (t,x)

variable {i : A ⟶ B} {j : X ⟶ Y} {f : A ⟶ X} {g : B ⟶ Y}

structure ConeSquare (E : Levels D) (w : i ≫ g = f ≫ j) where
  s : ConeData E i
  t : ConeData E j
  map : s.obj ⟶ t.obj
  inc : s.inc ≫ map = g ≫ t.inc
  path : ∀ r, s.path r ≫ map = f ≫ t.path r
  compat : ∀ n z, t.out n (E.map map n z) =
    coneMap (E.map i n) (E.map j n) (E.map f n) (E.map g n)
      (fun x => by
        have h := congrArg (fun a => E.map a n x) w
        rw [E.comp,E.comp] at h
        exact h) (s.out n z)

theorem liftTrack [HasPullbacks D] [HasTerminal D] (c : Concrete (underlying U))
    (W : Powers (underlying U)) (free : hasBasedFree (underlying U))
    (G : Generators (underlying U) U) (hi : cof (underlying U) i)
    (C : ConeData (underlying U) i) :
    ∃ a : I → (B ⟶ C.obj), family (underlying U) a ∧ a 0 = C.inc ∧ ∀ t, i ≫ a t = C.path t := by
  let H := mapping c
  have hs := preSerre c W free H terminalIsTerminal
    (terminalLevel G terminalIsTerminal (terminal.from C.obj)) hi
  obtain ⟨l,hl,hr⟩ := hs 0 (ContinuousMap.const _ C.inc)
    ⟨fun z => C.path z.2,((familyContinuous H _).mpr C.cont).comp continuous_snd⟩
    (ContinuousMap.ext fun _ => C.start.symm)
  let z : Disk 0 := fun _ => 0
  exact ⟨fun t => l (z,t),(familyContinuous H _).mp
    (l.continuous.comp (continuous_const.prodMk continuous_id)),DFunLike.congr_fun hl z,
    fun t => DFunLike.congr_fun hr (z,t)⟩

theorem glueFamily (c : Concrete E) (W : Powers E) (sq : IsPushout i f g j)
    (a : I → (B ⟶ Z)) (b : I → (X ⟶ Z)) (ha : family E a) (hb : family E b)
    (h : ∀ t, i ≫ a t = f ≫ b t) :
    ∃ l : I → (Y ⟶ Z), family E l ∧ (∀ t, g ≫ l t = a t) ∧ ∀ t, j ≫ l t = b t := by
  let P := W Z I
  obtain ⟨x,hx⟩ := (family_iff c P _).mp ha
  obtain ⟨y,hy⟩ := (family_iff c P _).mp hb
  have e : i ≫ x = f ≫ y := powerUnique c P (fun k => by rw [Category.assoc,Category.assoc,hx,hy,h])
  exact ⟨_,evalFamily c P (sq.desc x y e),fun k => by rw [← Category.assoc,sq.inl_desc,hx],
    fun k => by rw [← Category.assoc,sq.inr_desc,hy]⟩

theorem endoContract (C : ConeData E i) (a : I → (B ⟶ C.obj))
    (ha : family E a) (h₀ : a 0 = C.inc) (hh : ∀ t, i ≫ a t = C.path t)
    (n : ℕ) (d : C(mappingCone (E.map i n),mappingCone (E.map i n)))
    (hd : ∀ y, C.out n (E.map (a 1) n y) = d (coneInclusion (E.map i n) y))
    (he : ∀ t x, d (coneCylinder (E.map i n) (t,x)) = (mappingCone (E.map i n)).point) :
    d.Homotopic (ContinuousMap.id _) := by
  apply coneContract _ _ ⟨fun z => C.out n (E.map (a z.1) n z.2),
    (C.out n).hom.continuous.comp ((ha n).comp continuous_swap)⟩ _ hd _ he
  · intro y
    exact (congrArg (fun r => C.out n (E.map r n y)) h₀).trans (C.onInc n y)
  · intro t x
    have e := congrArg (fun r => E.map r n x) (hh t)
    rw [E.comp] at e
    exact (congrArg (C.out n) e).trans (C.onPath n t x)

def killCone {V W Z : BasedSpace.{u}} (p : BasedMap V W) (r : BasedMap W Z)
    (h : ∀ x, r (p x) = Z.point) : C(mappingCone p,Z) :=
  ⟨Quot.lift (Sum.elim r (fun _ => Z.point)) (by
    intro x y w
    cases w with
    | bottom x => exact (h x).symm
    | top | base => exact r.point_eq.symm),
    continuous_quot_lift _ (continuous_sum_dom.mpr ⟨r.hom.continuous,continuous_const⟩)⟩

theorem coneWeak (c : Concrete E) (W : Powers E) (sq : IsPushout i f g j)
    (C : ConeSquare E sq.w) (a : I → (B ⟶ C.s.obj)) (ha : family E a)
    (h₀ : a 0 = C.s.inc) (hh : ∀ t, i ≫ a t = C.s.path t) (n : ℕ) :
    HPi.Spec.weakEquivalence (coneMap (E.map i n) (E.map j n) (E.map f n) (E.map g n)
      (fun x => by
        have h := congrArg (fun r => E.map r n x) sq.w
        rw [E.comp,E.comp] at h
        exact h)).hom := by
  let m := coneMap (E.map i n) (E.map j n) (E.map f n) (E.map g n)
    (fun x => by
      have h := congrArg (fun r => E.map r n x) sq.w
      rw [E.comp,E.comp] at h
      exact h)
  obtain ⟨z,hz⟩ := c.zero X C.s.obj
  have w : i ≫ a 1 = f ≫ z := by
    rw [hh]
    apply c.ext
    intro k x
    rw [E.comp]
    exact (C.s.finish k x).trans (hz k _).symm
  let r := sq.desc _ _ w
  have gr : g ≫ r = a 1 := sq.inl_desc _ _ _
  have jr : j ≫ r = z := sq.inr_desc _ _ _
  let u := (C.s.out n).comp (E.map r n)
  have hu (x) : u (E.map j n x) = (mappingCone (E.map i n)).point := by
    have e := congrArg (fun v => E.map v n x) jr
    rw [E.comp] at e
    exact (congrArg (C.s.out n) (e.trans (hz _ _))).trans (C.s.out n).point_eq
  let v := killCone _ u hu
  apply HWeakLaws.ofHomotopyInverse
  refine ⟨v,endoContract C.s a ha h₀ hh n (v.comp m.hom) ?_ (fun _ _ => rfl),?_⟩
  · intro y
    have e := congrArg (fun t => E.map t n y) gr
    rw [E.comp] at e
    exact congrArg (C.s.out n) e.symm
  · have ca : family E (fun t => a t ≫ C.map) := by
      intro k
      apply ((E.map C.map k).hom.continuous.comp (ha k)).congr
      intro y
      rw [E.comp]
      rfl
    obtain ⟨b,hb,bg,bj⟩ := glueFamily c W sq _ _ ca C.t.cont
      (fun t => by rw [← Category.assoc,hh,C.path])
    have b₀ : b 0 = C.t.inc := sq.hom_ext (by rw [bg,h₀,C.inc]) (by rw [bj,C.t.start])
    have b₁ : b 1 = r ≫ C.map := by
      apply sq.hom_ext
      · rw [bg,← Category.assoc,gr]
      · rw [bj,← Category.assoc,jr]
        apply c.ext
        intro k x
        rw [E.comp]
        exact (C.t.finish k x).trans
          ((congrArg (E.map C.map k) (hz k x)).trans (E.map C.map k).point_eq).symm
    apply endoContract C.t b hb b₀ bj n (m.hom.comp v)
    · intro y
      rw [b₁,E.comp]
      exact C.compat n (E.map r n y)
    · exact fun _ _ => m.point_eq

theorem pushStable [HasPullbacks D] [HasTerminal D] (c : Concrete (underlying U))
    (W : Powers (underlying U)) (free : hasBasedFree (underlying U))
    (G : Generators (underlying U) U) (sq : IsPushout i f g j)
    (C : ConeSquare (underlying U) sq.w) (hi : cof (underlying U) i)
    (hf : stable U f) : stable U g := by
  have w : (U.map i).hom ≫ (U.map g).hom = (U.map f).hom ≫ (U.map j).hom :=
    congrArg (fun r => r.hom) (show U.map i ≫ U.map g = U.map f ≫ U.map j by
      rw [← U.map_comp,← U.map_comp,sq.w])
  obtain ⟨a,ha,h₀,hh⟩ := liftTrack c W free G hi C.s
  exact middleStable _ _ w hf
    (JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence _
      (coneWeak c W sq C a ha h₀ hh))
end Glue
section ConcreteCones
open JointGeometry.StableExcision.Specs JointGeometry.SpaceCofibers.Specs
open scoped OnePoint

def slice {V W : BasedSpace.{u}} (i : BasedMap V W) (t : I) : BasedMap V (mappingCone i) :=
  ⟨⟨fun x => coneCylinder i (t,x),(coneCylinder i).continuous.comp
    (continuous_const.prodMk continuous_id)⟩,coneCylinder_point _ _⟩

def seqData {X Y : Seq.{u}} (i : X ⟶ Y) : ConeData seq i where
  obj := ⟨mappingCofiber i.hom,fun n => StableCones.coneCGWH _ (X.property n) (Y.property n)⟩
  inc := ObjectProperty.homMk (cofiberInclusion i.hom)
  path t := ObjectProperty.homMk ⟨fun n => slice (i.hom.level n) t,fun _ _ _ => rfl⟩
  cont _ := (coneCylinder _).continuous.comp continuous_swap
  start := seqConcrete.ext (fun _ x => coneCylinder_zero _ x)
  finish _ _ := coneCylinder_one _ _
  out _ := BasedMap.id _
  onInc _ _ := rfl
  onPath _ _ _ := rfl

def seqSquare {A B X Y : Seq.{u}} {i : A ⟶ B} {j : X ⟶ Y} {f : A ⟶ X} {g : B ⟶ Y}
    (w : i ≫ g = f ≫ j) : ConeSquare seq w where
  s := seqData i
  t := seqData j
  map := ObjectProperty.homMk (cofiberMap f.hom g.hom (congrArg (fun r => r.hom) w))
  inc := seqConcrete.ext fun _ _ => rfl
  path _ := seqConcrete.ext fun _ _ => rfl
  compat _ _ := rfl

def coneAction {X Y : OrthogonalSpectrum.{u}} (i : X ⟶ Y) {m n : ℕ} (a : J m n) :=
  coneMap (i.level m) (i.level n) (orthStep X a) (orthStep Y a)
    (fun x => (i.natural a x).symm)

def orthCofiber {X Y : OrthogonalSpectrum.{u}} (i : X ⟶ Y) : OrthogonalSpectrum.{u} :=
  ⟨⟨fun n => mappingCone (i.level n),fun a => coneAction i a⟩,{
    convenient := fun n => StableCones.coneCGWH _ (X.property.convenient n) (Y.property.convenient n)
    continuous := by
      intro m n
      apply (isQuotientMap_quot_mk (r := coneRel (i.level m))).continuous_lift_prod_right
      let a : C(J m n × Y.val.level m, mappingCone (i.level n)) :=
        ⟨fun z => coneInclusion (i.level n) (Y.val.act z.1 z.2),
          (coneInclusion _).hom.continuous.comp (Y.property.continuous m n)⟩
      let b : C(J m n × (I × X.val.level m), mappingCone (i.level n)) :=
        ⟨fun z => coneCylinder (i.level n) (z.2.1,X.val.act z.1 z.2.2),
          (coneCylinder _).continuous.comp (continuous_snd.fst.prodMk
            ((X.property.continuous m n).comp (continuous_fst.prodMk continuous_snd.snd)))⟩
      exact ((continuous_sumElim.2 ⟨a.continuous,b.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨j,x|x⟩ <;> rfl)
    infinity := by
      intro m n z
      refine Quot.inductionOn z ?_
      rintro (y|⟨t,x⟩)
      · exact (congrArg (coneInclusion _) (Y.property.infinity m n y)).trans
          (coneInclusion _).point_eq
      · exact (congrArg (fun z => coneCylinder (i.level n) (t,z))
          (X.property.infinity m n x)).trans (coneCylinder_point _ _)
    based := fun a => (coneAction i a).point_eq
    identity := by
      intro n z
      refine Quot.inductionOn z ?_
      rintro (y|⟨t,x⟩)
      · exact congrArg (coneInclusion _) (Y.property.identity n y)
      · exact congrArg (fun z => coneCylinder (i.level n) (t,z)) (X.property.identity n x)
    composition := by
      intro l m n a b z
      refine Quot.inductionOn z ?_
      rintro (y|⟨t,x⟩)
      · exact congrArg (coneInclusion _) (Y.property.composition a b y)
      · exact congrArg (fun z => coneCylinder (i.level n) (t,z)) (X.property.composition a b x) }⟩

def orthData {X Y : OrthogonalSpectrum.{u}} (i : X ⟶ Y) : ConeData orth i where
  obj := orthCofiber i
  inc := ⟨fun n => coneInclusion (i.level n),fun _ _ => rfl⟩
  path t := ⟨fun n => slice (i.level n) t,fun _ _ => rfl⟩
  cont _ := (coneCylinder _).continuous.comp continuous_swap
  start := orthConcrete.ext (fun _ x => coneCylinder_zero _ x)
  finish _ _ := coneCylinder_one _ _
  out _ := BasedMap.id _
  onInc _ _ := rfl
  onPath _ _ _ := rfl

def orthSquare {A B X Y : OrthogonalSpectrum.{u}} {i : A ⟶ B} {j : X ⟶ Y}
    {f : A ⟶ X} {g : B ⟶ Y} (w : i ≫ g = f ≫ j) : ConeSquare orth w where
  s := orthData i
  t := orthData j
  map := {
    level := fun n => coneMap (i.level n) (j.level n) (f.level n) (g.level n)
      (fun x => congrArg (fun r : A ⟶ Y => r.level n x) w)
    natural := by
      intro m n a z
      refine Quot.inductionOn z ?_
      rintro (y|⟨t,x⟩)
      · exact congrArg (coneInclusion _) (g.natural a y)
      · exact congrArg (fun z => coneCylinder (j.level n) (t,z)) (f.natural a x) }
  inc := orthConcrete.ext fun _ _ => rfl
  path _ := orthConcrete.ext fun _ _ => rfl
  compat _ _ := rfl

def leftProper (E : Levels D) (U : D ⥤ Seq.{u}) : Prop :=
  ∀ {A B X Y : D} {i : A ⟶ B} {f : A ⟶ X} {g : B ⟶ Y} {j : X ⟶ Y},
    IsPushout i f g j → cof E i → stable U f → stable U g

theorem seqProper : leftProper seq.{u} (𝟭 _) := by
  have := seqLimits.{u}
  intro A B X Y i f g j sq
  exact pushStable (U := 𝟭 _) seqConcrete seqPowers seqFree seqGenerators.some sq (seqSquare sq.w)

theorem orthProper : leftProper orth.{u} restriction := by
  have := orthLimits.{u}
  intro A B X Y i f g j sq
  exact pushStable (U := restriction) orthConcrete orthPowers orthFree orthGenerators.some sq
    (orthSquare sq.w)

end ConcreteCones
section Detection
open JointTopology.Homotopy P202Specs.Topology P202.Topology.DiskCylinder
variable {V Z : BasedSpace.{u}} {p : BasedMap V Z}

def fiberFill (p : BasedMap V Z) : Prop :=
  ∀ m (a : C(↥(CubeBoundary m),V)), (∀ x, p (a x) = Z.point) →
    ∃ l : C(Disk m,V), (∀ x : CubeBoundary m, l x.val = a x) ∧ ∀ x, p (l x) = Z.point

open private vertex vertexSurj from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LevelModel
open P202.Topology DiskBoundaryFilling

theorem boundaryTransport (hp : serre p.hom) {n : ℕ}
    (a : C(↥(CubeBoundary n),V)) (d : C(↥(CubeBoundary n) × I,Z))
    (h : ∀ x, p (a x) = d (x,0)) :
    ∃ l : C(↥(CubeBoundary n) × I,V), (∀ x, l (x,0) = a x) ∧ ∀ z, p (l z) = d z := by
  classical
  have path (x) : ∃ l : C(I,V), l 0 = a x ∧ ∀ t, p (l t) = d (x,t) := by
    obtain ⟨l,hl,hr⟩ := hp 0 (ContinuousMap.const _ (a x))
      ⟨fun z => d (x,z.2),d.continuous.comp (continuous_const.prodMk continuous_snd)⟩
      (ContinuousMap.ext fun _ => h x)
    exact ⟨⟨fun t => l ((0 : Disk 0),t),l.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      DFunLike.congr_fun hl (0 : Disk 0),fun t => DFunLike.congr_fun hr ((0 : Disk 0),t)⟩
  match n with
  | 0 =>
    have : IsEmpty ↥(CubeBoundary 0) := ⟨fun x => Fin.elim0 x.property.choose⟩
    exact ⟨ContinuousMap.const _ V.point,fun x => isEmptyElim x,fun z => isEmptyElim z.1⟩
  | 1 =>
    have : Finite ↥(CubeBoundary 1) := Finite.of_surjective vertex vertexSurj
    choose l hl hr using path
    exact ⟨⟨fun z => l z.1 z.2,continuous_prod_of_discrete_left.mpr fun x => (l x).continuous⟩,
      hl,fun z => hr _ _⟩
  | m+2 =>
    let Q := cubeSpherePresentation m
    obtain ⟨e,he⟩ := DiskCube.exists_pair_homeomorph (m+2)
    let r : C(UnitSphere (m+2),↥(CubeBoundary (m+2))) :=
      ⟨fun z => ⟨e.symm (sphereInDisk z),(he _).mpr (by rw [e.apply_symm_apply]; exact sphereInDisk_mem z)⟩,
        (e.symm.continuous.comp continuous_sphereInDisk).subtype_mk _⟩
    have sur : Function.Surjective r := by
      intro x
      let y : UnitSphere (m+2) := ⟨(e x.val).val,mem_sphere_zero_iff_norm.mpr
        ((he _).mp x.property)⟩
      exact ⟨y,Subtype.ext (e.symm_apply_apply x.val)⟩
    let q := r.comp Q.map
    obtain ⟨b,hb,hr⟩ := path (r Q.pole)
    let k : Disk 0 := 0
    obtain ⟨u,us,ub,up⟩ := cylBox' 0 (m+1) hp
      ⟨fun z => b z.1.2,b.continuous.comp continuous_fst.snd⟩
      ⟨fun z => a (q z.2),a.continuous.comp (q.continuous.comp continuous_snd)⟩
      ⟨fun z => d (q z.2,z.1.2),d.continuous.comp
        ((q.continuous.comp continuous_snd).prodMk continuous_fst.snd)⟩
      (fun _ y => h (q y))
      (fun _ y => hb.trans (congrArg (fun s => a (r s)) (Q.boundary _ y.property).symm))
      (fun x y => (hr x.2).trans
        (congrArg (fun s => d (r s,x.2)) (Q.boundary _ y.property).symm))
    let v : C(Disk (m+1) × I,V) :=
      ⟨fun z => u ((k,z.2),z.1),u.continuous.comp
        ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)⟩
    let t : C(Disk (m+1) × I,↥(CubeBoundary (m+2)) × I) :=
      ⟨fun z => (q z.1,z.2),(q.continuous.comp continuous_fst).prodMk continuous_snd⟩
    have ht : Topology.IsQuotientMap t :=
      .of_surjective_continuous (fun z => by
        obtain ⟨x,hx⟩ := (sur.comp Q.surjective) z.1
        exact ⟨(x,z.2),Prod.ext hx rfl⟩) t.continuous
    have fact : Function.FactorsThrough v t := by
      rintro ⟨x,s⟩ ⟨y,t'⟩ e'
      obtain ⟨hx,hs⟩ := Prod.mk.inj (show (q x,s) = (q y,t') from e')
      subst t'
      have hh : Q.map x = Q.map y :=
        Subtype.ext (congrArg (fun v : ClosedDisk (m+2) => v.val) (e.symm.injective (congrArg Subtype.val hx)))
      rcases Q.fibers x y hh with rfl|⟨h₁,h₂⟩
      · rfl
      · exact (us (k,s) ⟨x,h₁⟩).trans (us (k,s) ⟨y,h₂⟩).symm
    let l := ht.lift v fact
    have el (x) (s) : l (q x,s) = v (x,s) := DFunLike.congr_fun (ht.lift_comp v fact) (x,s)
    refine ⟨l,?_,?_⟩
    · intro x
      obtain ⟨y,rfl⟩ := (show Function.Surjective q from sur.comp Q.surjective) x
      exact (el y 0).trans (ub k y)
    · rintro ⟨x,s⟩
      obtain ⟨y,rfl⟩ := (show Function.Surjective q from sur.comp Q.surjective) x
      exact (congrArg p (el y s)).trans (DFunLike.congr_fun up ((k,s),y))

/-- A Serre fibration acyclic over the basepoint lifts a disk whose image
contains that point. Transport the boundary to the fiber and then back. -/
theorem basedFill (hp : serre p.hom) (h : fiberFill p) {n : ℕ}
    (a : C(↥(CubeBoundary n),V)) (b : C(Disk n,Z))
    (w : ∀ x : CubeBoundary n, p (a x) = b x.val) (hb : b 0 = Z.point) :
    ∃ l : C(Disk n,V), (∀ x : CubeBoundary n, l x.val = a x) ∧ ∀ x, p (l x) = b x := by
  let F : C(Disk n × I,Z) := ⟨fun z => b (fun i => z.2 * z.1 i),
    b.continuous.comp (continuous_pi fun i => continuous_snd.mul
      ((continuous_apply i).comp continuous_fst))⟩
  have e₀ (x) : F (x,0) = Z.point := by
    change b (fun i => (0 : I) * x i) = _
    simp only [zero_mul]
    exact hb
  have e₁ (x) : F (x,1) = b x := by
    change b (fun i => (1 : I) * x i) = _
    simp only [one_mul]
  let d : C(↥(CubeBoundary n) × I,Z) :=
    ⟨fun z => F (z.1.val,unitInterval.symm z.2),
      F.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (by fun_prop))⟩
  have hd := boundaryTransport hp a d (fun x => (w x).trans (by
    change b x.val = F (x.val,unitInterval.symm 0)
    rw [unitInterval.symm_zero,e₁]))
  obtain ⟨l,hl,hlp⟩ := hd
  obtain ⟨k,hk,hkp⟩ := h n ⟨fun x => l (x,1),l.continuous.comp
    (continuous_id.prodMk continuous_const)⟩ (fun x => (hlp (x,1)).trans
      (by change F (x.val,unitInterval.symm 1) = _; rw [unitInterval.symm_one,e₀]))
  let z : Disk 0 := 0
  obtain ⟨u,hu,_,hu'⟩ := cylBox' 0 n hp
    ⟨fun r => l (r.2,unitInterval.symm r.1.2),l.continuous.comp
      (continuous_snd.prodMk (by fun_prop))⟩
    ⟨fun r => k r.2,k.continuous.comp continuous_snd⟩
    ⟨fun r => F (r.2,r.1.2),F.continuous.comp (continuous_snd.prodMk continuous_fst.snd)⟩
    (fun _ y => (hkp y).trans (e₀ y).symm)
    (by intro x y; change l (y,unitInterval.symm 0) = k y.val; rw [unitInterval.symm_zero]; exact (hk y).symm)
    (by intro x y; refine (hlp (y,unitInterval.symm x.2)).trans ?_
        change F (y.val,unitInterval.symm (unitInterval.symm x.2)) = _
        rw [unitInterval.symm_symm]; rfl)
  refine ⟨⟨fun x => u ((z,1),x),u.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => (hu (z,1) x).trans ?_,fun x => (DFunLike.congr_fun hu' ((z,1),x)).trans (e₁ _)⟩
  change l (x,unitInterval.symm 1) = _
  rw [unitInterval.symm_one,hl]
theorem basedLoopLift (hp : serre p.hom) (h : fiberFill p) {n : ℕ}
    (a : C(↥(CubeBoundary n),loops V)) (b : C(Disk n,loops Z))
    (w : ∀ (x : CubeBoundary n) t, p (asPath (a x) t) = asPath (b x.val) t) :
    ∃ l : C(Disk n,loops V), (∀ x : CubeBoundary n, l x.val = a x) ∧
      ∀ x t, p (asPath (l x) t) = asPath (b x) t := by
  classical
  let e := cubeSucc n
  let B : C(Disk (n+1),Z) := ⟨fun z => asPath (b (e z).1) (e z).2,
    (continuous_induced_dom.comp (b.continuous.comp e.continuous.fst)).eval e.continuous.snd⟩
  let F (z : Disk n × I) := if h : z.1 ∈ CubeBoundary n then
    asPath (a ⟨z.1,h⟩) z.2 else V.point
  have edge (x : CubeBoundary n) (t) : F (x.val,t) = asPath (a x) t :=
    dite_eq_left x.property
  have ends (z : Disk n × I) (hz : z.2 = 0 ∨ z.2 = 1) : F z = V.point := by
    unfold F
    split
    · rcases hz with h|h
      · rw [h]; exact (asPath _).source
      · rw [h]; exact (asPath _).target
    · rfl
  have hc : ContinuousOn F {z | z.1 ∈ CubeBoundary n ∨ z.2 = 0 ∨ z.2 = 1} := by
    apply ContinuousOn.union_of_isClosed (s := {z : Disk n × I | z.1 ∈ CubeBoundary n})
      (t := {z : Disk n × I | z.2 = 0 ∨ z.2 = 1})
    · rw [continuousOn_iff_continuous_domRestrict]
      apply ((continuous_induced_dom.comp (a.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun x => x.property)))).eval
          (continuous_snd.comp continuous_subtype_val)).congr
      intro z
      exact (edge ⟨_,z.property⟩ z.val.2).symm
    · exact continuous_const.continuousOn.congr ends
    · exact (closedBoundary n).preimage continuous_fst
    · exact (isClosed_eq continuous_snd continuous_const).union
        (isClosed_eq continuous_snd continuous_const)
  let A : C(↥(CubeBoundary (n+1)),V) :=
    ⟨fun z => F (e z.val),hc.comp_continuous (e.continuous.comp continuous_subtype_val)
      (fun z => (cubeSucc_boundary n _).mp z.property)⟩
  obtain ⟨k,hk,he⟩ := basedFill hp h A B (by
    intro x
    change p (F (e x.val)) = asPath (b (e x.val).1) (e x.val).2
    rcases (cubeSucc_boundary n _).mp x.property with hx|hx
    · exact (congrArg p (edge ⟨_,hx⟩ _)).trans (w _ _)
    · rw [ends _ hx,p.point_eq]
      rcases hx with h|h
      · rw [h]; exact (asPath _).source.symm
      · rw [h]; exact (asPath _).target.symm) (by exact (asPath _).source)
  have ek (z : Disk n × I) (hz : z.1 ∈ CubeBoundary n ∨ z.2 = 0 ∨ z.2 = 1) :
      k (e.symm z) = F z := by
    have h' : e.symm z ∈ CubeBoundary (n+1) := (cubeSucc_boundary n _).mpr (by
      change (e (e.symm z)).1 ∈ _ ∨ (e (e.symm z)).2 = 0 ∨ (e (e.symm z)).2 = 1
      rwa [e.apply_symm_apply])
    exact (hk ⟨_,h'⟩).trans (congrArg F (e.apply_symm_apply z))
  let K := k.comp (⟨e.symm,e.symm.continuous⟩ : C(Disk n × I,Disk (n+1)))
  let l : C(Disk n,loops V) := ⟨fun x => ⟨K.curry x,
    (ek (x,0) (.inr (.inl rfl))).trans (ends _ (.inl rfl)),
    (ek (x,1) (.inr (.inr rfl))).trans (ends _ (.inr rfl))⟩,
    continuous_induced_rng.mpr K.curry.continuous⟩
  exact ⟨l,fun x => loop_ext (fun t => (ek (x.val,t) (.inl x.property)).trans (edge x t)),
    fun x t => (he (e.symm (x,t))).trans (congrArg
      (fun z : Disk n × I => asPath (b z.1) z.2) (e.apply_symm_apply (x,t)))⟩
attribute [local instance] bdCompact bdHaus bdFirst diskCompact diskHaus diskFirst

variable {X Y : D}

theorem cylinderRetract {i : A ⟶ B} (C : StableModelSpec.Cylinder E (A := A) (B := B) i) :
    ∃ r : C.obj ⟶ B, C.leg ≫ r = 𝟙 _ ∧ C.inc ≫ r = i := by
  obtain ⟨a,ha,_⟩ := C.interval.universal B (fun _ => i)
    (fun k => (E.map i k).hom.continuous.comp continuous_fst)
  have e : i ≫ 𝟙 B = C.interval.tag 0 ≫ a := by rw [ha,Category.comp_id]
  exact ⟨C.square.desc _ _ e,C.square.inl_desc _ _ _,by
    rw [StableModelSpec.Cylinder.inc,Category.assoc,C.square.inr_desc,ha]⟩

theorem rightDisk (c : Concrete (underlying U)) (W : Powers (underlying U))
    (G : Generators (underlying U) U) {p : X ⟶ Y} (hp : (arrows G).rlp p)
    (n m : ℕ) (h : fiberFill ((U.map p).hom.level (n+1))) :
    lifts (bd m) ((U.map p).hom.level n).hom := by
  let L := G.lambda n
  let C := G.cylinder n
  let H := mapping c
  obtain ⟨r,hr,hr'⟩ := cylinderRetract C
  intro a b e
  obtain ⟨x,hx,ex⟩ := pointFamily c W L X (bd m).src a
  obtain ⟨y,hy,ey⟩ := pointFamily c W L Y (bd m).tgt b
  have w (z : (bd m).src) : x z ≫ p = y ((bd m).inc z) := by
    apply (L.point _).injective
    rw [L.naturalPoint,ex,ey]
    exact DFunLike.congr_fun e z
  let a' := (adjoint ((U.obj X).obj.structureMap n)).hom.comp a
  let b' := (adjoint ((U.obj Y).obj.structureMap n)).hom.comp b
  have ax (z : (bd m).src) : L.loop X (L.map ≫ x z) = a' z := by rw [L.adj,ex]; rfl
  have by' (z : (bd m).tgt) : L.loop Y (L.map ≫ y z) = b' z := by rw [L.adj,ey]; rfl
  obtain ⟨l,hl,hlp⟩ := basedLoopLift (n := m) (levelFib G p hp (n+1)) h a' b' (by
    intro z t
    erw [← ax z,← by' ((bd m).inc z),← L.naturalLoop,Category.assoc,w]; rfl)
  obtain ⟨k,hk,ek⟩ := loopFamily c W L X (Disk m) l
  have preR {K : Type} [TopologicalSpace K] {Z : D} (f : K → (L.B ⟶ Z))
      (hf : family (underlying U) f) : family (underlying U) (fun z => r ≫ f z) := by
    intro j
    apply ((hf j).comp ((((underlying U).map r j).hom.continuous.comp continuous_fst).prodMk
      continuous_snd)).congr
    intro z
    rw [Levels.comp]
    rfl
  obtain ⟨F,hF,h₁,_,h₂⟩ := ((rightIff G p).mp hp).2 n m _ k _ (preR x hx) hk (preR y hy)
    (by
      intro z
      rw [← Category.assoc,hr']
      apply (L.loop _).injective
      apply loop_ext
      intro t
      erw [L.naturalLoop,ek,by']
      exact hlp z t)
    (by
      intro z
      rw [← Category.assoc,hr']
      apply (L.loop _).injective
      exact (ax z).trans ((hl z).symm.trans (ek _).symm))
    (by intro z; rw [Category.assoc,w])
  let g := fun z => C.leg ≫ F z
  have hg : family (underlying U) g := by
    intro j
    apply ((hF j).comp ((((underlying U).map C.leg j).hom.continuous.comp continuous_fst).prodMk
      continuous_snd)).congr
    intro z
    unfold g
    rw [Levels.comp]
    rfl
  refine ⟨(evalPoint H L X).comp ⟨g,(familyContinuous H g).mpr hg⟩,?_,?_⟩
  · apply ContinuousMap.ext
    intro z
    change L.point X (C.leg ≫ F _) = a z
    rw [h₁,← Category.assoc,hr,Category.id_comp,ex]
  · apply ContinuousMap.ext
    intro z
    change (U.map p).hom.level n (L.point X (C.leg ≫ F z)) = b z
    rw [← L.naturalPoint,Category.assoc,h₂,← Category.assoc,hr,Category.id_comp,ey]
theorem fiberFromPullback (c : Concrete E) (free : hasBasedFree E)
    {P T : D} {p : X ⟶ Y} {g : P ⟶ X} {q : P ⟶ T} {z : T ⟶ Y}
    (sq : IsPullback g q p z) (hT : IsTerminal T)
    (hz : ∀ m x, E.map z m x = (E.obj Y m).point) (hq : (fib E ⊓ weak E) q)
    (m : ℕ) : fiberFill (E.map p m) := by
  intro n a ha
  let F := boundaries free m n
  obtain ⟨u,hu⟩ := (F.left.universal X).2 a
  change evalGen F.left u = a at hu
  have e : u ≫ p = hT.from F.left.obj ≫ z := by
    apply (F.left.universal Y).1
    change evalGen _ _ = evalGen _ _
    rw [evalPost,hu,evalPost]
    exact ContinuousMap.ext fun k => (ha k).trans (hz _ _).symm
  let v := sq.lift _ _ e
  have vg : v ≫ g = u := sq.lift_fst _ _ _
  have w : CommSq v F.arrow q (hT.from F.right.obj) := ⟨hT.hom_ext _ _⟩
  have := (liftFree F q).mpr (diskTest c hq m n)
  refine ⟨evalGen F.right (w.lift ≫ g),?_,?_⟩
  · have h : (evalGen F.right (w.lift ≫ g)).comp (bd n).inc = a := by
      rw [← evalPre F,← Category.assoc,w.fac_left,vg,hu]
    exact DFunLike.congr_fun h
  · intro x
    have h : (E.map p m).hom.comp (evalGen F.right (w.lift ≫ g)) =
        (E.map z m).hom.comp (evalGen F.right (w.lift ≫ q)) := by
      rw [← evalPost,← evalPost,Category.assoc,Category.assoc,sq.w]
    exact (DFunLike.congr_fun h x).trans (hz _ _)

def StableFiber (E : Levels D) (U : D ⥤ Seq.{u}) : Prop :=
  ∀ {X Y P T : D} {p : X ⟶ Y} {g : P ⟶ X} {q : P ⟶ T} {z : T ⟶ Y},
    IsPullback g q p z → IsTerminal T → fib E p → stable U p → stable U q

theorem detectFromFiber [HasLimitsOfSize.{u,u} D] [HasColimitsOfSize.{u,u} D]
    (c : Concrete (underlying U)) (W : Powers (underlying U)) (free : hasBasedFree (underlying U))
    (G : Generators (underlying U) U) (fs : StableFiber (underlying U) U) :
    AcyclicRight G := by
  intro X Y p hp
  have hf := levelFib G p hp.1
  obtain ⟨z,hz⟩ := c.zero (⊤_ D) Y
  let q := pullback.snd p z
  have sq := IsPullback.of_hasPullback p z
  have hq : (arrows G).rlp q := of_isPullback sq hp.1
  have ht := (fibrantIff c W free G terminalIsTerminal (𝟙 (⊤_ D))).mp
    (rlp_of_isIso _ _)
  have ho := (fibrantIff c W free G terminalIsTerminal q).mp hq
  have hw : weak (underlying U) q := (omegaStableEquivalence_iff_levelWeakEquivalence
    (U.map q) ho ht).mp (fs sq terminalIsTerminal hf hp.2)
  have fill := fiberFromPullback c free sq terminalIsTerminal hz ⟨levelFib G q hq,hw⟩
  exact ⟨hf,fun n => weakOfBoundary (fun m => rightDisk c W G hp.1 n m (fill _))⟩
end Detection
end IndexGeometry.TOP05.StableModel

open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open scoped unitInterval Topology.Homotopy
namespace IndexGeometry.TOP05.StableModel
open OrthogonalSpec LevelSpec StableModelSpec LevelModel
universe u

namespace Cubes
variable {E F : Spectrum.{u}} {n d : ℕ}

def advance (E : Spectrum.{u}) (n : ℕ) {d : ℕ} (a : CubicalLoop d (E.stage n)) :=
  mapLoop (E.structureMap n) (suspendLoop a)

theorem advanceMap (p : E ⟶ F) (n : ℕ) {d} (a : CubicalLoop d (E.stage n)) :
    advance F n (mapLoop (p.level n) a) =
      mapLoop (p.level (n+1)) (advance E n a) :=
  GenLoop.ext _ _ fun _ => (p.commute _ _ _).symm

/-- A property holds after finitely many structure maps applied to suspended cubes. -/
inductive Later (E : Spectrum.{u}) (P : ∀ n d, CubicalLoop d (E.stage n) → Prop) :
    ∀ {n d : ℕ}, CubicalLoop d (E.stage n) → Prop
  | now {n d : ℕ} {a : CubicalLoop d (E.stage n)} (h : P n d a) : Later E P a
  | step {n d : ℕ} {a : CubicalLoop d (E.stage n)} (h : Later E P (advance E n a)) : Later E P a

abbrev LoopAt (E : Spectrum.{u}) (j : ℤ) (m : ℕ) :=
  CubicalLoop (excessDegree j + m + 2) (E.stage (tailStart j + m))

def cl {E : Spectrum.{u}} {j : ℤ} {m : ℕ} (a : LoopAt E j m) :
    (stablePiDiagram E j).obj m := Quotient.mk' a

theorem clNext {j : ℤ} {m : ℕ} (a : LoopAt E j m) :
    (stablePiDiagram E j).map (homOfLE (Nat.le_succ m)) (cl (E := E) (j := j) (m := m) a) =
      cl (E := E) (j := j) (m := m+1) (advance E _ a) := by
  unfold stablePiDiagram
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

theorem laterOfStage (P : ∀ n d, CubicalLoop d (E.stage n) → Prop)
    (j : ℤ) (m : ℕ) (a : LoopAt E j m) (k : ℕ) (s : m ⟶ k)
    (h : ∀ b : LoopAt E j k, cl (E := E) (j := j) (m := k) b =
      (stablePiDiagram E j).map s (cl (E := E) (j := j) (m := m) a) →
      Later E P (n := tailStart j + k) b) : Later E P (n := tailStart j + m) a := by
  have hmk := leOfHom s
  induction k, hmk using Nat.le_induction with
  | base =>
    apply h
    rw [Subsingleton.elim s (𝟙 _),CategoryTheory.Functor.map_id]
    rfl
  | succ k hk ih =>
    refine ih (homOfLE hk) (fun b hb => .step (h (advance E _ b) ?_))
    rw [← clNext b,hb,← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl

def Hits (p : E ⟶ F) (n d : ℕ) (a : CubicalLoop d (F.stage n)) : Prop :=
  ∃ b : CubicalLoop d (E.stage n), GenLoop.Homotopic (mapLoop (p.level n) b) a

def Null (E : Spectrum.{u}) (n d : ℕ) (a : CubicalLoop d (E.stage n)) : Prop :=
  GenLoop.Homotopic a GenLoop.const

local instance : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
  preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u, u} _

theorem laterHitAt {p : E ⟶ F} (hp : stableEquivalence p)
    (j : ℤ) (m : ℕ) (a : LoopAt F j m) :
    Later F (Hits p) (n := tailStart j + m) a := by
  let A := stablePiDiagram E j
  let B := stablePiDiagram F j
  let f := stablePiNatTrans p j
  let x : B.obj m := Quotient.mk' a
  obtain ⟨y,hy⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (hp j)).2 (colimit.ι B m x)
  obtain ⟨l,z,rfl⟩ := Concrete.colimit_exists_rep A y
  change colimMap f (colimit.ι A l z) = _ at hy
  rw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply] at hy
  obtain ⟨k,t,s,h⟩ := Concrete.colimit_exists_of_rep_eq B (f.app l z) x hy
  refine laterOfStage _ j m a k s (fun b hb => .now ?_)
  have eq : f.app k (A.map t z) = cl (E := F) (j := j) (m := k) b := by
    erw [← ConcreteCategory.comp_apply,f.naturality,ConcreteCategory.comp_apply,h]
    exact hb.symm
  generalize A.map t z = v at eq
  obtain ⟨v⟩ := v
  exact ⟨v,Quotient.exact eq⟩

theorem laterNullAt {p : E ⟶ F} (hp : stableEquivalence p)
    (j : ℤ) (m : ℕ) (a : LoopAt E j m)
    (h : GenLoop.Homotopic (mapLoop (p.level (tailStart j + m)) a) GenLoop.const) :
    Later E (Null E) (n := tailStart j + m) a := by
  let A := stablePiDiagram E j
  let f := stablePiNatTrans p j
  let x : A.obj m := Quotient.mk' a
  have hz : f.app m x = 0 := Quotient.sound h
  have eq : colimit.ι A m x = colimit.ι A m 0 := by
    apply ((ConcreteCategory.isIso_iff_bijective _).mp (hp j)).1
    change colimMap f _ = colimMap f _
    erw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply,hz,map_zero,
      map_zero,map_zero]
  obtain ⟨k,s,t,hk⟩ := Concrete.colimit_exists_of_rep_eq A x 0 eq
  refine laterOfStage _ j m a k s (fun b hb => .now ?_)
  rw [map_zero] at hk
  exact Quotient.exact (hb.trans hk)


theorem tail (n d : ℕ) (hd : 2 ≤ d) :
    ∃ j m, n = tailStart j + m ∧ d = excessDegree j + m + 2 := by
  refine ⟨(d : ℤ) - n, n - tailStart ((d : ℤ) - n),?_⟩
  unfold tailStart excessDegree
  omega

theorem laterHit {p : E ⟶ F} (hp : stableEquivalence p) {n d : ℕ}
    (a : CubicalLoop d (F.stage n)) (hd : 2 ≤ d) : Later F (Hits p) a := by
  obtain ⟨j,m,rfl,rfl⟩ := tail n d hd
  exact laterHitAt hp j m a

theorem laterNull {p : E ⟶ F} (hp : stableEquivalence p) {n d : ℕ}
    (a : CubicalLoop d (E.stage n)) (hd : 2 ≤ d)
    (h : GenLoop.Homotopic (mapLoop (p.level n) a) GenLoop.const) :
    Later E (Null E) a := by
  obtain ⟨j,m,rfl,rfl⟩ := tail n d hd
  exact laterNullAt hp j m a h

theorem toStage {P : ∀ n d, CubicalLoop d (E.stage n) → Prop}
    {a : CubicalLoop d (E.stage n)} (h : Later E P a) (j : ℤ)
    (m : ℕ) (b : LoopAt E j m) (hn : n = tailStart j + m)
    (hd : d = excessDegree j + m + 2) (he : HEq a b) :
    ∃ (k : ℕ) (c : LoopAt E j k), P (tailStart j + k) _ c ∧
      colimit.ι (stablePiDiagram E j) k (cl (E := E) (j := j) (m := k) c) =
      colimit.ι (stablePiDiagram E j) m (cl (E := E) (j := j) (m := m) b) := by
  induction h generalizing m with
  | @now n d a h =>
    subst n d
    have hEq := eq_of_heq he
    subst b
    exact ⟨m,a,h,rfl⟩
  | @step n d a _ ih =>
    subst n d
    have hEq := eq_of_heq he
    subst b
    obtain ⟨k,c,hc,hk⟩ := ih (m+1) (advance E _ a) rfl rfl HEq.rfl
    refine ⟨k,c,hc,hk.trans ?_⟩
    rw [← clNext a,← ConcreteCategory.comp_apply,colimit.w]

theorem stableOfLater (p : E ⟶ F)
    (sur : ∀ n d (a : CubicalLoop d (F.stage n)), 2 ≤ d → Later F (Hits p) a)
    (inj : ∀ n d (a : CubicalLoop d (E.stage n)), 2 ≤ d →
      GenLoop.Homotopic (mapLoop (p.level n) a) GenLoop.const → Later E (Null E) a) :
    stableEquivalence p := by
  intro j
  let A := stablePiDiagram E j
  let B := stablePiDiagram F j
  let f := stablePiNatTrans p j
  change IsIso (colimMap f)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨m,x,rfl⟩ := Concrete.colimit_exists_rep A x
    rw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply] at hx
    have eq : colimit.ι B m (f.app m x) = colimit.ι B m 0 := by rwa [map_zero]
    obtain ⟨k,s,t,hk⟩ := Concrete.colimit_exists_of_rep_eq B (f.app m x) 0 eq
    have hz : f.app k (A.map s x) = 0 := by
      erw [← ConcreteCategory.comp_apply,f.naturality,ConcreteCategory.comp_apply,hk,map_zero]
    rw [← colimit.w A s,ConcreteCategory.comp_apply]
    generalize A.map s x = y at hz ⊢
    obtain ⟨b⟩ := y
    obtain ⟨l,c,hc,hl⟩ := toStage (inj (tailStart j + k) _ b (by omega)
      (Quotient.exact hz)) j k b rfl rfl HEq.rfl
    have h0 : cl (E := E) (j := j) (m := l) c = 0 := Quotient.sound hc
    rw [h0,map_zero] at hl
    exact hl.symm
  · intro x
    obtain ⟨m,⟨a⟩,rfl⟩ := Concrete.colimit_exists_rep B x
    obtain ⟨k,b,⟨y,hy⟩,hb⟩ := toStage (sur (tailStart j + m) _ a (by omega)) j m a rfl rfl HEq.rfl
    refine ⟨colimit.ι A k (Quotient.mk' y),?_⟩
    erw [← ConcreteCategory.comp_apply,ι_colimMap,ConcreteCategory.comp_apply]
    have hy' : f.app k (cl (E := E) (j := j) (m := k) y) = cl (E := F) (j := j) (m := k) b := Quotient.sound hy
    exact (congrArg (colimit.ι B k) hy').trans hb

open P202Specs.Topology P202.Topology.DiskCylinder
variable {V Z : BasedSpace.{u}}

abbrev ToZero {V : BasedSpace.{u}} {d : ℕ} (a : CubicalLoop d V) :=
  Path a GenLoop.const

theorem evalCont {K : Type*} [TopologicalSpace K]
    {a : K → CubicalLoop d V} (h : Continuous a) {x : K → Disk d} (hx : Continuous x) :
    Continuous (fun z => a z (x z)) :=
  (continuous_subtype_val.comp h).eval hx

theorem cubesCont {K : Type*} [TopologicalSpace K] {a : K → CubicalLoop d V}
    (h : Continuous (fun z : K × Disk d => a z.1 z.2)) : Continuous a :=
  continuous_induced_rng.mpr (ContinuousMap.continuous_of_continuous_uncurry _ h)

theorem pathIff {a b : CubicalLoop d V} : GenLoop.Homotopic a b ↔ Nonempty (Path a b) := by
  constructor
  · rintro ⟨H⟩
    refine ⟨{
      toFun := fun t => ⟨H.toHomotopy.curry t,fun z h =>
        (H.eq_fst t h).trans (a.property z h)⟩
      continuous_toFun := continuous_induced_rng.mpr H.toHomotopy.curry.continuous
      source' := GenLoop.ext _ _ H.apply_zero
      target' := GenLoop.ext _ _ H.apply_one }⟩
  · rintro ⟨p⟩
    exact ⟨{
      toFun := fun z => p z.1 z.2
      continuous_toFun := evalCont (p.continuous.comp continuous_fst) continuous_snd
      map_zero_left := fun x => DFunLike.congr_fun p.source x
      map_one_left := fun x => DFunLike.congr_fun p.target x
      prop' := fun t x hx => ((p t).property x hx).trans (a.property x hx).symm }⟩

theorem mapConst (f : BasedMap V Z) : mapLoop f (GenLoop.const : CubicalLoop d V) = GenLoop.const :=
  GenLoop.ext _ _ fun _ => f.point_eq

theorem advConst (E : Spectrum.{u}) (n d : ℕ) :
    advance E n (GenLoop.const : CubicalLoop d (E.stage n)) = GenLoop.const := by
  apply GenLoop.ext
  intro x
  exact (congrArg (E.structureMap n) (suspMk_eq_point (.inr (.inr rfl)))).trans
    (E.structureMap n).point_eq

theorem mapC (f : BasedMap V Z) : Continuous (mapLoop f (n := d)) :=
  cubesCont (f.hom.continuous.comp (evalCont continuous_fst continuous_snd))

theorem advanceC (E : Spectrum.{u}) (n d : ℕ) : Continuous (advance E n (d := d)) :=
  cubesCont ((E.structureMap n).hom.continuous.comp ((continuous_suspMk (E.stage n)).comp
    (((continuous_apply (Fin.last d)).comp continuous_snd).prodMk
      (evalCont continuous_fst ((continuous_init d).comp continuous_snd)))))

def project {a : CubicalLoop d V} {b : CubicalLoop d Z} (f : BasedMap V Z)
    (e : mapLoop f a = b) (H : ToZero a) : ToZero b :=
  (H.map (mapC f)).cast e.symm (mapConst f).symm

def next {a : CubicalLoop d (E.stage n)} (H : ToZero a) : ToZero (advance E n a) :=
  (H.map (advanceC E n d)).cast rfl (advConst E n d).symm

def enc (H : ToZero (GenLoop.const : CubicalLoop d V)) : CubicalLoop (d+1) V :=
  ⟨⟨fun x => H ((cubeSucc d x).2) (cubeSucc d x).1,
    evalCont (H.continuous.comp (cubeSucc d).continuous.snd) (cubeSucc d).continuous.fst⟩,
    fun x hx => by
      change H (cubeSucc d x).2 (cubeSucc d x).1 = _
      rcases (cubeSucc_boundary d x).mp hx with h|h|h
      · exact (H _).property _ h
      · rw [h,H.source]; rfl
      · rw [h,H.target]; rfl⟩

def dec (a : CubicalLoop (d+1) V) : ToZero (GenLoop.const : CubicalLoop d V) where
  toFun t := ⟨⟨fun x => a ((cubeSucc d).symm (x,t)),a.val.continuous.comp
    ((cubeSucc d).symm.continuous.comp (continuous_id.prodMk continuous_const))⟩,
    fun _ hx => a.property _ ((cubeSucc_boundary d _).mpr (.inl hx))⟩
  continuous_toFun := cubesCont (a.val.continuous.comp
    ((cubeSucc d).symm.continuous.comp continuous_swap))
  source' := GenLoop.ext _ _ fun _ => a.property _ ((cubeSucc_boundary d _).mpr (.inr (.inl rfl)))
  target' := GenLoop.ext _ _ fun _ => a.property _ ((cubeSucc_boundary d _).mpr (.inr (.inr rfl)))

theorem decodeH {a b : CubicalLoop (d+1) V} (h : GenLoop.Homotopic a b) :
    (dec a).Homotopic (dec b) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun z => dec (d := d) (V := V) ⟨H.toHomotopy.curry z.1,
      fun x hx => (H.eq_fst _ hx).trans (a.property x hx)⟩ z.2
    continuous_toFun := cubesCont (H.continuous.comp
      (continuous_fst.fst.prodMk ((cubeSucc d).symm.continuous.comp
        (continuous_snd.prodMk continuous_fst.snd))))
    map_zero_left := fun t => GenLoop.ext _ _ fun x => H.apply_zero _
    map_one_left := fun t => GenLoop.ext _ _ fun x => H.apply_one _
    prop' := by
      rintro s t (h|h)
      · change t = 0 at h
        subst t
        exact (dec _).source.trans (dec a).source.symm
      · change t = 1 at h
        subst t
        exact (dec _).target.trans (dec a).target.symm }⟩


theorem encNext {a : CubicalLoop d (E.stage n)} (H K : ToZero a) :
    advance E n (enc (H.symm.trans K)) =
      enc ((next H).symm.trans (next K)) := by
  apply GenLoop.ext
  intro x
  change E.structureMap n (suspMk _ (x (Fin.last _))
    ((H.symm.trans K) (Fin.init x 0) (cubeSucc d (Fin.init x)).1)) =
      ((next H).symm.trans (next K)) (x 0) (cubeSucc (d+1) x).1
  have e : Fin.init x 0 = x 0 := rfl
  rw [Path.trans_apply,Path.trans_apply,e]
  split <;> rfl

theorem adjust {a : CubicalLoop d V} {b : CubicalLoop d Z} {f : BasedMap V Z}
    (e : mapLoop f a = b) (H : ToZero a) (K : ToZero b)
    (h : ∃ v : CubicalLoop (d+1) V, GenLoop.Homotopic (mapLoop f v)
      (enc ((project f e H).symm.trans K))) :
    ∃ L : ToZero a, (project f e L).Homotopic K := by
  obtain ⟨v,hv⟩ := h
  refine ⟨H.trans (dec v),?_⟩
  have hh : (project f e (H.trans (dec v))) =
      (project f e H).trans (dec (mapLoop f v)) := by
    unfold project
    rw [Path.map_trans]
    rfl
  rw [hh]
  let P := project f e H
  have hd : (dec (mapLoop f v)).Homotopic (P.symm.trans K) := decodeH hv
  exact ((Path.Homotopic.refl P).hcomp hd).trans
    ((Path.Homotopic.trans_assoc P P.symm K).symm.trans
      (((Path.Homotopic.trans_symm P).hcomp (Path.Homotopic.refl K)).trans
        (Path.Homotopic.refl_trans K)))

theorem nextEq {p : E ⟶ F} {a : CubicalLoop d (E.stage n)} {b : CubicalLoop d (F.stage n)}
    (e : mapLoop (p.level n) a = b) :
    mapLoop (p.level (n+1)) (advance E n a) = advance F n b :=
  (advanceMap p n a).symm.trans (congrArg (advance F n) e)

inductive EventuallyPath (p : E ⟶ F) :
    ∀ {n d : ℕ} {a : CubicalLoop d (E.stage n)} {b : CubicalLoop d (F.stage n)},
      mapLoop (p.level n) a = b → ToZero b → Prop
  | now {n d : ℕ} {a : CubicalLoop d (E.stage n)} {b : CubicalLoop d (F.stage n)}
      {e : mapLoop (p.level n) a = b} {K : ToZero b} (H : ToZero a)
      (h : (project (p.level n) e H).Homotopic K) : EventuallyPath p e K
  | step {n d : ℕ} {a : CubicalLoop d (E.stage n)} {b : CubicalLoop d (F.stage n)}
      {e : mapLoop (p.level n) a = b} {K : ToZero b}
      (h : EventuallyPath p (nextEq e) (next K)) : EventuallyPath p e K

theorem nextProject {p : E ⟶ F} {a : CubicalLoop d (E.stage n)} {b : CubicalLoop d (F.stage n)}
    (e : mapLoop (p.level n) a = b) (H : ToZero a) :
    next (project (p.level n) e H) = project (p.level (n+1)) (nextEq e) (next H) :=
  Path.ext (funext fun t => advanceMap p n (H t))

theorem pathStep {p : E ⟶ F} {z : CubicalLoop d (F.stage n)}
    (h : Later F (Hits p) z) :
    ∀ {l : ℕ} (a : CubicalLoop l (E.stage n)) (b : CubicalLoop l (F.stage n))
      (e : mapLoop (p.level n) a = b) (H : ToZero a) (K : ToZero b),
      d = l+1 → HEq z (enc ((project (p.level n) e H).symm.trans K)) → EventuallyPath p e K := by
  induction h with
  | @now n d z h =>
    intro l a b e H K hd he
    subst d
    have eq := eq_of_heq he
    subst z
    obtain ⟨L,hL⟩ := adjust e H K h
    exact .now L hL
  | @step n d z h ih =>
    intro l a b e H K hd he
    subst d
    have eq := eq_of_heq he
    subst z
    apply EventuallyPath.step
    apply ih _ _ _ (next H) (next K) rfl
    rw [encNext,nextProject]

theorem pathLift {p : E ⟶ F} (hp : stableEquivalence p) {a : CubicalLoop d (E.stage n)}
    (hd : 2 ≤ d) (ha : Later E (Null E) a) :
    ∀ {b : CubicalLoop d (F.stage n)} (e : mapLoop (p.level n) a = b)
      (K : ToZero b), EventuallyPath p e K := by
  induction ha with
  | @now n d a h =>
    intro b e K
    obtain ⟨H⟩ := pathIff.mp h
    exact pathStep (laterHit hp (enc ((project (p.level n) e H).symm.trans K)) (by omega))
      a b e H K rfl HEq.rfl
  | step h ih =>
    intro b e K
    exact .step (ih (by omega) (nextEq e) (next K))

theorem liftDisk {p : BasedMap V Z} (hp : serre p.hom)
    (a : C(Disk d,V)) (F : C(I × Disk d,Z)) (ha : ∀ x, p (a x) = F (0,x))
    (he : ∀ t x, x ∈ CubeBoundary d → F (t,x) = p (a x)) :
    ∃ l : C(I × Disk d,V), (∀ x, l (0,x) = a x) ∧ (∀ t x, p (l (t,x)) = F (t,x)) ∧
      ∀ t x, x ∈ CubeBoundary d → l (t,x) = a x := by
  obtain ⟨l,h₁,h₂,h₃⟩ := cylBox' 0 d hp
    ⟨fun z => a z.2.val,a.continuous.comp (continuous_subtype_val.comp continuous_snd)⟩
    ⟨fun z => a z.2,a.continuous.comp continuous_snd⟩
    ⟨fun z => F (z.1.2,z.2),F.continuous.comp (continuous_fst.snd.prodMk continuous_snd)⟩
    (fun _ y => ha y) (fun _ _ => rfl) (fun x y => (he x.2 _ y.property).symm)
  let k : Disk 0 := 0
  exact ⟨⟨fun z => l ((k,z.1),z.2),l.continuous.comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩,
    fun x => h₂ k x,fun t x => DFunLike.congr_fun h₃ ((k,t),x),
    fun t x hx => h₁ (k,t) ⟨x,hx⟩⟩

theorem liftLoop {p : BasedMap V Z} (hp : serre p.hom)
    (a : CubicalLoop d V) (b : CubicalLoop d Z)
    (h : GenLoop.Homotopic (mapLoop p a) b) :
    ∃ l : CubicalLoop d V, GenLoop.Homotopic a l ∧ mapLoop p l = b := by
  obtain ⟨H⟩ := h
  obtain ⟨L,hL,hp',he⟩ := liftDisk hp a.val H.toHomotopy.toContinuousMap
    (fun x => (H.apply_zero x).symm) (fun t x hx => H.eq_fst t hx)
  let l : CubicalLoop d V := ⟨L.curry 1,fun x hx => (he 1 x hx).trans (a.property _ hx)⟩
  exact ⟨l,⟨⟨⟨L,hL,fun _ => rfl⟩,he⟩⟩,
    GenLoop.ext _ _ fun x => (hp' 1 x).trans (H.apply_one x)⟩

theorem correct {p : BasedMap V Z} (hp : serre p.hom)
    {a : CubicalLoop d V} {b : CubicalLoop d Z} (e : mapLoop p a = b)
    (H : ToZero a) (K : ToZero b) (h : (project p e H).Homotopic K) :
    ∃ L : ToZero a, project p e L = K := by
  obtain ⟨G⟩ := h
  let u := cubeSucc d
  let A : C(Disk (d+1),V) := ⟨fun x => H (u x).2 (u x).1,
    evalCont (H.continuous.comp u.continuous.snd) u.continuous.fst⟩
  let F : C(I × Disk (d+1),Z) := ⟨fun z => G (z.1,(u z.2).2) (u z.2).1,
    evalCont (G.continuous.comp (continuous_fst.prodMk (u.continuous.snd.comp continuous_snd)))
      (u.continuous.fst.comp continuous_snd)⟩
  have h₀ (x) : p (A x) = F (0,x) :=
    DFunLike.congr_fun (G.toHomotopy.apply_zero (u x).2).symm (u x).1
  obtain ⟨l,_,hl,he⟩ := liftDisk hp A F h₀ (by
    intro t x hx
    rw [h₀]
    change G (t,(u x).2) (u x).1 = G (0,(u x).2) (u x).1
    rcases (cubeSucc_boundary d x).mp hx with h|h|h
    · exact ((G _).property _ h).trans ((G _).property _ h).symm
    · change (u x).2 = 0 at h
      rw [h,G.source,G.source]
    · change (u x).2 = 1 at h
      rw [h,G.target,G.target])
  let r (t : I) (x : Disk d) := l (1,u.symm (x,t))
  have edge (t : I) (x : Disk d) (hx : x ∈ CubeBoundary d ∨ t = 0 ∨ t = 1) :
      r t x = H t x :=
    he 1 _ ((cubeSucc_boundary d _).mpr hx)
  let L : ToZero a := {
    toFun := fun t => ⟨⟨r t,l.continuous.comp (continuous_const.prodMk
      (u.symm.continuous.comp (continuous_id.prodMk continuous_const)))⟩,
      fun x hx => (edge t x (.inl hx)).trans ((H t).property x hx)⟩
    continuous_toFun := cubesCont (l.continuous.comp
      (continuous_const.prodMk (u.symm.continuous.comp continuous_swap)))
    source' := GenLoop.ext _ _ fun x =>
      (edge 0 x (.inr (.inl rfl))).trans (DFunLike.congr_fun H.source x)
    target' := GenLoop.ext _ _ fun x =>
      (edge 1 x (.inr (.inr rfl))).trans (DFunLike.congr_fun H.target x) }
  exact ⟨L,Path.ext (funext fun t => GenLoop.ext _ _ fun x =>
    (hl 1 (u.symm (x,t))).trans (DFunLike.congr_fun (G.toHomotopy.apply_one t) x))⟩

structure Cartesian {R X Y Z : BasedSpace.{u}} (g : BasedMap R X) (q : BasedMap R Y)
    (p : BasedMap X Z) (f : BasedMap Y Z) : Prop where
  comm : ∀ x, p (g x) = f (q x)
  uniq : ∀ x y, g x = g y → q x = q y → x = y
  lift : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] [FirstCountableTopology K]
    (a : C(K,X)) (b : C(K,Y)), (∀ t, p (a t) = f (b t)) →
    ∃ r : C(K,R), (∀ t, g (r t) = a t) ∧ (∀ t, q (r t) = b t)

section
variable {D : Type (u+1)} [Category.{u} D] {U : D ⥤ Seq.{u}}
    {R X Y B : D} {g : R ⟶ X} {q : R ⟶ Y} {p : X ⟶ B} {f : Y ⟶ B}

theorem cart (c : Concrete (underlying U)) (W : Powers (underlying U))
    (lev : level (underlying U)) (G : Generators (underlying U) U)
    (sq : IsPullback g q p f) (n : ℕ) :
    Cartesian ((U.map g).hom.level n) ((U.map q).hom.level n)
      ((U.map p).hom.level n) ((U.map f).hom.level n) := by
  let L := G.lambda n
  have nat {A T : D} (a : (U.obj A).obj.stage n) (m : A ⟶ T) :
      (L.point A).symm a ≫ m = (L.point T).symm ((U.map m).hom.level n a) := by
    apply (L.point T).injective
    rw [L.naturalPoint,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  constructor
  · intro x
    have e := congrArg (fun k => (underlying U).map k n x) sq.w
    rw [Levels.comp,Levels.comp] at e
    exact e
  · intro x y h k
    apply (L.point R).symm.injective
    exact sq.hom_ext (by rw [nat,nat,h]) (by rw [nat,nat,k])
  · intro K _ _ _ _ a b h
    obtain ⟨A,ha,hA⟩ := pointFamily c W L X K a
    obtain ⟨B',hb,hB⟩ := pointFamily c W L Y K b
    obtain ⟨P⟩ := @parameter D _ _ lev L.B (TopCat.of K)
      (inferInstanceAs (FirstCountableTopology K)) (inferInstanceAs (T2Space K))
      (inferInstanceAs (CompactSpace K))
    obtain ⟨l,hl,_⟩ := P.universal X A ha
    obtain ⟨r,hr,_⟩ := P.universal Y B' hb
    have w : l ≫ p = r ≫ f := by
      apply tagExt P
      intro t
      rw [← Category.assoc,hl,← Category.assoc,hr]
      apply (L.point _).injective
      rw [L.naturalPoint,L.naturalPoint,hA,hB,h]
    let z := sq.lift l r w
    let H := mapping c
    let m : C(K,H.space L.B R) := ⟨_,(familyContinuous H _).mpr (tagged P z)⟩
    refine ⟨(evalPoint H L R).comp m,?_,?_⟩
    · intro t
      change (U.map g).hom.level n (L.point R (P.tag t ≫ z)) = a t
      rw [← L.naturalPoint,Category.assoc,show z ≫ g = l from sq.lift_fst _ _ _,hl,hA]
    · intro t
      change (U.map q).hom.level n (L.point R (P.tag t ≫ z)) = b t
      rw [← L.naturalPoint,Category.assoc,show z ≫ q = r from sq.lift_snd _ _ _,hr,hB]
end

section
variable {R X Y B : BasedSpace.{u}} {g : BasedMap R X} {q : BasedMap R Y}
    {p : BasedMap X B} {f : BasedMap Y B}

theorem pairLoop (sq : Cartesian g q p f)
    (a : CubicalLoop d X) (b : CubicalLoop d Y) (e : mapLoop p a = mapLoop f b) :
    ∃ r : CubicalLoop d R, mapLoop g r = a ∧ mapLoop q r = b := by
  obtain ⟨l,hl,hr⟩ := sq.lift _ a.val b.val (DFunLike.congr_fun e)
  refine ⟨⟨l,fun x hx => sq.uniq _ _ ?_ ?_⟩,GenLoop.ext _ _ hl,GenLoop.ext _ _ hr⟩
  · exact (hl x).trans ((a.property x hx).trans g.point_eq.symm)
  · exact (hr x).trans ((b.property x hx).trans q.point_eq.symm)

theorem pairNull (sq : Cartesian g q p f) (a : CubicalLoop d R)
    (H : ToZero (mapLoop g a)) (K : ToZero (mapLoop q a))
    (e : ∀ t, mapLoop p (H t) = mapLoop f (K t)) : GenLoop.Homotopic a GenLoop.const := by
  obtain ⟨l,hl,hr⟩ := sq.lift (I × Disk d)
    ⟨fun z => H z.1 z.2,evalCont (H.continuous.comp continuous_fst) continuous_snd⟩
    ⟨fun z => K z.1 z.2,evalCont (K.continuous.comp continuous_fst) continuous_snd⟩
    (fun z => DFunLike.congr_fun (e z.1) z.2)
  refine ⟨⟨⟨l,?_,?_⟩,?_⟩⟩
  · intro x
    exact sq.uniq _ _ ((hl _).trans (DFunLike.congr_fun H.source x))
      ((hr _).trans (DFunLike.congr_fun K.source x))
  · intro x
    exact sq.uniq _ _ ((hl _).trans ((DFunLike.congr_fun H.target x).trans g.point_eq.symm))
      ((hr _).trans ((DFunLike.congr_fun K.target x).trans q.point_eq.symm))
  · intro t x hx
    exact sq.uniq _ _ ((hl _).trans (((H t).property x hx).trans
      ((mapLoop g a).property x hx).symm)) ((hr _).trans (((K t).property x hx).trans
        ((mapLoop q a).property x hx).symm))
end
section
variable {R X Y B : Spectrum.{u}} {g : R ⟶ X} {q : R ⟶ Y} {p : X ⟶ B} {f : Y ⟶ B}

def Square (g : R ⟶ X) (q : R ⟶ Y) (p : X ⟶ B) (f : Y ⟶ B) : Prop :=
  ∀ n, Cartesian (g.level n) (q.level n) (p.level n) (f.level n)

theorem liftAfter (sq : Square g q p f)
    (hs : ∀ n, serre (p.level n).hom ∨ serre (f.level n).hom)
    {a : CubicalLoop d (Y.stage n)} {b : CubicalLoop d (B.stage n)}
    {e : mapLoop (f.level n) a = b} {K : ToZero b} (h : EventuallyPath f e K) :
    ∀ (z : CubicalLoop d (R.stage n)) (H : ToZero (mapLoop (g.level n) z)),
      a = mapLoop (q.level n) z → (∀ t, mapLoop (p.level n) (H t) = K t) →
      Later R (Null R) z := by
  induction h with
  | @now n d a b e K L h =>
    intro z H hz he
    subst a
    have w : mapLoop (p.level n) (mapLoop (g.level n) z) = b :=
      (GenLoop.ext _ _ fun x => (sq n).comm (z x)).trans e
    have hK : project (p.level n) w H = K := Path.ext (funext he)
    apply Later.now
    rcases hs n with hp|hf
    · rw [← hK] at h
      obtain ⟨H',h'⟩ := correct hp w H _ h.symm
      exact pairNull (sq n) z H' L (fun t => DFunLike.congr_fun h' t)
    · obtain ⟨L',h'⟩ := correct hf e L K h
      exact pairNull (sq n) z H L' (fun t => (he t).trans (DFunLike.congr_fun h' t).symm)
  | @step n d a b e K _ ih =>
    intro z H hz he
    apply Later.step
    let H' : ToZero (mapLoop (g.level (n+1)) (advance R n z)) :=
      (next H).cast (advanceMap g n z).symm rfl
    apply ih _ H'
    · rw [hz,advanceMap]
    · intro t
      exact (advanceMap p n (H t)).symm.trans (congrArg (advance B n) (he t))

theorem squareKernel (sq : Square g q p f)
    (hs : ∀ n, serre (p.level n).hom ∨ serre (f.level n).hom)
    (hf : stableEquivalence f) (z : CubicalLoop d (R.stage n)) (hd : 2 ≤ d)
    (hz : GenLoop.Homotopic (mapLoop (g.level n) z) GenLoop.const) :
    Later R (Null R) z := by
  obtain ⟨H⟩ := pathIff.mp hz
  let K := project (p.level n) rfl H
  have w : mapLoop (f.level n) (mapLoop (q.level n) z) =
      mapLoop (p.level n) (mapLoop (g.level n) z) :=
    GenLoop.ext _ _ fun x => ((sq n).comm (z x)).symm
  have h := laterNull hf (mapLoop (q.level n) z) hd (by rw [w]; exact pathIff.mpr ⟨K⟩)
  exact liftAfter sq hs (pathLift hf hd h w K) z H rfl (fun _ => rfl)

theorem liftOnto (sq : Square g q p f) (hp : ∀ n, serre (p.level n).hom)
    {b : CubicalLoop d (B.stage n)} (h : Later B (Hits f) b) :
    ∀ a : CubicalLoop d (X.stage n), b = mapLoop (p.level n) a → Later X (Hits g) a := by
  induction h with
  | @now n d b h =>
    intro a e
    subst b
    obtain ⟨y,hy⟩ := h
    obtain ⟨l,hl,he⟩ := liftLoop (hp n) a _ hy.symm
    obtain ⟨r,hr,_⟩ := pairLoop (sq n) l y he
    exact .now ⟨r,hr.symm ▸ hl.symm⟩
  | @step n d b _ ih =>
    intro a e
    exact .step (ih _ (by rw [e,advanceMap]))

theorem squareStable (sq : Square g q p f) (hp : ∀ n, serre (p.level n).hom)
    (hf : stableEquivalence f) : stableEquivalence g :=
  stableOfLater g (fun n _ a hd => liftOnto sq hp
    (laterHit hf (mapLoop (p.level n) a) hd) a rfl)
    (fun _ _ a hd => squareKernel sq (fun n => .inl (hp n)) hf a hd)

theorem squareFiber (sq : Square g q p f) (hp : ∀ n, serre (p.level n).hom)
    (he : stableEquivalence p) (sub : ∀ n, Subsingleton (Y.stage n)) :
    stableEquivalence q := by
  have flip : Square q g f p := fun n =>
    ⟨fun x => ((sq n).comm x).symm,fun x y e h => (sq n).uniq x y h e,by
      intro K _ _ _ _ a b w
      obtain ⟨r,hr,hs⟩ := (sq n).lift K b a (fun x => (w x).symm)
      exact ⟨r,hs,hr⟩⟩
  apply stableOfLater
  · intro n d a _
    exact .now ⟨GenLoop.const,by
      have h : mapLoop (q.level n) (GenLoop.const : CubicalLoop d (R.stage n)) = a :=
        GenLoop.ext _ _ fun _ => (sub n).allEq _ _
      rw [h]⟩
  · exact fun _ _ a hd => squareKernel flip (fun n => .inr (hp n)) he a hd
end
end Cubes

variable {D : Type (u+1)} [Category.{u} D] {U : D ⥤ Seq.{u}}

theorem stableFiber (c : Concrete (underlying U)) (W : Powers (underlying U))
    (lev : level (underlying U)) (G : Generators (underlying U) U) :
    StableFiber (underlying U) U := by
  intro X Y P T p g q z sq hT hp he
  refine Cubes.squareFiber (g := (U.map g).hom) (q := (U.map q).hom)
    (p := (U.map p).hom) (f := (U.map z).hom) (Cubes.cart c W lev G sq) hp he ?_
  intro n
  exact ⟨fun x y => ((G.lambda n).point T).symm.injective (hT.hom_ext _ _)⟩

theorem properOfLeft (c : Concrete (underlying U)) (W : Powers (underlying U))
    (lev : level (underlying U)) (G : Generators (underlying U) U)
    (hl : leftProper (underlying U) U) : proper (underlying U) U (arrows G).rlp := by
  refine ⟨hl,?_⟩
  intro P B C A g j p f sq hp hf
  exact Cubes.squareStable (g := (U.map g).hom) (q := (U.map j).hom)
    (p := (U.map p).hom) (f := (U.map f).hom) (Cubes.cart c W lev G sq)
    (levelFib G p hp) hf

theorem both : StableModelSpec.both.{u} := by
  constructor
  · have := seqLimits.{u}
    have := seqColimits.{u}
    obtain ⟨G⟩ := seqGenerators.{u}
    have fs : StableFiber seq.{u} (𝟭 _) := stableFiber (U := 𝟭 _) seqConcrete seqPowers LevelModel.both.1 G
    exact sequential G
      (detectFromFiber (U := 𝟭 _) seqConcrete seqPowers seqFree G fs)
      (properOfLeft (U := 𝟭 _) seqConcrete seqPowers LevelModel.both.1 G seqProper)
  · have := orthLimits.{u}
    have := orthColimits.{u}
    obtain ⟨G⟩ := orthGenerators.{u}
    have fs : StableFiber orth.{u} restriction := stableFiber (U := restriction) orthConcrete orthPowers LevelModel.both.2 G
    exact orthogonal G
      (detectFromFiber (U := restriction) orthConcrete orthPowers orthFree G fs)
      (properOfLeft (U := restriction) orthConcrete orthPowers LevelModel.both.2 G orthProper)

end IndexGeometry.TOP05.StableModel
