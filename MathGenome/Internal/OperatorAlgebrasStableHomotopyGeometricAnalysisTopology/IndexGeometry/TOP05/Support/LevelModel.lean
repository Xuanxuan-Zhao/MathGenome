import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPrism
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LevelModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws

noncomputable section
open JointGeometry.Spectra.Specs CategoryTheory CategoryTheory.Limits
open CategoryTheory.MorphismProperty HomotopicalAlgebra JointTopology.Homotopy
open scoped unitInterval
namespace IndexGeometry.TOP05.LevelModel
open OrthogonalSpec LevelSpec
universe u
variable {D : Type (u+1)} [Category.{u} D] {E : Levels D}

theorem twoOfThree (E : Levels D) : (weak E).HasTwoOutOfThreeProperty := by
  refine { comp_mem := ?_, of_postcomp := ?_, of_precomp := ?_ }
  · intro X Y Z f g hf hg n
    rw [E.comp]
    exact (HWeakLaws.twoOfThree _ _).1 (hf n) (hg n)
  · intro X Y Z f g hg h n
    have h' := h n
    rw [E.comp] at h'
    exact (HWeakLaws.twoOfThree _ _).2.1 (hg n) h'
  · intro X Y Z f g hf h n
    have h' := h n
    rw [E.comp] at h'
    exact (HWeakLaws.twoOfThree _ _).2.2 (hf n) h'

variable {m : ℕ} {K : TopCat.{0}} {X Y : D}

def evalGen (A : FreeAt E m K) (f : A.obj ⟶ X) := (E.map f m).hom.comp A.gen

theorem evalPost (A : FreeAt E m K) (f : A.obj ⟶ X) (p : X ⟶ Y) :
    evalGen A (f ≫ p) = (E.map p m).hom.comp (evalGen A f) := by
  unfold evalGen
  rw [E.comp]
  rfl

variable {t : Test}
theorem evalPre (G : FreeTest E m t) (f : G.right.obj ⟶ X) :
    evalGen G.left (G.arrow ≫ f) = (evalGen G.right f).comp t.inc := by
  rw [evalPost]
  unfold evalGen
  rw [G.comm]
  rfl

theorem liftFree (G : FreeTest E m t) (p : X ⟶ Y) :
    HasLiftingProperty G.arrow p ↔ lifts t (E.map p m).hom := by
  constructor
  · intro hp a b hab
    obtain ⟨f,rfl⟩ := (G.left.universal X).2 a
    obtain ⟨g,rfl⟩ := (G.right.universal Y).2 b
    have sq : CommSq f G.arrow p g := by
      constructor
      apply (G.left.universal Y).1
      change evalGen _ _ = evalGen _ _
      rw [evalPost,evalPre]
      exact hab
    refine ⟨evalGen G.right sq.lift, ?_, ?_⟩
    · rw [← evalPre G, sq.fac_left]
      rfl
    · rw [← evalPost, sq.fac_right]
      rfl
  · intro h
    refine ⟨fun {f g} sq => ?_⟩
    have hs := congrArg (evalGen G.left) sq.w
    rw [evalPost,evalPre] at hs
    obtain ⟨l,hl,hr⟩ := h _ _ hs
    obtain ⟨d,rfl⟩ := (G.right.universal X).2 l
    refine ⟨⟨⟨d,?_,?_⟩⟩⟩
    · apply (G.left.universal X).1
      change evalGen _ _ = evalGen _ _
      rw [evalPre]
      exact hl
    · apply (G.right.universal Y).1
      change evalGen _ _ = evalGen _ _
      rw [evalPost]
      exact hr

theorem rightClass {tests : ℕ → Test} (G : System E tests) (p : X ⟶ Y) :
    (gens G).rlp p ↔ ∀ m n, lifts (tests n) (E.map p m).hom := by
  constructor
  · intro hp m n
    exact (liftFree (G m n) p).mp (hp _ ⟨(m,n)⟩)
  · rintro h _ _ _ ⟨⟨m,n⟩⟩
    exact (liftFree (G m n) p).mpr (h m n)

theorem cylinderRight (G : System E cyl) : (gens G).rlp = fib E := by
  ext X Y p
  exact rightClass G p


def hasBasedFree (E : Levels D) : Prop :=
  ∀ (m : ℕ) (L : Spaces.Objects.{u}), ∃ (A : D) (i : BasedMap L.val (E.obj A m)),
    ∀ X : D, Function.Bijective (fun f : A ⟶ X => (E.map f m).comp i)

theorem seqFree : hasBasedFree seq.{u} := Enriched.seqExists

theorem orthFree : hasBasedFree orth.{u} := by
  intro m L
  exact ⟨Enriched.F L m, Enriched.generator L m, fun X =>
    (Enriched.freeEquiv (a := m) (K := L) (X := X)).bijective⟩

abbrev plusLift (K : TopCat.{0}) := Spaces.plus (TopCat.of (ULift.{u} K))
def plusIn (K : TopCat.{0}) : C(K,plusLift.{u} K) :=
  ⟨fun x => Sum.inl (ULift.up x), continuous_inl.comp continuous_uliftUp⟩

theorem plusUniversal (Z : BasedSpace.{u}) :
    Function.Bijective (fun f : BasedMap (plusLift K) Z => f.hom.comp (plusIn K)) := by
  constructor
  · intro f g h
    apply BasedMap.ext
    rintro (⟨x⟩|⟨⟩)
    · exact congrArg (fun k : C(K,Z) => k x.down) h
    · exact f.point_eq.trans g.point_eq.symm
  · intro f
    exact ⟨⟨⟨Sum.elim (fun x => f x.down) (fun _ => Z.point),
      continuous_sum_dom.mpr ⟨f.continuous.comp continuous_uliftDown, continuous_const⟩⟩,
      rfl⟩,rfl⟩

theorem freeAt (h : hasBasedFree E) (m : ℕ) (K : TopCat.{0})
    [FirstCountableTopology K] [T2Space K] : Nonempty (FreeAt E m K) := by
  have hc : IsCGWH (plusLift.{u} K) := by
    change UCompactlyGeneratedSpace.{u} (ULift.{u} K ⊕ (PUnit : Type u)) ∧
      WeakHausdorff.{u} (ULift.{u} K ⊕ (PUnit : Type u))
    let : FirstCountableTopology (ULift.{u} K) := Homeomorph.ulift.isEmbedding.firstCountableTopology
    exact ⟨inferInstance,weakHausdorff_of_t2⟩
  obtain ⟨A,i,hi⟩ := h m ⟨_,hc⟩
  exact ⟨⟨A,i.hom.comp (plusIn K), fun X =>
    (plusUniversal (K := K) (E.obj X m)).comp (hi X)⟩⟩

theorem freeTest (h : hasBasedFree E) (m : ℕ) (t : Test)
    [FirstCountableTopology t.src] [T2Space t.src]
    [FirstCountableTopology t.tgt] [T2Space t.tgt] : Nonempty (FreeTest E m t) := by
  obtain ⟨A⟩ := freeAt h m t.src
  obtain ⟨B⟩ := freeAt h m t.tgt
  obtain ⟨f,hf⟩ := (A.universal B.obj).2 (B.gen.comp t.inc)
  exact ⟨⟨A,B,f,hf⟩⟩

def boundaries (h : hasBasedFree E) : System E bd :=
  fun m n => Classical.choice (by
    refine @freeTest D _ E h m (bd n) ?_ ?_ ?_ ?_
    · exact inferInstanceAs (FirstCountableTopology (Cube.boundary (Fin n)))
    · exact inferInstanceAs (T2Space (Cube.boundary (Fin n)))
    · exact inferInstanceAs (FirstCountableTopology (Disk n))
    · exact inferInstanceAs (T2Space (Disk n)))

def cylinders (h : hasBasedFree E) : System E cyl :=
  fun m n => Classical.choice (by
    refine @freeTest D _ E h m (cyl n) ?_ ?_ ?_ ?_
    · exact inferInstanceAs (FirstCountableTopology (Disk n))
    · exact inferInstanceAs (T2Space (Disk n))
    · exact inferInstanceAs (FirstCountableTopology (Disk n × I))
    · exact inferInstanceAs (T2Space (Disk n × I)))


theorem generatedOfSmall {tests : ℕ → Test} (G : System E tests)
    [HasSmallObjectArgument.{u} (gens G)] (R : MorphismProperty D)
    (h : (gens G).rlp = R) : generated G R := by
  subst R
  refine ⟨rfl, ?_, llp_rlp_of_hasSmallObjectArgument (gens G)⟩
  obtain ⟨κ,hκ,oκ,hI⟩ := HasSmallObjectArgument.exists_cardinal.{u} («I» := gens G)
  let F := SmallObject.functorialFactorizationData (gens G) κ
  refine ⟨⟨⟨F.Z,F.i,F.p,F.fac,?_,F.hp⟩⟩⟩
  intro f
  exact transfiniteCompositionsOfShape_le_transfiniteCompositions _ κ.ord.ToType _
    (SmallObject.transfiniteCompositionsOfShape_ιObj (gens G) κ f.hom)


open private compBij weakId from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws

theorem weakOfSection {Z : D} (f : X ⟶ Y) (s : Y ⟶ Z) (r : Z ⟶ Y)
    (hs : s ≫ r = 𝟙 Y) (hw : weak E (f ≫ s)) : weak E f := by
  intro n
  have h := hw n
  rw [E.comp] at h
  have k : HPi.Spec.weakEquivalence ((E.map r n).hom.comp (E.map s n).hom) := by
    change HPi.Spec.weakEquivalence (((E.map r n).comp (E.map s n)).hom)
    rw [← E.comp,hs,E.ident]
    exact weakId _
  change HPi.Spec.weakEquivalence ((E.map s n).hom.comp (E.map f n).hom) at h
  constructor
  · have a := h.1
    have b := k.1
    rw [P202.Topology.componentMap_comp] at a b
    exact a.of_comp_left b.injective.of_comp
  · intro j x
    exact (compBij _ _ h j x).of_comp_left
      (compBij _ _ k j (E.map f n x)).injective.of_comp

theorem acyclicLLP (G : System E cyl) (h : generated G (fib E))
    (hw : cells (gens G) ≤ weak E) : (fib E).llp ≤ weak E := by
  intro A B f hf
  let F := h.2.1.nonempty_functorialFactorizationData.some.factorizationData f
  have sq : CommSq F.i f F.p (𝟙 B) := ⟨by rw [F.fac,Category.comp_id]⟩
  have := hf _ F.hp
  exact weakOfSection f sq.lift F.p sq.fac_right (sq.fac_left.symm ▸ hw _ F.hi)


theorem cellsLift {tests : ℕ → Test} {G : System E tests} {R : MorphismProperty D}
    (h : generated G R) : cells (gens G) ≤ R.llp := by
  rw [← h.1]
  exact transfiniteCompositions_pushouts_coproducts_le_llp_rlp _

theorem weakSystem {tests : ℕ → Test} {G : System E tests} {R : MorphismProperty D}
    (h : generated G R) : IsWeakFactorizationSystem R.llp R := by
  have : R.IsStableUnderRetracts := by rw [← h.1]; infer_instance
  have : HasFunctorialFactorization R.llp R :=
    ⟨⟨h.2.1.nonempty_functorialFactorizationData.some.ofLE (cellsLift h) le_rfl⟩⟩
  exact .mk' _ _ (fun i p hi hp => hi p hp)

theorem trivialCofEq (G : System E cyl) (h : generated G (fib E))
    (hw : cells (gens G) ≤ weak E) : cof E ⊓ weak E = (fib E).llp := by
  have := twoOfThree E
  apply le_antisymm
  · intro A B f hf
    let F := h.2.1.nonempty_functorialFactorizationData.some.factorizationData f
    have hp : weak E F.p := (weak E).of_precomp _ _ (hw _ F.hi) (F.fac.symm ▸ hf.2)
    have : HasLiftingProperty f F.p := hf.1 _ ⟨F.hp,hp⟩
    exact of_retract (RetractArrow.ofLeftLiftingProperty F.fac) (cellsLift h _ F.hi)
  · intro A B f hf
    exact ⟨fun _ _ p hp => hf p hp.1,acyclicLLP G h hw _ hf⟩

theorem modelOfGenerated [HasFiniteLimits D] [HasFiniteColimits D]
    {G : System E bd} {J : System E cyl}
    (b : generated G (fib E ⊓ weak E)) (j : generated J (fib E))
    (hw : cells (gens J) ≤ weak E) : model E := by
  let _ : CategoryWithFibrations D := ⟨fib E⟩
  let _ : CategoryWithCofibrations D := ⟨cof E⟩
  let _ : CategoryWithWeakEquivalences D := ⟨weak E⟩
  have w : IsWeakFactorizationSystem (cof E ⊓ weak E) (fib E) := by
    rw [trivialCofEq J j hw]
    exact weakSystem j
  exact ⟨@ModelCategory.mk' D _ _ _ _ _ _ (twoOfThree E) (weakSystem b) w,rfl,rfl,rfl⟩

theorem boundaryRight (G : System E bd)
    (h : ∀ {A B : D} (p : A ⟶ B) m,
      (∀ n, lifts (bd n) (E.map p m).hom) ↔
      serre (E.map p m).hom ∧ HPi.Spec.weakEquivalence (E.map p m).hom) :
    (gens G).rlp = fib E ⊓ weak E := by
  ext A B p
  rw [rightClass]
  exact ⟨fun a => ⟨fun m => ((h p m).mp (a m)).1,fun m => ((h p m).mp (a m)).2⟩,
    fun a m => (h p m).mpr ⟨a.1 m,a.2 m⟩⟩


section Disks
open P202Specs.Topology P202.Topology DiskCylinder
variable {U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
  {p : C(U,V)} {n : ℕ}

theorem closedBoundary (n : ℕ) : IsClosed (CubeBoundary n) := by
  rw [show CubeBoundary n = ⋃ i : Fin n, {x : Disk n | x i = 0 ∨ x i = 1} by
    ext; simp [CubeBoundary,Cube.boundary]]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

theorem fillPrism (h : lifts (bd (n+1)) p)
    (F : C(Disk n × I,V)) (a : Disk n × I → U)
    (hc : ContinuousOn a {z | z.1 ∈ CubeBoundary n ∨ z.2 = 0 ∨ z.2 = 1})
    (ha : ∀ z : Disk n × I, z.1 ∈ CubeBoundary n ∨ z.2 = 0 ∨ z.2 = 1 → p (a z) = F z) :
    ∃ l : C(Disk n × I,U), p.comp l = F ∧
      ∀ z : Disk n × I, z.1 ∈ CubeBoundary n ∨ z.2 = 0 ∨ z.2 = 1 → l z = a z := by
  let e := cubeSucc n
  let b : C(↥(CubeBoundary (n+1)),U) :=
    ⟨fun x => a (e x.val), hc.comp_continuous (e.continuous.comp continuous_subtype_val)
      (fun x => (cubeSucc_boundary n _).mp x.property)⟩
  obtain ⟨k,hk,hp⟩ := h b (F.comp ⟨e,e.continuous⟩) (ContinuousMap.ext fun x =>
    ha _ ((cubeSucc_boundary n _).mp x.property))
  refine ⟨k.comp ⟨e.symm,e.symm.continuous⟩, ContinuousMap.ext fun z => ?_, fun z hz => ?_⟩
  · exact (DFunLike.congr_fun hp (e.symm z)).trans (congrArg F (e.apply_symm_apply z))
  · have hb : e.symm z ∈ CubeBoundary (n+1) := (cubeSucc_boundary n _).mpr (by
      change (e (e.symm z)).1 ∈ _ ∨ (e (e.symm z)).2 = 0 ∨ (e (e.symm z)).2 = 1
      rwa [e.apply_symm_apply])
    exact (DFunLike.congr_fun hk (show ↥(CubeBoundary (n+1)) from ⟨_,hb⟩)).trans
      (congrArg a (e.apply_symm_apply z))

theorem liftHomotopyRel (h : lifts (bd (n+1)) p)
    {a b : C(Disk n,U)} (hab : Set.EqOn a b (CubeBoundary n))
    (H : (p.comp a).HomotopyRel (p.comp b) (CubeBoundary n)) :
    a.HomotopicRel b (CubeBoundary n) := by
  classical
  let w (z : Disk n × I) := if z.2 = 1 then b z.1 else a z.1
  have wa (z : Disk n × I) (hz : z.1 ∈ CubeBoundary n ∨ z.2 = 0) : w z = a z.1 := by
    unfold w
    split
    · rcases hz with hz|hz
      · exact (hab hz).symm
      · simp_all
    · rfl
  have wb (z : Disk n × I) (hz : z.2 = 1) : w z = b z.1 := by simp [w,hz]
  have c : ContinuousOn w {z | z.1 ∈ CubeBoundary n ∨ z.2 = 0 ∨ z.2 = 1} := by
    simp only [← or_assoc]
    exact ((a.continuous.comp continuous_fst).continuousOn.congr wa).union_of_isClosed
      ((b.continuous.comp continuous_fst).continuousOn.congr wb)
      (((closedBoundary n).preimage continuous_fst).union (isClosed_eq continuous_snd continuous_const))
      (isClosed_eq continuous_snd continuous_const)
  obtain ⟨l,_,hl⟩ := fillPrism h ⟨_,H.continuous.comp continuous_swap⟩ w c (by
    intro z hz
    change p (w z) = H (z.2,z.1)
    rcases hz with h1|h0|h1
    · rw [wa z (.inl h1)]
      exact (H.eq_fst _ h1).symm
    · rw [wa z (.inr h0),h0]
      exact (H.apply_zero _).symm
    · rw [wb z h1,h1]
      exact (H.apply_one _).symm)
  exact ⟨{ toFun := fun z => l (z.2,z.1)
           continuous_toFun := l.continuous.comp continuous_swap
           map_zero_left := fun x => (hl (x,0) (.inr (.inl rfl))).trans (wa _ (.inr rfl))
           map_one_left := fun x => (hl (x,1) (.inr (.inr rfl))).trans (wb _ rfl)
           prop' := fun t x hx => (hl (x,t) (.inl hx)).trans (wa _ (.inl hx)) }⟩


private def tent (t : I) : I :=
  ⟨min (2*t.val) (2-2*t.val), by
    obtain ⟨a,b⟩ := t.property
    constructor
    · exact le_min (by linarith) (by linarith)
    · exact min_le_iff.mpr (by by_cases h : 2*t.val ≤ 1
                               · exact Or.inl h
                               · exact Or.inr (by linarith))⟩

private def halve (t : I) : I :=
  ⟨t.val / 2, by obtain ⟨a,b⟩ := t.property; constructor <;> linarith⟩

theorem serreOfBoundary (h : ∀ n, lifts (bd n) p) : serre p := by
  intro n a b eq
  obtain ⟨e,he⟩ := HPrism.prismHomeomorph n
  let d : C(Disk n × I,Disk n × I) :=
    ⟨fun z => e.symm (z.1,tent z.2), e.symm.continuous.comp
      (continuous_fst.prodMk (by unfold tent; fun_prop))⟩
  let j : C(Disk n × I,Disk n × I) :=
    ⟨fun z => ((e z).1,halve (e z).2),e.continuous.fst.prodMk (by
      unfold halve
      exact ((continuous_subtype_val.comp e.continuous.snd).div_const _).subtype_mk _)⟩
  have dj (z) : d (j z) = z := by
    have hh (t : I) : tent (halve t) = t := by
      apply Subtype.ext
      change min (2*(t.val/2)) (2-2*(t.val/2)) = t.val
      rw [min_eq_left (by linarith [t.property.2])]
      ring
    change e.symm ((e z).1,tent (halve (e z).2)) = _
    rw [hh,Prod.mk.eta,e.symm_apply_apply]
  have edge (z : Disk n × I) (hz : z.1 ∈ CubeBoundary n ∨ z.2 = 0 ∨ z.2 = 1) :
      (d z).2 = 0 := by
    apply (he (d z)).mp
    change e (e.symm _) ∈ _
    rw [e.apply_symm_apply]
    rcases hz with hs|ht|ht
    · exact Or.inr hs
    · left; change tent z.2 = 0; rw [ht]; apply Subtype.ext; norm_num [tent]
    · left; change tent z.2 = 0; rw [ht]; apply Subtype.ext; norm_num [tent]
  obtain ⟨L,hL,hl⟩ := fillPrism (h (n+1)) (b.comp d) (fun z => a (d z).1)
    (a.continuous.comp d.continuous.fst).continuousOn (by
      intro z hz
      exact (DFunLike.congr_fun eq (d z).1).trans
        (congrArg b (show ((d z).1,(0 : I)) = d z from Prod.ext rfl (edge z hz).symm)))
  refine ⟨L.comp j,ContinuousMap.ext fun x => ?_,ContinuousMap.ext fun z => ?_⟩
  · have hj : (j (x,0)).1 ∈ CubeBoundary n ∨ (j (x,0)).2 = 0 ∨ (j (x,0)).2 = 1 := by
      rcases (he (x,0)).mpr rfl with t|s
      · right; left; change halve (e (x,0)).2 = 0
        rw [t]; apply Subtype.ext; simp [halve]
      · exact Or.inl s
    exact (hl _ hj).trans (congrArg (fun z : Disk n × I => a z.1) (dj (x,0)))
  · exact (DFunLike.congr_fun hL (j z)).trans (congrArg b (dj z))


theorem weakOfBoundary (h : ∀ n, lifts (bd n) p) : HPi.Spec.weakEquivalence p := by
  constructor
  · constructor
    · intro a b hab
      obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective a
      obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective b
      obtain ⟨q⟩ := (higherComponents.{u,u}.1 V (p x) (p y)).mp hab
      have empty (z : Disk 0) (hz : z ∈ CubeBoundary 0) : False := Fin.elim0 hz.choose
      obtain ⟨H⟩ := liftHomotopyRel (n := 0) (h 1)
        (a := ContinuousMap.const (Disk 0) x) (b := ContinuousMap.const (Disk 0) y)
        (fun z hz => (empty z hz).elim)
        { toFun := fun z => q z.1
          continuous_toFun := q.continuous.comp continuous_fst
          map_zero_left := fun _ => q.source
          map_one_left := fun _ => q.target
          prop' := fun _ z hz => (empty z hz).elim }
      exact (higherComponents.{u,u}.1 U x y).mpr ⟨{
        toFun := fun t => H (t,0)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := H.apply_zero _
        target' := H.apply_one _ }⟩
    · intro z
      obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective z
      let : IsEmpty (↥(CubeBoundary 0)) := ⟨fun z => Fin.elim0 z.property.choose⟩
      let a : C(↥(CubeBoundary 0),U) := ⟨isEmptyElim,continuous_iff_continuousAt.mpr fun x => isEmptyElim x⟩
      obtain ⟨l,_,hl⟩ := h 0 a (ContinuousMap.const (Disk 0) y)
        (ContinuousMap.ext fun z => Fin.elim0 z.property.choose)
      exact ⟨ZerothHomotopy.mk (l (0 : Disk 0)),congrArg ZerothHomotopy.mk (DFunLike.congr_fun hl (0 : Disk 0))⟩
  · intro k x
    constructor
    · intro a b eq
      obtain ⟨A,rfl⟩ := cubeClass_surjective a
      obtain ⟨B,rfl⟩ := cubeClass_surjective b
      let f : PointedMap U V x (p x) := ⟨p,rfl⟩
      obtain ⟨H⟩ := (higherClassEquality _ _ _ (cubeMap f A) (cubeMap f B)).mp eq
      exact (higherClassEquality _ _ _ A B).mpr
        (liftHomotopyRel (h _) (a := A.val) (b := B.val)
          (fun z hz => (A.property z hz).trans (B.property z hz).symm) H)
    · intro b
      obtain ⟨B,rfl⟩ := cubeClass_surjective b
      obtain ⟨l,hl,hp⟩ := h (k+1) (ContinuousMap.const (↥(CubeBoundary (k+1))) x) B.val
        (ContinuousMap.ext fun z => (B.property z.val z.property).symm)
      let A : CubeMap (k+1) x := ⟨l,fun z hz =>
        DFunLike.congr_fun hl (show ↥(CubeBoundary (k+1)) from ⟨z,hz⟩)⟩
      exact ⟨cubeClass A,congrArg cubeClass (show
        cubeMap (⟨p,rfl⟩ : PointedMap U V x (p x)) A = B from Subtype.ext hp)⟩


open MappingCylinder

theorem compressCube {A : Set U} (hw : IsWeakHomotopyEquivalenceInclusion A)
    (b : C(Disk n,U)) (hb : ∀ x ∈ CubeBoundary n, b x ∈ A) :
    ∃ g : C(Disk n,A), b.HomotopicRel ((subspaceInclusion A).comp g) (CubeBoundary n) := by
  obtain ⟨e,he⟩ := DiskCube.exists_pair_homeomorph n
  let d : RelativeDiskMap n A := ⟨b.comp ⟨e.symm,e.symm.continuous⟩,fun t ht =>
    hb _ ((he (e.symm t)).mpr (by rwa [e.apply_symm_apply]))⟩
  obtain ⟨g,⟨H⟩⟩ := diskReplacement U A hw n d
  refine ⟨g.comp ⟨e,e.continuous⟩,⟨{
    toFun := fun z => H (z.1,e z.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
    map_zero_left := fun x => (H.apply_zero _).trans (congrArg b (e.symm_apply_apply x))
    map_one_left := fun x => H.apply_one _
    prop' := fun t x hx => (H.eq_fst t ((he x).mp hx)).trans
      (congrArg b (e.symm_apply_apply x)) }⟩⟩

theorem cubeHEP (b : C(Disk n,U)) (a : C(↥(CubeBoundary n) × I,U))
    (ha : ∀ x : CubeBoundary n, a (x,0) = b x.val) :
    ∃ L : C(Disk n × I,U), (∀ x, L (x,0) = b x) ∧
      ∀ (x : CubeBoundary n) t, L (x.val,t) = a (x,t) := by
  classical
  let w (z : Disk n × I) :=
    if h : z.1 ∈ CubeBoundary n then a (⟨z.1,h⟩,z.2) else b z.1
  have w0 (x) : w (x,0) = b x := by
    unfold w
    split
    · exact ha _
    · rfl
  have ws (x : CubeBoundary n) (t) : w (x.val,t) = a (x,t) := dite_eq_left x.property
  have c : ContinuousOn w (HPrism.Spec.faces n) := by
    apply ContinuousOn.union_of_isClosed (s := {z : Disk n × I | z.2 = 0})
      (t := {z : Disk n × I | z.1 ∈ CubeBoundary n})
    · apply (b.continuous.comp continuous_fst).continuousOn.congr
      rintro ⟨x,t⟩ (ht : t = 0)
      subst t
      exact w0 x
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (a.continuous.comp
        (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun x => x.property)).prodMk
          (continuous_snd.comp continuous_subtype_val))).congr fun x =>
            (ws ⟨x.val.1,x.property⟩ x.val.2).symm
    · exact isClosed_eq continuous_snd continuous_const
    · exact (closedBoundary n).preimage continuous_fst
  obtain ⟨r,hr⟩ := HPrism.prismRetraction n
  let f : C(↥(HPrism.Spec.faces n),U) := ⟨_,c.domRestrict⟩
  exact ⟨f.comp r, fun x => (congrArg f (hr ⟨(x,0),.inl rfl⟩)).trans (w0 x),
    fun x t => (congrArg f (hr ⟨(x.val,t),.inr x.property⟩)).trans (ws x t)⟩

open HCG
theorem serreBridge [CompactlyGeneratedSpace U] [CompactlyGeneratedSpace V]
    (h : serre p) : C1_5.Spec.IsSerreFibration p := by
  intro m b a ha
  let B : C(Disk m × I,V) := ⟨_, b.continuous.comp (HCGMaps.product (Disk m) I)⟩
  obtain ⟨l,hl,hp⟩ := h m a B (ContinuousMap.ext ha)
  exact ⟨⟨_, l.continuous.comp HCGMaps.forgetContinuous⟩,
    fun x => DFunLike.congr_fun hl x, fun x t => DFunLike.congr_fun hp (x,t)⟩


theorem weakFill (hw : HPi.Spec.weakEquivalence p) (a : C(↥(CubeBoundary n),U))
    (b : C(Disk n,V)) (ha : ∀ x : CubeBoundary n, p (a x) = b x.val) :
    ∃ g : C(Disk n,U), (∀ x : CubeBoundary n, g x.val = a x) ∧
      b.HomotopicRel (p.comp g) (CubeBoundary n) := by
  let S := Set.range (bottom p)
  let e : U ≃ₜ S := (bottom_closedEmbedding p).isEmbedding.toHomeomorph
  have w : IsWeakHomotopyEquivalenceInclusion S := by
    have h : subspaceInclusion S = (bottom p).comp ⟨e.symm,e.symm.continuous⟩ :=
      ContinuousMap.ext fun z => (congrArg Subtype.val (e.apply_symm_apply z)).symm
    change IsWeakHomotopyEquivalence (subspaceInclusion S)
    rw [h]
    exact weakHomotopyEquivalence_comp _ _ (homeomorph_weakHomotopyEquivalence e.symm)
      (bottom_weakHomotopyEquivalence p hw)
  let side : C(↥(CubeBoundary n) × I,Space p) :=
    ⟨fun z => cylinder p (a z.1,σ z.2), (cylinder p).continuous.comp
      ((a.continuous.comp continuous_fst).prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩
  obtain ⟨L,h0,hs⟩ := cubeHEP ((top p).comp b) side (by
    intro x
    change cylinder p (a x,σ 0) = top p (b x.val)
    rw [unitInterval.symm_zero,cylinder_one,ha])
  let c : C(Disk n,Space p) := ⟨fun x => L (x,1),L.continuous.comp
    (continuous_id.prodMk continuous_const)⟩
  have hc (x : CubeBoundary n) : c x.val = bottom p (a x) := by
    apply (hs x 1).trans
    change cylinder p (a x,σ 1) = _
    rw [unitInterval.symm_one]
    rfl
  obtain ⟨d,H⟩ := compressCube w c (fun x hx => ⟨a ⟨x,hx⟩,(hc ⟨x,hx⟩).symm⟩)
  let g : C(Disk n,U) := (⟨e.symm,e.symm.continuous⟩ : C(S,U)).comp d
  have hgd (x) : bottom p (g x) = (d x).val :=
    congrArg Subtype.val (e.apply_symm_apply (d x))
  refine ⟨g, fun x => (bottom_injective p) ((hgd _).trans
    ((H.fst_eq_snd x.property).symm.trans (hc x))), ?_⟩
  have eq : p.comp g = (retract p).comp ((subspaceInclusion S).comp d) :=
    ContinuousMap.ext fun x => congrArg (retract p) (hgd x)
  rw [eq]
  refine ContinuousMap.HomotopicRel.trans ?_ (H.comp_continuousMap (retract p))
  exact ⟨{ toFun := fun z => retract p (L (z.2,z.1))
           continuous_toFun := (retract p).continuous.comp (L.continuous.comp continuous_swap)
           map_zero_left := fun x => congrArg (retract p) (h0 x)
           map_one_left := fun _ => rfl
           prop' := fun t x hx => (congrArg (retract p) (hs ⟨x,hx⟩ t)).trans (ha ⟨x,hx⟩) }⟩

theorem boundaryTest [CompactlyGeneratedSpace U] [CompactlyGeneratedSpace V] :
    (∀ n, lifts (bd n) p) ↔ serre p ∧ HPi.Spec.weakEquivalence p := by
  refine ⟨fun h => ⟨serreOfBoundary h,weakOfBoundary h⟩, ?_⟩
  rintro ⟨hs,hw⟩ n a b h
  obtain ⟨g,hg,⟨H⟩⟩ := weakFill (n := n) hw a b (DFunLike.congr_fun h)
  obtain ⟨L,hL,hp⟩ := HPrism.relativeDiskLift p (serreBridge hs) n
    ⟨_,H.symm.continuous.comp continuous_swap⟩
    ⟨fun z => g z.val.1,g.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩ (by
      rintro ⟨⟨z,t⟩,ht⟩
      change p (g z) = H.symm.toHomotopy.toFun (t,z)
      rcases (show t = 0 ∨ z ∈ CubeBoundary n from ht) with rfl|hz
      · exact (H.symm.apply_zero z).symm
      · exact (H.symm.eq_fst t hz).symm)
  refine ⟨⟨fun z => L (z,1),L.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    ContinuousMap.ext fun x => (hL ⟨(x.val,1),.inr x.property⟩).trans (hg x),
    ContinuousMap.ext fun z => (hp (z,1)).trans (H.symm.apply_one z)⟩
end Disks


def convenient (E : Levels D) : Prop := ∀ X n, IsCGWH (E.obj X n)

theorem convenientSeq : convenient seq.{u} := fun X => X.property
theorem convenientOrth : convenient orth.{u} := fun X => X.property.convenient

theorem bdRight (hc : convenient E) (G : System E bd) :
    (gens G).rlp = fib E ⊓ weak E := by
  apply boundaryRight
  intro A B p m
  have := (hc A m).1
  have := (hc B m).1
  exact boundaryTest

theorem assemble (hc : convenient E) [HasLimitsOfSize.{u,u} D] [HasColimitsOfSize.{u,u} D]
    (G : System E bd) (J : System E cyl)
    [HasSmallObjectArgument.{u} (gens G)] [HasSmallObjectArgument.{u} (gens J)]
    (hw : cells (gens J) ≤ weak E)
    (H : Mapping E) (he : enriched H) (hs : sm7 H) : level E := by
  have b := generatedOfSmall G _ (bdRight hc G)
  have j := generatedOfSmall J _ (cylinderRight J)
  exact ⟨inferInstance,inferInstance,modelOfGenerated b j hw,
    ⟨G,J,b,j,hw⟩,H,he,hs⟩


section EndTopology
open TopologicalSpace Topology
open private intoK expLaw from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private continuous_from_kification_id compactlyGenerated_prod_compact
  compactlyGenerated_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

structure Concrete (E : Levels D) : Prop where
  cg : convenient E
  ext : ∀ {X Y : D} {f g : X ⟶ Y}, (∀ n x, E.map f n x = E.map g n x) → f = g
  zero : ∀ X Y : D, ∃ f : X ⟶ Y, ∀ n x, E.map f n x = (E.obj Y n).point

theorem seqConcrete : Concrete seq.{u} where
  cg := convenientSeq
  ext h := ObjectProperty.hom_ext _ (SpectrumMap.ext h)
  zero X Y := by
    let f : SpectrumMap X.obj Y.obj :=
      { level := fun n => BasedMap.const _ _
        commute := by
          intro n t x
          change (Y.obj.stage (n+1)).point =
            Y.obj.structureMap n (suspMk _ t (Y.obj.stage n).point)
          rw [suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq] }
    exact ⟨ObjectProperty.homMk f,fun _ _ => rfl⟩

theorem orthConcrete : Concrete orth.{u} where
  cg := convenientOrth
  ext h := Map.ext (funext fun n => BasedMap.ext (h n))
  zero X Y := by
    let f : Map X Y := ⟨fun n => BasedMap.const _ _,fun j _ => (Y.property.based j).symm⟩
    exact ⟨f,fun _ _ => rfl⟩

@[instance_reducible] def endTop (E : Levels D) (X Y : D) : TopologicalSpace (X ⟶ Y) :=
  induced (fun f : X ⟶ Y => fun n => (E.map f n).hom)
    (inferInstance : TopologicalSpace (∀ n, C(E.obj X n,E.obj Y n)))

theorem endProbe (hc : convenient E) (T : CompHaus.{u}) (f : T → (X ⟶ Y)) :
    Continuous[inferInstance,@compactlyGenerated.{u} _ (endTop E X Y)] f ↔
      ∀ n, Continuous (fun z : T × E.obj X n => E.map (f z.1) n z.2) := by
  have h : Continuous[inferInstance,@compactlyGenerated.{u} _ (endTop E X Y)] f ↔
      Continuous[inferInstance,endTop E X Y] f :=
    ⟨fun hf => @Continuous.comp T (X ⟶ Y) (X ⟶ Y) _ (@compactlyGenerated.{u} _ (endTop E X Y)) (endTop E X Y) f id
      (@continuous_from_kification_id.{u} _ (endTop E X Y)) hf,
     fun hf => @intoK.{u} T (X ⟶ Y) _ (endTop E X Y) _ f hf⟩
  rw [h,endTop,continuous_induced_rng,continuous_pi_iff]
  apply forall_congr'
  intro n
  let A := E.obj X n
  have : UCompactlyGeneratedSpace.{u} A := (hc X n).1
  let e := Homeomorph.prodComm A T
  have : UCompactlyGeneratedSpace.{u} (A × T) := compactlyGenerated_prod_compact T
  have : UCompactlyGeneratedSpace.{u} (T × A) :=
    uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced
  have law := expLaw (fun t => (E.map (f t) n).hom)
  rw [← eq_compactlyGenerated.{u} (X := T × E.obj X n)] at law
  exact law

def mapping (c : Concrete E) : Mapping E where
  top X Y := @compactlyGenerated.{u} _ (endTop E X Y)
  zero X Y := (c.zero X Y).choose
  constant X Y := (c.zero X Y).choose_spec
  probes _ _ := endProbe c.cg
  convenient X Y := by
    refine ⟨@compactlyGenerated_kification.{u} _ (endTop E X Y),?_⟩
    intro K a b
    have ha := (endProbe c.cg K (X := X) (Y := Y) a).mp a.continuous
    have hb := (endProbe c.cg K (X := X) (Y := Y) b).mp b.continuous
    convert isClosed_iInter (fun n => isClosed_iInter (fun x : E.obj X n =>
      (c.cg Y n).2 K ⟨_,(ha n).comp (continuous_id.prodMk (continuous_const (y := x)))⟩
        ⟨_,(hb n).comp (continuous_id.prodMk (continuous_const (y := x)))⟩)) using 1
    ext k
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    exact ⟨fun h n x => congrArg (fun f : X ⟶ Y => E.map f n x) h,fun h => c.ext h⟩


theorem continuousComposition (H : Mapping E) (X Y Z : D) :
    Continuous (X := Spaces.product (H.space X Y) (H.space Y Z)) (Y := H.space X Z)
      (fun z => (show X ⟶ Y from z.1) ≫ (show Y ⟶ Z from z.2)) := by
  refine @continuous_from_compactlyGenerated.{u} (H.space X Y × H.space Y Z) (H.space X Z) _ _ _ ?_
  intro T f
  apply (H.probes X Z T _).mpr
  let := H.top X Y
  let := H.top Y Z
  have a := (H.probes X Y T (fun t => (f t).1)).mp (continuous_fst.comp f.continuous)
  have b := (H.probes Y Z T (fun t => (f t).2)).mp (continuous_snd.comp f.continuous)
  intro n
  apply ((b n).comp (continuous_fst.prodMk (a n))).congr
  intro z
  exact congrArg (fun k : BasedMap (E.obj X n) (E.obj Z n) => k z.2)
    (E.comp (X := X) (Y := Y) (Z := Z) (f z.1).1 (f z.1).2 n).symm

theorem composition (c : Concrete E) (H : Mapping E) (X Y Z : D) :
    ∃ d : BasedMap (smash (H.space X Y) (H.space Y Z)) (H.space X Z),
      ∀ (f : X ⟶ Y) (g : Y ⟶ Z), d (Quot.mk _ (f,g)) = f ≫ g := by
  let F (z : (H.space X Y) × (H.space Y Z)) :=
    (show X ⟶ Y from z.1) ≫ (show Y ⟶ Z from z.2)
  have zero (z : (H.space X Y) × (H.space Y Z))
      (hz : z.1 = H.zero X Y ∨ z.2 = H.zero Y Z) : F z = H.zero X Z := by
    apply c.ext
    intro n x
    unfold F
    rw [E.comp,H.constant]
    change E.map z.2 n (E.map z.1 n x) = _
    rcases hz with h|h
    · rw [h,H.constant,BasedMap.point_eq]
    · rw [h,H.constant]
  exact ⟨⟨⟨Quot.lift F (fun z w h => (zero z h.1).trans (zero w h.2).symm),
      @continuous_quot_lift (H.space X Y × H.space Y Z) (H.space X Z)
        (compactlyGenerated.{u} _) _ _ F _ (continuousComposition H X Y Z)⟩,
      zero _ (.inl rfl)⟩,fun _ _ => rfl⟩


section Powers
open TopologicalSpace Topology
variable {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]

def powerSpace (K : Type) [TopologicalSpace K] (A : BasedSpace.{u}) : BasedSpace.{u} :=
  letI : TopologicalSpace C(K,A) := compactlyGenerated.{u} C(K,A)
  based C(K,A) (ContinuousMap.const K A.point)

def value {A : BasedSpace.{u}} (f : powerSpace K A) : C(K,A) := f

omit [CompactSpace K] [T2Space K] in
theorem valueContinuous {A : BasedSpace.{u}} :
    Continuous (value (K := K) (A := A)) :=
  @continuous_from_kification_id.{u} C(K,A) ContinuousMap.compactOpen

theorem powerCG {A : BasedSpace.{u}} (h : IsCGWH A) : IsCGWH (powerSpace K A) := by
  refine ⟨@compactlyGenerated_kification.{u} C(K,A) _,?_⟩
  intro T a b
  convert isClosed_iInter (fun k : K => h.2 T
    ⟨_,(valueContinuous.comp a.continuous).eval_const k⟩
    ⟨_,(valueContinuous.comp b.continuous).eval_const k⟩) using 1
  ext t
  simp only [Set.mem_ofPred_eq,Set.mem_iInter]
  exact ⟨fun h k => congrArg (fun f : powerSpace K A => value f k) h,
    fun h => ContinuousMap.ext h⟩

def curryK {T : Type*} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {A : BasedSpace.{u}} (f : T → K → A)
    (h : Continuous (fun x : T × K => f x.1 x.2)) : C(T,powerSpace K A) :=
  let g : T → C(K,A) := fun t => ⟨f t,h.comp (continuous_const.prodMk continuous_id)⟩
  ⟨g,@intoK.{u} T C(K,A) _ ContinuousMap.compactOpen _ g (ContinuousMap.continuous_of_continuous_uncurry (f := g) h)⟩

theorem compactLeft (L : Type) [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (A : Type u) [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A] :
    UCompactlyGeneratedSpace.{u} (L × A) := by
  let : UCompactlyGeneratedSpace.{u} (A × ULift.{u} L) := compactlyGenerated_prod_compact _
  let e : A × ULift.{u} L ≃ₜ L × A :=
    (Homeomorph.prodCongr (Homeomorph.refl A) Homeomorph.ulift).trans (Homeomorph.prodComm A L)
  exact uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced

def powerAction (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {A B : BasedSpace.{u}} {L : Type} [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (ha : IsCGWH A) (f : C(L × A,B)) :
    C(L × powerSpace K A,powerSpace K B) :=
  let _ := (powerCG (K := K) ha).1
  let _ := compactLeft L (powerSpace K A)
  curryK (fun z k => f (z.1,value z.2 k)) (f.continuous.comp
    (continuous_fst.fst.prodMk ((valueContinuous.comp continuous_fst.snd).eval continuous_snd)))

def seqPower (X : Seq.{u}) (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    Seq.{u} where
  obj := {
    stage := fun n => powerSpace K (X.obj.stage n)
    structureMap := fun n => suspDesc
      (powerAction K (X.property n)
        ((X.obj.structureMap n).hom.comp ⟨_,continuous_suspMk _⟩)) (by
        rintro ⟨t,x⟩ h
        apply ContinuousMap.ext
        intro k
        change X.obj.structureMap n (suspMk _ t (value x k)) = (X.obj.stage (n+1)).point
        have hz : t = 0 ∨ t = 1 ∨ value x k = (X.obj.stage n).point :=
          h.imp_right (Or.imp_right (fun hx => congrArg
            (fun z : powerSpace K (X.obj.stage n) => value z k) hx))
        rw [suspMk_eq_point hz,BasedMap.point_eq]) }
  property n := powerCG (X.property n)

def orthPower (X : OrthogonalSpectrum.{u}) (K : Type) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] : OrthogonalSpectrum.{u} :=
  ⟨{ level := fun n => powerSpace K (X.val.level n)
     act := fun {m n} j x => powerAction K (X.property.convenient m)
       (B := X.val.level n) ⟨_,X.property.continuous m n⟩ (j,x) },
   { convenient := fun n => powerCG (X.property.convenient n)
     continuous := fun m n => (powerAction K (X.property.convenient m)
       (B := X.val.level n) ⟨_,X.property.continuous m n⟩).continuous
     infinity := fun m n x => ContinuousMap.ext fun k => X.property.infinity m n (value x k)
     based := fun j => ContinuousMap.ext fun _ => X.property.based j
     identity := fun n x => ContinuousMap.ext fun k => X.property.identity n (value x k)
     composition := fun j i x => ContinuousMap.ext fun k => X.property.composition j i (value x k) }⟩


structure Power (E : Levels D) (X : D) (K : Type) [TopologicalSpace K] where
  obj : D
  coord : ∀ n, E.obj obj n ≃ₜ powerSpace K (E.obj X n)
  ev : K → (obj ⟶ X)
  eval : ∀ k n x, E.map (ev k) n x = value (coord n x) k
  lift : ∀ {Y : D} (f : K → (Y ⟶ X)),
    (∀ n, Continuous (fun z : E.obj Y n × K => E.map (f z.2) n z.1)) →
    ∃ g : Y ⟶ obj, ∀ n y k, value (coord n (E.map g n y)) k = E.map (f k) n y

def evalBased {A : BasedSpace.{u}} (k : K) : BasedMap (powerSpace K A) A :=
  ⟨⟨fun x => value x k,valueContinuous.eval_const k⟩,rfl⟩

def liftBased {A B : BasedSpace.{u}} (ha : IsCGWH A) (f : K → BasedMap A B)
    (h : Continuous (fun z : A × K => f z.2 z.1)) : BasedMap A (powerSpace K B) :=
  let _ := ha.1
  ⟨curryK (fun x k => f k x) h,ContinuousMap.ext fun k => (f k).point_eq⟩

def seqPowers (X : Seq.{u}) (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    Power seq X K where
  obj := seqPower X K
  coord _ := Homeomorph.refl _
  ev k := ObjectProperty.homMk ⟨fun n => evalBased (A := X.obj.stage n) k,fun _ _ _ => rfl⟩
  eval _ _ _ := rfl
  lift {Y} f h := by
    let g : SpectrumMap Y.obj (seqPower X K).obj :=
      ⟨fun n => liftBased (Y.property n) (fun k => (f k).hom.level n) (h n),
        fun n t x => ContinuousMap.ext fun k => (f k).hom.commute n t x⟩
    exact ⟨ObjectProperty.homMk g,fun _ _ _ => rfl⟩

def orthPowers (X : OrthogonalSpectrum.{u}) (K : Type) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] : Power orth X K where
  obj := orthPower X K
  coord _ := Homeomorph.refl _
  ev k := ⟨fun n => evalBased (A := X.val.level n) k,fun _ _ => rfl⟩
  eval _ _ _ := rfl
  lift {Y} f h := by
    let g : Map Y (orthPower X K) :=
      ⟨fun n => liftBased (Y.property.convenient n) (fun k => (f k).level n) (h n),
        fun j x => ContinuousMap.ext fun k => (f k).natural j x⟩
    exact ⟨g,fun _ _ _ => rfl⟩

def Powers (E : Levels D) :=
  ∀ (X : D) (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K], Power E X K

omit [CompactSpace K] [T2Space K] in
theorem power_ext (c : Concrete E) (P : Power E X K) {f g : Y ⟶ P.obj}
    (h : ∀ n x k, value (P.coord n (E.map f n x)) k =
      value (P.coord n (E.map g n x)) k) : f = g := by
  apply c.ext
  intro n x
  apply (P.coord n).injective
  exact ContinuousMap.ext (h n x)


def endpoint : Bool → I
  | false => 0
  | true => 1

private def vertex (b : Bool) : P202Specs.Topology.CubeBoundary 1 :=
  ⟨fun _ => endpoint b, ⟨0,by cases b <;> simp [endpoint]⟩⟩

private theorem vertexSurj : Function.Surjective vertex := by
  intro x
  obtain ⟨i,h⟩ := x.property
  rcases h with h|h
  · exact ⟨false,Subtype.ext (funext fun j => h.symm.trans
      (congrArg x.val (Subsingleton.elim i j)))⟩
  · exact ⟨true,Subtype.ext (funext fun j => h.symm.trans
      (congrArg x.val (Subsingleton.elim i j)))⟩

theorem pathLift {V : Type u} [TopologicalSpace V] {n : ℕ}
    (a : C(Disk n,C(I,V))) (b : C(Disk n × I,C(Bool,V)))
    (h : ∀ x k, a x (endpoint k) = b (x,0) k) :
    ∃ L : C(Disk n × I,C(I,V)), (∀ x, L (x,0) = a x) ∧
      ∀ z k, L z (endpoint k) = b z k := by
  let S := P202Specs.Topology.CubeBoundary 1
  let : Finite ↥S := Finite.of_surjective vertex vertexSurj
  choose v hv using vertexSurj
  have inj : Function.Injective vertex := by
    intro i j hij
    have hh := congrArg (fun z : ↥S => z.val 0) hij
    cases i <;> cases j
    · rfl
    · exact False.elim (zero_ne_one hh)
    · exact False.elim (one_ne_zero hh)
    · rfl
  let A : C(Disk 1,C(Disk n,V)) :=
    ⟨fun z => ⟨fun x => a x (z 0),a.continuous.eval_const _⟩,
      ContinuousMap.continuous_of_continuous_uncurry _
        ((a.continuous.comp continuous_snd).eval ((continuous_apply 0).comp continuous_fst))⟩
  let B : C(↥S × I,C(Disk n,V)) :=
    ⟨fun z => ⟨fun x => b (x,z.2) (v z.1),
      (b.continuous.comp (continuous_id.prodMk continuous_const)).eval_const _⟩,
      ContinuousMap.continuous_of_continuous_uncurry _
        ((b.continuous.comp (continuous_snd.prodMk continuous_fst.snd)).eval
          (continuous_of_discreteTopology.comp continuous_fst.fst))⟩
  obtain ⟨F,hF0,hF⟩ := cubeHEP A B (by
    intro x
    apply ContinuousMap.ext
    intro y
    exact (h y (v x)).symm.trans
      (congrArg (a y) (congrArg (fun z : ↥S => z.val 0) (hv x))))
  let L : C(Disk n × I,C(I,V)) :=
    ⟨fun z => ⟨fun t => F (fun _ => t,z.2) z.1,
      (F.continuous.comp ((continuous_pi fun _ => continuous_id).prodMk continuous_const)).eval_const _⟩,
      ContinuousMap.continuous_of_continuous_uncurry _
        ((F.continuous.comp ((continuous_pi fun _ => continuous_snd).prodMk
          continuous_fst.snd)).eval continuous_fst.fst)⟩
  refine ⟨L,fun x => ContinuousMap.ext fun t => congrArg
    (fun f : C(Disk n,V) => f x) (hF0 (fun _ => t)),?_⟩
  intro z k
  exact (congrArg (fun f : C(Disk n,V) => f z.1) (hF (vertex k) z.2)).trans
    (congrArg (b z) (inj (hv (vertex k))))


theorem endpointFib (P : Power E X I) (B : Power E X Bool)
    (p : P.obj ⟶ B.obj)
    (h : ∀ n x k, value (B.coord n (E.map p n x)) k =
      value (P.coord n x) (endpoint k)) : fib E p := by
  intro m n a b hab
  let A : C(Disk n,C(I,E.obj X m)) :=
    ⟨_,valueContinuous.comp ((P.coord m).continuous.comp a.continuous)⟩
  let F : C(Disk n × I,C(Bool,E.obj X m)) :=
    ⟨_,valueContinuous.comp ((B.coord m).continuous.comp b.continuous)⟩
  obtain ⟨L,h0,hL⟩ := pathLift A F (by
    intro x k
    exact (h m (a x) k).symm.trans (congrArg
      (fun y => value (B.coord m y) k) (DFunLike.congr_fun hab x)))
  let l : C(Disk n × I,E.obj P.obj m) :=
    ⟨fun z => (P.coord m).symm (L z), (P.coord m).symm.continuous.comp (@intoK.{u} (Disk n × I) C(I,E.obj X m) _ ContinuousMap.compactOpen _ L L.continuous)⟩
  refine ⟨l,ContinuousMap.ext fun x => ?_,ContinuousMap.ext fun z => ?_⟩
  · exact (congrArg (P.coord m).symm (h0 x)).trans ((P.coord m).symm_apply_apply _)
  · apply (B.coord m).injective
    apply ContinuousMap.ext
    intro k
    apply (h m (l z) k).trans
    have e : P.coord m (l z) = L z := (P.coord m).apply_symm_apply _
    exact (congrArg (fun y => value y (endpoint k)) e).trans (hL z k)

theorem terminalFib (T : Power E Y Empty) (f : X ⟶ T.obj) : fib E f := by
  intro m n a b h
  refine ⟨⟨fun z => a z.1,a.continuous.comp continuous_fst⟩,rfl,?_⟩
  apply ContinuousMap.ext
  intro z
  exact (T.coord m).injective (ContinuousMap.ext fun k => nomatch k)

theorem hasRetraction (c : Concrete E) (W : Powers E) (i : X ⟶ Y) (hi : (fib E).llp i) :
    ∃ r : Y ⟶ X, i ≫ r = 𝟙 X := by
  let T := W X Empty
  obtain ⟨f,_⟩ := c.zero X T.obj
  obtain ⟨g,_⟩ := c.zero Y T.obj
  have sq : CommSq (𝟙 X) i f g :=
    ⟨power_ext c T (fun _ _ k => nomatch k)⟩
  have := hi f (terminalFib T f)
  exact ⟨sq.lift,sq.fac_left⟩

theorem endpointArrow (P : Power E X I) (B : Power E X Bool) :
    ∃ p : P.obj ⟶ B.obj, fib E p ∧
      ∀ n x k, value (B.coord n (E.map p n x)) k =
        value (P.coord n x) (endpoint k) := by
  obtain ⟨p,hp⟩ := B.lift (fun k => P.ev (endpoint k)) (fun n =>
    continuous_prod_of_discrete_right.mpr (fun k => (E.map (P.ev (endpoint k)) n).hom.continuous))
  have h := fun n x k => (hp n x k).trans (P.eval (endpoint k) n x)
  exact ⟨p,endpointFib P B p h,h⟩


theorem pathHomotopy (c : Concrete E) (W : Powers E) (i : X ⟶ Y) (hi : (fib E).llp i)
    (a b : Y ⟶ Y) (hab : i ≫ a = i ≫ b) (n : ℕ) :
    (E.map a n).hom.Homotopic (E.map b n).hom := by
  let P := W Y I
  let B := W Y Bool
  obtain ⟨p,hp,he⟩ := endpointArrow P B
  let pair : Bool → (Y ⟶ Y) := fun k => if k then b else a
  obtain ⟨f,hf⟩ := P.lift (fun _ => i ≫ a) (fun m =>
    (E.map (i ≫ a) m).hom.continuous.comp continuous_fst)
  obtain ⟨g,hg⟩ := B.lift pair (fun m =>
    continuous_prod_of_discrete_right.mpr (fun k => (E.map (pair k) m).hom.continuous))
  have sq : CommSq f i p g := by
    constructor
    apply power_ext c B
    intro m x k
    have h : i ≫ a = i ≫ pair k := by cases k; exact rfl; exact hab
    rw [E.comp,E.comp]
    exact (he m _ k).trans ((hf m x _).trans ((congrArg
      (fun t : X ⟶ Y => E.map t m x) h).trans (by
        rw [E.comp]
        exact (hg m _ k).symm)))
  have := hi p hp
  let L := sq.lift
  have ends (x : E.obj Y n) (k : Bool) :
      value (P.coord n (E.map L n x)) (endpoint k) = E.map (pair k) n x := by
    have w : L ≫ p = g := sq.fac_right
    have eq := congrArg (fun t : Y ⟶ B.obj => E.map t n x) w
    rw [E.comp] at eq
    exact (he n _ k).symm.trans ((congrArg (fun y => value (B.coord n y) k) eq).trans (hg n x k))
  exact ⟨{ toFun := fun z => value (P.coord n (E.map L n z.2)) z.1
           continuous_toFun := (valueContinuous.comp ((P.coord n).continuous.comp
             ((E.map L n).hom.continuous.comp continuous_snd))).eval continuous_fst
           map_zero_left := fun x => ends x false
           map_one_left := fun x => ends x true }⟩

theorem llpEquivalence (c : Concrete E) (W : Powers E) (i : X ⟶ Y) (hi : (fib E).llp i)
    (n : ℕ) : P202Specs.Topology.HasHomotopyInverse (E.map i n).hom := by
  obtain ⟨r,hr⟩ := hasRetraction c W i hi
  have h := pathHomotopy c W i hi (r ≫ i) (𝟙 Y) (by rw [← Category.assoc,hr]; simp) n
  rw [E.comp,E.ident] at h
  refine ⟨(E.map r n).hom,?_,h⟩
  change ((E.map r n).comp (E.map i n)).hom.Homotopic _
  rw [← E.comp,hr,E.ident]
  exact ContinuousMap.Homotopic.refl _

theorem cylinderCells (c : Concrete E) (W : Powers E) (J : System E cyl) :
    cells (gens J) ≤ weak E := by
  have h : cells (gens J) ≤ (fib E).llp := by
    rw [← cylinderRight J]
    exact transfiniteCompositions_pushouts_coproducts_le_llp_rlp _
  exact fun _ _ i hi n => HWeakLaws.ofHomotopyInverse (llpEquivalence c W i (h i hi) n)

theorem sequentialCells (J : System seq.{u} cyl) : cells (gens J) ≤ weak seq :=
  cylinderCells seqConcrete seqPowers J

theorem orthogonalCells (J : System orth.{u} cyl) : cells (gens J) ≤ weak orth :=
  cylinderCells orthConcrete orthPowers J


def family (E : Levels D) (f : K → (X ⟶ Y)) : Prop :=
  ∀ n, Continuous (fun z : E.obj X n × K => E.map (f z.2) n z.1)

theorem family_iff (c : Concrete E) (P : Power E Y K) (f : K → (X ⟶ Y)) :
    family E f ↔ ∃ g : X ⟶ P.obj, ∀ k, g ≫ P.ev k = f k := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := P.lift f h
    refine ⟨g,fun k => c.ext ?_⟩
    intro n x
    rw [E.comp]
    exact (P.eval k n _).trans (hg n x k)
  · rintro ⟨g,hg⟩ n
    apply ((valueContinuous.comp ((P.coord n).continuous.comp
      ((E.map g n).hom.continuous.comp (continuous_fst (Y := K))))).eval continuous_snd).congr
    intro z
    change value (P.coord n (E.map g n z.1)) z.2 = E.map (f z.2) n z.1
    rw [← hg,E.comp]
    exact (P.eval _ _ _).symm

omit [CompactSpace K] [T2Space K] in
theorem powerUnique (c : Concrete E) (P : Power E Y K) {a b : X ⟶ P.obj}
    (h : ∀ k, a ≫ P.ev k = b ≫ P.ev k) : a = b := by
  apply power_ext c P
  intro n x k
  have e := congrArg (fun f : X ⟶ Y => E.map f n x) (h k)
  rw [E.comp,E.comp] at e
  exact (P.eval _ _ _).symm.trans (e.trans (P.eval _ _ _))

theorem freeFamily {L : TopCat.{0}} [FirstCountableTopology L]
    (c : Concrete E) (W : Powers E) (A : FreeAt E m L) (f : K → (A.obj ⟶ Y)) :
    family E f ↔ Continuous (fun z : L × K => evalGen A (f z.2) z.1) := by
  constructor
  · intro h
    exact (h m).comp ((A.gen.continuous.comp continuous_fst).prodMk continuous_snd)
  · intro h
    let P := W Y K
    let u : C(L,E.obj P.obj m) := ⟨_,(P.coord m).symm.continuous.comp
      (curryK (A := E.obj Y m) (fun x k => evalGen A (f k) x) h).continuous⟩
    obtain ⟨g,hg⟩ := (A.universal P.obj).2 u
    apply (family_iff c P f).mpr
    refine ⟨g,fun k => (A.universal Y).1 ?_⟩
    change evalGen A (g ≫ P.ev k) = _
    rw [evalPost, show evalGen A g = u from hg]
    apply ContinuousMap.ext
    intro x
    exact (P.eval k m (u x)).trans (congrArg
      (fun z : powerSpace K (E.obj Y m) => value z k) ((P.coord m).apply_symm_apply _))

theorem familyContinuous (H : Mapping E) (f : K → (X ⟶ Y)) :
    Continuous (Y := H.space X Y) f ↔ family E f := by
  let T := CompHaus.of (ULift.{u} K)
  have e := H.probes X Y T (fun t => f t.down)
  constructor
  · intro h n
    exact (e.mp (h.comp continuous_uliftDown) n).comp
      ((continuous_uliftUp.comp continuous_snd).prodMk continuous_fst)
  · intro h
    have hc := e.mpr (fun n => (h n).comp
      (continuous_snd.prodMk (continuous_uliftDown.comp continuous_fst)))
    let := H.top X Y
    exact hc.comp continuous_uliftUp
end Powers


section Parametric
variable {A B : D}

abbrev squares (H : Mapping E) (i : A ⟶ B) (p : X ⟶ Y) : Type u :=
  {q : (A ⟶ X) × (B ⟶ Y) // q.1 ≫ p = i ≫ q.2}

@[instance_reducible] def squareTop (H : Mapping E) (i : A ⟶ B) (p : X ⟶ Y) :
    TopologicalSpace (squares H i p) :=
  letI := H.top A X
  letI := H.top B Y
  compactlyGenerated.{u} {q : (A ⟶ X) × (B ⟶ Y) // q.1 ≫ p = i ≫ q.2}

theorem squareContinuous (H : Mapping E) (i : A ⟶ B) (p : X ⟶ Y) :
    Continuous[(H.top B X),squareTop H i p]
      (fun f => (⟨(i ≫ f, f ≫ p),Category.assoc _ _ _⟩ : squares H i p)) := by
  let := H.top A X
  let := H.top B Y
  let := H.top B X
  have : UCompactlyGeneratedSpace.{u} (B ⟶ X) := (H.convenient B X).1
  have h₁ : Continuous (fun f : B ⟶ X => i ≫ f) := by
    apply continuous_from_uCompactlyGeneratedSpace.{u}
    intro T f
    apply (H.probes A X T _).mpr
    intro n
    apply (((H.probes B X T f).mp f.continuous n).comp
      (continuous_fst.prodMk ((E.map i n).hom.continuous.comp continuous_snd))).congr
    intro z
    exact congrArg (fun m : BasedMap (E.obj A n) (E.obj X n) => m z.2)
      (E.comp i (f z.1) n).symm
  have h₂ : Continuous (fun f : B ⟶ X => f ≫ p) := by
    apply continuous_from_uCompactlyGeneratedSpace.{u}
    intro T f
    apply (H.probes B Y T _).mpr
    intro n
    apply ((E.map p n).hom.continuous.comp ((H.probes B X T f).mp f.continuous n)).congr
    intro z
    exact congrArg (fun m : BasedMap (E.obj B n) (E.obj Y n) => m z.2)
      (E.comp (f z.1) p n).symm
  exact intoK ((h₁.prodMk h₂).subtype_mk (fun f => Category.assoc i f p))

def paramLift (E : Levels D) (i : A ⟶ B) (p : X ⟶ Y) (t : Test) : Prop :=
  ∀ (a : t.src → (B ⟶ X)) (b : t.tgt → (A ⟶ X)) (d : t.tgt → (B ⟶ Y)),
    family E a → family E b → family E d →
    (∀ z, b z ≫ p = i ≫ d z) → (∀ z, i ≫ a z = b (t.inc z)) →
    (∀ z, a z ≫ p = d (t.inc z)) →
    ∃ l : t.tgt → (B ⟶ X), family E l ∧ (∀ z, l (t.inc z) = a z) ∧
      (∀ z, i ≫ l z = b z) ∧ ∀ z, l z ≫ p = d z

def squareMap (H : Mapping E) (i : A ⟶ B) (p : X ⟶ Y) :
    letI := H.top B X
    letI := squareTop H i p
    C((B ⟶ X),squares H i p) :=
  letI := H.top B X
  letI := squareTop H i p
  ⟨_,squareContinuous H i p⟩

theorem squareLift (H : Mapping E) (i : A ⟶ B) (p : X ⟶ Y)
    (t : Test) [CompactSpace t.src] [T2Space t.src] [CompactSpace t.tgt] [T2Space t.tgt]
    (h : paramLift E i p t) :
    letI := H.top B X
    letI := squareTop H i p
    lifts t (squareMap H i p) := by
  let := H.top A X
  let := H.top B Y
  let := H.top B X
  let traw : TopologicalSpace (squares H i p) := inferInstance
  let proj : Continuous[squareTop H i p,inferInstance] (fun x : squares H i p => x.val) :=
    @Continuous.comp (squares H i p) (squares H i p) _ (squareTop H i p) traw _ id Subtype.val
      continuous_subtype_val (@continuous_from_kification_id.{u} _ traw)
  let := squareTop H i p
  intro a b hab
  have hb := proj.comp b.continuous
  obtain ⟨l,hl,e,e₁,e₂⟩ := h a (fun z => (b z).val.1) (fun z => (b z).val.2)
    ((familyContinuous H a).mp a.continuous)
    ((familyContinuous H _).mp (hb.fst))
    ((familyContinuous H _).mp (hb.snd))
    (fun z => (b z).property)
    (fun z => congrArg (fun w : squares H i p => w.val.1) (DFunLike.congr_fun hab z))
    (fun z => congrArg (fun w : squares H i p => w.val.2) (DFunLike.congr_fun hab z))
  exact ⟨⟨l,(familyContinuous H _).mpr hl⟩,ContinuousMap.ext e,
    ContinuousMap.ext fun z => Subtype.ext (Prod.ext (e₁ z) (e₂ z))⟩


theorem sm7OfParam (H : Mapping E)
    (test : ∀ {A B X Y : D} (i : A ⟶ B) (p : X ⟶ Y), cof E i → fib E p →
      (∀ n, paramLift E i p (cyl n)) ∧
      (weak E i ∨ weak E p → ∀ n, paramLift E i p (bd n))) : sm7 H := by
  intro A B X Y i p hi hp
  let := H.top A X
  let := H.top B Y
  let := H.top B X
  let := squareTop H i p
  obtain ⟨hc,hb⟩ := test i p hi hp
  refine ⟨squareMap H i p,fun _ => rfl,fun n => ?_,fun h => weakOfBoundary (fun n => ?_)⟩
  · exact @squareLift D _ E X Y A B H i p (cyl n)
      (inferInstanceAs (CompactSpace (Disk n))) (inferInstanceAs (T2Space (Disk n)))
      (inferInstanceAs (CompactSpace (Disk n × I))) (inferInstanceAs (T2Space (Disk n × I))) (hc n)
  · exact @squareLift D _ E X Y A B H i p (bd n)
      (isCompact_iff_compactSpace.mp (closedBoundary n).isCompact)
      (inferInstanceAs (T2Space (Cube.boundary (Fin n))))
      (inferInstanceAs (CompactSpace (Disk n))) (inferInstanceAs (T2Space (Disk n))) (hb h n)


theorem evalFamily {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (c : Concrete E) (P : Power E X K) (f : A ⟶ P.obj) :
    family E (fun k => f ≫ P.ev k) :=
  (family_iff c P _).mpr ⟨f,fun _ => rfl⟩

theorem powerTransition {K L : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L] (c : Concrete E)
    (P : Power E X K) (Q : Power E Y L) (p : X ⟶ Y) (j : C(L,K)) :
    ∃ q : P.obj ⟶ Q.obj, ∀ k, q ≫ Q.ev k = P.ev (j k) ≫ p := by
  apply (family_iff c Q _).mp
  intro n
  have h := evalFamily c P (𝟙 P.obj) n
  simp only [Category.id_comp] at h
  apply ((E.map p n).hom.continuous.comp
    (h.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd)))).congr
  intro z
  exact congrArg (fun f : BasedMap (E.obj P.obj n) (E.obj Y n) => f z.1)
    (E.comp (P.ev (j z.2)) p n).symm

set_option maxHeartbeats 600000 in
theorem paramArrow [HasPullbacks D] (c : Concrete E) (W : Powers E)
    (p : X ⟶ Y) (t : Test) [CompactSpace t.src] [T2Space t.src]
    [CompactSpace t.tgt] [T2Space t.tgt] :
    ∃ (R S : D) (r : R ⟶ S), ∀ {A B : D} (i : A ⟶ B),
      paramLift E i p t ↔ HasLiftingProperty i r := by
  let P := W X t.tgt
  let Q := W X t.src
  let U := W Y t.tgt
  let V := W Y t.src
  obtain ⟨f,hf⟩ := powerTransition c P Q (𝟙 X) t.inc
  obtain ⟨g,hg⟩ := powerTransition c P U p (ContinuousMap.id _)
  obtain ⟨u,hu⟩ := powerTransition c Q V p (ContinuousMap.id _)
  obtain ⟨v,hv⟩ := powerTransition c U V (𝟙 Y) t.inc
  simp only [Category.comp_id,ContinuousMap.id_apply] at hf hg hu hv
  have w : f ≫ u = g ≫ v := by
    apply powerUnique c V
    intro k
    simp only [Category.assoc,hu,hv,← Category.assoc f,hf,hg]
  let r := pullback.lift f g w
  have rf : r ≫ pullback.fst u v = f := pullback.lift_fst _ _ _
  have rg : r ≫ pullback.snd u v = g := pullback.lift_snd _ _ _
  refine ⟨_,_,r,fun {A B} i => ?_⟩
  constructor
  · intro h
    refine ⟨fun {b a} sq => ?_⟩
    let s := a ≫ pullback.fst u v
    let d := a ≫ pullback.snd u v
    have e₁ : s ≫ u = d ≫ v := by simp [s,d,pullback.condition]
    have e₂ : i ≫ s = b ≫ f := by
      unfold s
      rw [← Category.assoc,← sq.w,Category.assoc,rf]
    have e₃ : i ≫ d = b ≫ g := by
      unfold d
      rw [← Category.assoc,← sq.w,Category.assoc,rg]
    obtain ⟨l,hl,ls,lb,ld⟩ := h _ _ _ (evalFamily c Q s) (evalFamily c P b)
      (evalFamily c U d)
      (fun k => by rw [Category.assoc,← hg,← Category.assoc,← e₃,Category.assoc])
      (fun k => by rw [← Category.assoc,e₂,Category.assoc,hf])
      (fun k => by rw [Category.assoc,← hu,← Category.assoc,e₁,Category.assoc,hv])
    obtain ⟨z,hz⟩ := (family_iff c P l).mp hl
    refine ⟨⟨⟨z,powerUnique c P (fun k => by rw [Category.assoc,hz,lb]),?_⟩⟩⟩
    apply pullback.hom_ext
    · rw [Category.assoc,rf]
      exact powerUnique c Q (fun k => by rw [Category.assoc,hf,hz,ls])
    · rw [Category.assoc,rg]
      exact powerUnique c U (fun k => by rw [Category.assoc,hg,← Category.assoc,hz,ld])
  · intro h a b d ha hb hd e e₁ e₂
    obtain ⟨a',ha'⟩ := (family_iff c Q a).mp ha
    obtain ⟨b',hb'⟩ := (family_iff c P b).mp hb
    obtain ⟨d',hd'⟩ := (family_iff c U d).mp hd
    have m : a' ≫ u = d' ≫ v := powerUnique c V (fun k => by
      rw [Category.assoc,Category.assoc,hu,hv,← Category.assoc,ha',hd',e₂])
    have sq : CommSq b' i r (pullback.lift a' d' m) := by
      constructor
      apply pullback.hom_ext
      · rw [Category.assoc,rf,Category.assoc,pullback.lift_fst]
        exact powerUnique c Q (fun k => by rw [Category.assoc,Category.assoc,hf,hb',ha',e₁])
      · rw [Category.assoc,rg,Category.assoc,pullback.lift_snd]
        exact powerUnique c U (fun k => by
          rw [Category.assoc,Category.assoc,hg,← Category.assoc,hb',hd',e])
    have l₁ : sq.lift ≫ f = a' := by
      rw [← rf,← Category.assoc,sq.fac_right,pullback.lift_fst]
    have l₂ : sq.lift ≫ g = d' := by
      rw [← rg,← Category.assoc,sq.fac_right,pullback.lift_snd]
    exact ⟨_,evalFamily c P sq.lift,fun k => by rw [← hf,← Category.assoc,l₁,ha'],
      fun k => by rw [← Category.assoc,sq.fac_left,hb'],
      fun k => by rw [Category.assoc,← hg,← Category.assoc,l₂,hd']⟩


theorem paramGenerated [HasPullbacks D] (c : Concrete E) (W : Powers E)
    {s : ℕ → Test} (G : System E s)
    (i : A ⟶ B) (p : X ⟶ Y) (t : Test)
    [CompactSpace t.src] [T2Space t.src] [CompactSpace t.tgt] [T2Space t.tgt]
    (hi : (gens G).rlp.llp i) (h : ∀ m n, paramLift E (G m n).arrow p t) :
    paramLift E i p t := by
  obtain ⟨R,S,r,e⟩ := paramArrow c W p t
  apply (e i).mpr
  apply hi r
  rintro _ _ _ ⟨⟨m,n⟩⟩
  exact (e _).mp (h m n)

def spaceBox {U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
    (p : C(U,V)) (s t : Test) : Prop :=
  ∀ (a : C(s.tgt × t.src,U)) (b : C(s.src × t.tgt,U)) (d : C(s.tgt × t.tgt,V)),
    (∀ x y, p (b (x,y)) = d (s.inc x,y)) →
    (∀ x y, a (s.inc x,y) = b (x,t.inc y)) →
    (∀ x y, p (a (x,y)) = d (x,t.inc y)) →
    ∃ L : C(s.tgt × t.tgt,U), (∀ x y, L (x,t.inc y) = a (x,y)) ∧
      (∀ x y, L (s.inc x,y) = b (x,y)) ∧ p.comp L = d

theorem freeParam (c : Concrete E) (W : Powers E) {s t : Test}
    [FirstCountableTopology s.src] [FirstCountableTopology s.tgt]
    [CompactSpace t.src] [T2Space t.src] [CompactSpace t.tgt] [T2Space t.tgt]
    (G : FreeTest E m s) (p : X ⟶ Y) (h : spaceBox (E.map p m).hom s t) :
    paramLift E G.arrow p t := by
  intro a b d ha hb hd e e₁ e₂
  obtain ⟨L,hL,hB,hp⟩ := h
    ⟨_,(freeFamily c W G.right a).mp ha⟩
    ⟨_,(freeFamily c W G.left b).mp hb⟩
    ⟨_,(freeFamily c W G.right d).mp hd⟩
    (fun x y => DFunLike.congr_fun
      (show (E.map p m).hom.comp (evalGen G.left (b y)) =
        (evalGen G.right (d y)).comp s.inc by rw [← evalPost,e,evalPre]) x)
    (fun x y => DFunLike.congr_fun
      (show (evalGen G.right (a y)).comp s.inc = evalGen G.left (b (t.inc y)) by
        rw [← evalPre G,e₁]) x)
    (fun x y => DFunLike.congr_fun
      (show (E.map p m).hom.comp (evalGen G.right (a y)) =
        evalGen G.right (d (t.inc y)) by rw [← evalPost,e₂]) x)
  choose l hl using fun y : t.tgt => (G.right.universal X).2
    (⟨fun x => L (x,y),L.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(s.tgt,E.obj X m))
  have lval (x y) : evalGen G.right (l y) x = L (x,y) := DFunLike.congr_fun (hl y) x
  refine ⟨l,(freeFamily c W G.right l).mpr (L.continuous.congr fun z =>
    (lval z.1 z.2).symm),?_,?_,?_⟩
  · intro y
    apply (G.right.universal X).1
    exact ContinuousMap.ext fun x => (lval _ _).trans (hL x y)
  · intro y
    apply (G.left.universal X).1
    change evalGen G.left _ = _
    rw [evalPre]
    exact ContinuousMap.ext fun x => (lval _ _).trans (hB x y)
  · intro y
    apply (G.right.universal Y).1
    change evalGen G.right _ = _
    rw [evalPost]
    exact ContinuousMap.ext fun x => (congrArg (E.map p m) (lval x y)).trans
      (DFunLike.congr_fun hp (x,y))


variable {U V : Type u} [TopologicalSpace U] [TopologicalSpace V] {p : C(U,V)}

class Good (t : Test) : Prop where
  compactSrc : CompactSpace t.src
  compactTgt : CompactSpace t.tgt
  hausSrc : T2Space t.src
  hausTgt : T2Space t.tgt
  firstSrc : FirstCountableTopology t.src
  firstTgt : FirstCountableTopology t.tgt
  inj : Function.Injective t.inc

attribute [local instance] Good.compactSrc Good.compactTgt Good.hausSrc Good.hausTgt
  Good.firstSrc Good.firstTgt

local instance (n : ℕ) : Good (bd n) :=
  ⟨isCompact_iff_compactSpace.mp (closedBoundary n).isCompact,
   inferInstanceAs (CompactSpace (Disk n)),inferInstanceAs (T2Space (Cube.boundary (Fin n))),
   inferInstanceAs (T2Space (Disk n)),inferInstanceAs (FirstCountableTopology (Cube.boundary (Fin n))),
   inferInstanceAs (FirstCountableTopology (Disk n)),fun _ _ h => Subtype.ext h⟩

local instance (n : ℕ) : Good (cyl n) :=
  ⟨inferInstanceAs (CompactSpace (Disk n)),inferInstanceAs (CompactSpace (Disk n × I)),
   inferInstanceAs (T2Space (Disk n)),inferInstanceAs (T2Space (Disk n × I)),
   inferInstanceAs (FirstCountableTopology (Disk n)),inferInstanceAs (FirstCountableTopology (Disk n × I)),
   fun _ _ h => congrArg (fun z : Disk n × I => z.1) h⟩

def faces (s t : Test) : Set (s.tgt × t.tgt) :=
  {z | z.1 ∈ Set.range s.inc ∨ z.2 ∈ Set.range t.inc}

theorem boxOfLifts {s t r : Test} [Good s] [Good t]
    (e : r.tgt ≃ₜ s.tgt × t.tgt)
    (he : ∀ z, e z ∈ faces s t ↔ z ∈ Set.range r.inc)
    (h : lifts r p) : spaceBox p s t := by
  intro a b d hb hab ha
  let Z := (s.tgt × t.src) ⊕ (s.src × t.tgt)
  let q : C(Z,↥(faces s t)) :=
    ⟨Sum.elim (fun z => ⟨(z.1,t.inc z.2),.inr ⟨_,rfl⟩⟩)
      (fun z => ⟨(s.inc z.1,z.2),.inl ⟨_,rfl⟩⟩),
      continuous_sum_dom.mpr
        ⟨(continuous_fst.prodMk (t.inc.continuous.comp continuous_snd)).subtype_mk _,
         ((s.inc.continuous.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩⟩
  have hq : IsQuotientMap q := by
    apply IsQuotientMap.of_surjective_continuous _ q.continuous
    rintro ⟨⟨x,y⟩,hxy⟩
    rcases (show x ∈ Set.range s.inc ∨ y ∈ Set.range t.inc from hxy) with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨.inr (x,y),rfl⟩
    · exact ⟨.inl (x,y),rfl⟩
  let g : C(Z,U) := ⟨Sum.elim a b,continuous_sum_dom.mpr ⟨a.continuous,b.continuous⟩⟩
  have hg : Function.FactorsThrough g q := by
    rintro (⟨x,y⟩|⟨x,y⟩) (⟨w,z⟩|⟨w,z⟩) hw
    all_goals have hx := congrArg (fun u : faces s t => u.val.1) hw
    all_goals have hy := congrArg (fun u : faces s t => u.val.2) hw
    · exact congrArg a (Prod.ext hx (Good.inj (t := t) hy))
    · change x = s.inc w at hx
      change t.inc y = z at hy
      subst x z
      exact hab w y
    · change s.inc x = w at hx
      change y = t.inc z at hy
      subst w y
      exact (hab x z).symm
    · exact congrArg b (Prod.ext (Good.inj (t := s) hx) hy)
  let F := hq.lift g hg
  have Fq (z) : F (q z) = g z := DFunLike.congr_fun (hq.lift_comp g hg) z
  have Fp (z : faces s t) : p (F z) = d z.val := by
    obtain ⟨w,rfl⟩ := hq.surjective z
    rw [Fq]
    cases w with
    | inl z => exact ha z.1 z.2
    | inr z => exact hb z.1 z.2
  let j : C(r.src,↥(faces s t)) := ⟨fun z => ⟨e (r.inc z),(he _).mpr ⟨z,rfl⟩⟩,
    (e.continuous.comp r.inc.continuous).subtype_mk _⟩
  obtain ⟨l,hl,hd⟩ := h (F.comp j) (d.comp ⟨e,e.continuous⟩)
    (ContinuousMap.ext fun z => Fp (j z))
  let L := l.comp (⟨e.symm,e.symm.continuous⟩ : C(s.tgt × t.tgt,r.tgt))
  have edge (z : faces s t) : L z.val = F z := by
    obtain ⟨x,hx⟩ := (he (e.symm z.val)).mp (by rw [e.apply_symm_apply]; exact z.property)
    change l (e.symm z.val) = _
    rw [← hx]
    exact (DFunLike.congr_fun hl x).trans (congrArg F (show j x = z from Subtype.ext
      ((congrArg e hx).trans (e.apply_symm_apply z.val))))
  exact ⟨L,fun x y => (edge (q (.inl (x,y)))).trans (Fq _),
    fun x y => (edge (q (.inr (x,y)))).trans (Fq _),
    ContinuousMap.ext fun z => (DFunLike.congr_fun hd (e.symm z)).trans
      (congrArg d (e.apply_symm_apply z))⟩


open P202Specs.Topology

def cut (m n : ℕ) : Disk (m+n) ≃ₜ Disk m × Disk n :=
  (Homeomorph.piCongrLeft (Y := fun _ : Fin (m+n) => I)
    (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n))).symm.trans
    (Homeomorph.sumPiEquivProdPi _ _ (fun _ => I))

theorem cutEdge (m n : ℕ) (z : Disk (m+n)) :
    (cut m n z).1 ∈ CubeBoundary m ∨ (cut m n z).2 ∈ CubeBoundary n ↔
      z ∈ CubeBoundary (m+n) := by
  constructor
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact ⟨finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin n),hi⟩
    · exact ⟨finSumFinEquiv (Sum.inr i : Fin m ⊕ Fin n),hi⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin n ≃ _).surjective i
    cases j with
    | inl j => exact .inl ⟨j,hi⟩
    | inr j => exact .inr ⟨j,hi⟩

theorem bdRange (n : ℕ) (x : Disk n) :
    x ∈ Set.range (bd n).inc ↔ x ∈ CubeBoundary n :=
  ⟨by rintro ⟨x,rfl⟩; exact x.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩

theorem cylRange (n : ℕ) (x : Disk n × I) :
    x ∈ Set.range (cyl n).inc ↔ x.2 = 0 :=
  ⟨by rintro ⟨x,rfl⟩; rfl,fun h => ⟨x.1,Prod.ext rfl h.symm⟩⟩

theorem boundaryBox (m n : ℕ) (h : ∀ k, lifts (bd k) p) :
    spaceBox p (bd m) (bd n) := by
  refine boxOfLifts (r := bd (m+n)) (cut m n) (fun z => ?_) (h _)
  exact ((or_congr (bdRange m _) (bdRange n _)).trans (cutEdge m n z)).trans
    (bdRange _ _).symm

theorem cylBoxHomeo (m n : ℕ) :
    ∃ e : Disk (m+n) × I ≃ₜ Disk m × (Disk n × I),
      ∀ z, e z ∈ faces (bd m) (cyl n) ↔ z.2 = 0 := by
  obtain ⟨r,hr⟩ := HPrism.prismHomeomorph m
  let e := ((cut m n).prodCongr (Homeomorph.refl (↥I))).trans
    (Homeomorph.prodAssoc (Disk m) (Disk n) (↥I))
  let swap := (((Homeomorph.prodComm (Disk m) (Disk n × I)).trans
    (Homeomorph.prodAssoc (Disk n) (↥I) (Disk m))).trans
    ((Homeomorph.refl (Disk n)).prodCongr (Homeomorph.prodComm (↥I) (Disk m))))
  refine ⟨((e.trans swap).trans ((Homeomorph.refl (Disk n)).prodCongr r)).trans
    swap.symm,fun z => ?_⟩
  let q := ((cut m n z.1).1,z.2)
  change (r q).1 ∈ Set.range (bd m).inc ∨ ((cut m n z.1).2,(r q).2) ∈
    Set.range (cyl n).inc ↔ z.2 = 0
  rw [bdRange,cylRange,or_comm]
  exact hr q

theorem cylBox (m n : ℕ) (h : serre p) : spaceBox p (bd m) (cyl n) := by
  obtain ⟨e,he⟩ := cylBoxHomeo m n
  exact boxOfLifts (r := cyl (m+n)) e (fun z => (he z).trans (cylRange _ z).symm) (h _)

theorem cylBox' (m n : ℕ) (h : serre p) : spaceBox p (cyl m) (bd n) := by
  obtain ⟨e,he⟩ := cylBoxHomeo n m
  apply boxOfLifts (r := cyl (n+m)) (e.trans (Homeomorph.prodComm _ _)) _ (h _)
  intro z
  exact or_comm.trans ((he z).trans (cylRange _ z).symm)


theorem mappingAxiom [HasPullbacks D] (c : Concrete E) (W : Powers E)
    (G : System E bd) (J : System E cyl) (hj : generated J (fib E)) (H : Mapping E) :
    sm7 H := by
  apply sm7OfParam
  intro A B X Y i p hi hp
  have hi' : (gens G).rlp.llp i := by rw [bdRight c.cg]; exact hi
  constructor
  · intro n
    apply paramGenerated c W G i p _ hi'
    intro m k
    exact freeParam c W (G m k) p (cylBox k n (hp m))
  · rintro (wi|wp) n
    · have hi'' : (gens J).rlp.llp i := by
        rw [cylinderRight,← trivialCofEq J hj (cylinderCells c W J)]
        exact ⟨hi,wi⟩
      apply paramGenerated c W J i p _ hi''
      intro m k
      exact freeParam c W (J m k) p (cylBox' k n (hp m))
    · apply paramGenerated c W G i p _ hi'
      intro m k
      have := (c.cg X m).1
      have := (c.cg Y m).1
      exact freeParam c W (G m k) p (boundaryBox k n
        (boundaryTest.mpr ⟨hp m,wp m⟩))
end Parametric
end EndTopology

theorem levelOfSmall [HasLimitsOfSize.{u,u} D] [HasColimitsOfSize.{u,u} D]
    (c : Concrete E) (W : Powers E) (free : hasBasedFree E)
    [HasSmallObjectArgument.{u} (gens (boundaries free))]
    [HasSmallObjectArgument.{u} (gens (cylinders free))]
    (he : enriched (mapping c)) : level E := by
  let J := cylinders free
  have j := generatedOfSmall J _ (cylinderRight J)
  exact assemble c.cg (boundaries free) J (cylinderCells c W J) (mapping c) he
    (mappingAxiom c W (boundaries free) J j (mapping c))


section Pointwise
open TopologicalSpace Topology
open scoped OnePoint
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private continuous_from_kification_id compactlyGenerated_kification compactlyGenerated_quot reflectionMap from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

variable {R : Type u} [Category.{u} R] (E : Levels D) (F : R ⥤ D)

abbrev Compatible (n : ℕ) := {x : ∀ j, E.obj (F.obj j) n //
  ∀ {j k} (f : j ⟶ k), E.map (F.map f) n (x j) = x k}

def limSpace (n : ℕ) : BasedSpace.{u} :=
  letI : TopologicalSpace (Compatible E F n) := compactlyGenerated.{u} (Compatible E F n)
  based (Compatible E F n) ⟨fun j => (E.obj (F.obj j) n).point,
    fun _ => BasedMap.point_eq _⟩

def coord {n : ℕ} (x : limSpace E F n) : Compatible E F n := x

def project (j : R) (n : ℕ) : BasedMap (limSpace E F n) (E.obj (F.obj j) n) :=
  ⟨⟨fun x => (coord E F x).val j,(continuous_apply j).comp
    (continuous_subtype_val.comp (show Continuous (coord E F (n := n)) from
      @continuous_from_kification_id.{u} (Compatible E F n) _))⟩,rfl⟩

theorem limExt {n} {x y : limSpace E F n}
    (h : ∀ j, project E F j n x = project E F j n y) : x = y :=
  Subtype.ext (funext h)

theorem limCG (c : convenient E) (n : ℕ) : IsCGWH (limSpace E F n) := by
  refine ⟨@compactlyGenerated_kification.{u} (Compatible E F n) _,?_⟩
  intro K a b
  convert isClosed_iInter (fun j => (c (F.obj j) n).2 K
    ((project E F j n).hom.comp a) ((project E F j n).hom.comp b)) using 1
  ext x
  simp only [Set.mem_ofPred_eq,Set.mem_iInter]
  exact ⟨fun h j => congrArg (project E F j n) h,limExt E F⟩

theorem toLim {n} {T : Type*} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (g : T → limSpace E F n) (h : ∀ j, Continuous (fun t => project E F j n (g t))) :
    Continuous g :=
  @intoK.{u} T (Compatible E F n) _ _ _ g
    ((continuous_pi h).subtype_mk _)

def coneLift (c : convenient E) (s : Cone F) (n : ℕ) :
    BasedMap (E.obj s.pt n) (limSpace E F n) := by
  have := (c s.pt n).1
  let g : E.obj s.pt n → Compatible E F n := fun x => ⟨fun j => E.map (s.π.app j) n x,by
    intro j k f
    have h := congrArg (fun a : s.pt ⟶ F.obj k => E.map a n x) (s.w f)
    rw [E.comp] at h
    exact h⟩
  exact ⟨⟨g,toLim E F g (fun j => (E.map (s.π.app j) n).hom.continuous)⟩,
    limExt E F (fun j => (E.map (s.π.app j) n).point_eq)⟩

variable (G : R ⥤ Seq.{u}) (O : R ⥤ OrthogonalSpectrum.{u})

def seqLimAct (n : ℕ) (t : I) (x : limSpace seq G n) : limSpace seq G (n+1) :=
  (⟨fun j => (G.obj j).obj.structureMap n (suspMk _ t (project seq G j n x)),by
    intro j k f
    exact ((G.map f).hom.commute n t _).trans
      (congrArg (fun z => (G.obj k).obj.structureMap n (suspMk _ t z))
        ((coord seq G x).property f))⟩ : Compatible seq G (n+1))

def seqLim : Seq.{u} where
  obj := {
    stage := limSpace seq G
    structureMap := fun n => suspDesc ⟨fun z => seqLimAct G n z.1 z.2,by
      have := (limCG seq G convenientSeq n).1
      have := compactLeft (↥I) (limSpace seq G n)
      apply toLim
      intro j
      exact (G.obj j).obj.structureMap n |>.hom.continuous.comp
        ((continuous_suspMk _).comp
          (continuous_fst.prodMk ((project seq G j n).hom.continuous.comp continuous_snd)))⟩ (by
      rintro ⟨t,x⟩ h
      apply limExt seq G
      intro j
      change (G.obj j).obj.structureMap n (suspMk _ t (project seq G j n x)) =
        ((G.obj j).obj.stage (n+1)).point
      have hz : t = 0 ∨ t = 1 ∨ project seq G j n x = ((G.obj j).obj.stage n).point :=
        h.imp_right (Or.imp_right (fun hx => congrArg (project seq G j n) hx))
      exact (congrArg ((G.obj j).obj.structureMap n) (suspMk_eq_point hz)).trans
        ((G.obj j).obj.structureMap n).point_eq) }
  property := limCG seq G convenientSeq

def orthLimAct {m n : ℕ} (a : J m n) (x : limSpace orth O m) : limSpace orth O n :=
  (⟨fun j => (O.obj j).val.act a (project orth O j m x),by
    intro j k f
    exact ((O.map f).natural a _).trans
      (congrArg ((O.obj k).val.act a) ((coord orth O x).property f))⟩ : Compatible orth O n)

def orthLim : OrthogonalSpectrum.{u} :=
  ⟨⟨limSpace orth O,orthLimAct O⟩,{
    convenient := limCG orth O convenientOrth
    continuous := by
      intro m n
      have := (limCG orth O convenientOrth m).1
      have := compactLeft (J m n) (limSpace orth O m)
      apply toLim
      intro j
      exact ((O.obj j).property.continuous m n).comp
        (continuous_fst.prodMk ((project orth O j m).hom.continuous.comp continuous_snd))
    infinity := fun m n x => limExt orth O (fun j => (O.obj j).property.infinity m n _)
    based := fun a => limExt orth O (fun j => (O.obj j).property.based a)
    identity := fun n x => limExt orth O (fun j => (O.obj j).property.identity n _)
    composition := fun a b x => limExt orth O (fun j => (O.obj j).property.composition a b _) }⟩


def seqCone : Cone G where
  pt := seqLim G
  π := {
    app := fun j => ObjectProperty.homMk ⟨project seq G j,fun _ _ _ => rfl⟩
    naturality := by
      intro j k f
      exact seqConcrete.ext (fun n x => ((coord seq G (n := n) x).property f).symm) }

def orthCone : Cone O where
  pt := orthLim O
  π := {
    app := fun j => ⟨project orth O j,fun _ _ => rfl⟩
    naturality := by
      intro j k f
      exact orthConcrete.ext (fun n x => ((coord orth O (n := n) x).property f).symm) }

def seqLimit : IsLimit (seqCone G) where
  lift s := ObjectProperty.homMk {
    level := coneLift seq G convenientSeq s
    commute := fun n t x => limExt seq G (fun j => (s.π.app j).hom.commute n t x) }
  fac _ _ := seqConcrete.ext (fun _ _ => rfl)
  uniq s _f hf := seqConcrete.ext (fun n x => limExt seq G (fun j =>
    congrArg (fun g : s.pt ⟶ G.obj j => g.hom.level n x) (hf j)))

def orthLimit : IsLimit (orthCone O) where
  lift s := {
    level := coneLift orth O convenientOrth s
    natural := fun a x => limExt orth O (fun j => (s.π.app j).natural a x) }
  fac _ _ := orthConcrete.ext (fun _ _ => rfl)
  uniq s _f hf := orthConcrete.ext (fun n x => limExt orth O (fun j =>
    congrArg (fun g : s.pt ⟶ O.obj j => g.level n x) (hf j)))

theorem seqLimits : HasLimitsOfSize.{u,u} Seq.{u} :=
  ⟨fun _ _ => ⟨fun G => HasLimit.mk ⟨_,seqLimit G⟩⟩⟩

theorem orthLimits : HasLimitsOfSize.{u,u} OrthogonalSpectrum.{u} :=
  ⟨fun _ _ => ⟨fun O => HasLimit.mk ⟨_,orthLimit O⟩⟩⟩


abbrev Pieces (n : ℕ) := (PUnit : Type u) ⊕ Σ j, E.obj (F.obj j) n

inductive Glue (n : ℕ) : Pieces E F n → Pieces E F n → Prop
  | base (j : R) : Glue n (.inr ⟨j,(E.obj (F.obj j) n).point⟩) (.inl .unit)
  | arrow {j k : R} (f : j ⟶ k) (x : E.obj (F.obj j) n) :
    Glue n (.inr ⟨j,x⟩) (.inr ⟨k,E.map (F.map f) n x⟩)

def rawCol (n : ℕ) := based (Quot (Glue E F n)) (Quot.mk _ (.inl .unit))

def colSpace (n : ℕ) := weakHausdorffReflection (rawCol E F n)

theorem colCG (c : convenient E) (n : ℕ) : IsCGWH (colSpace E F n) := by
  let _ : ∀ j, UCompactlyGeneratedSpace.{u} (E.obj (F.obj j) n) := fun j => (c _ _).1
  apply weakHausdorffReflection_isCGWH
  exact compactlyGenerated_quot (Glue E F n)

def quotientCol (n : ℕ) (z : Pieces E F n) : colSpace E F n :=
  reflectionMap (rawCol E F n) (Quot.mk _ z)

theorem quotientColMap (n : ℕ) : IsQuotientMap (quotientCol E F n) :=
  isQuotientMap_quotient_mk'.comp isQuotientMap_quot_mk

theorem colEq {n : ℕ} {z w : Pieces E F n} (h : Glue E F n z w) :
    quotientCol E F n z = quotientCol E F n w :=
  congrArg (reflectionMap (rawCol E F n)) (Quot.sound h)

def enter (j : R) (n : ℕ) : BasedMap (E.obj (F.obj j) n) (colSpace E F n) :=
  ⟨⟨fun x => quotientCol E F n (.inr ⟨j,x⟩),(quotientColMap E F n).continuous.comp
    (continuous_inr.comp continuous_sigmaMk)⟩,colEq E F (n := n) (.base j)⟩

theorem enter_map {j k : R} (f : j ⟶ k) (n : ℕ) (x : E.obj (F.obj j) n) :
    enter E F k n (E.map (F.map f) n x) = enter E F j n x :=
  (colEq E F (.arrow f x)).symm

theorem colInd {n : ℕ} {P : colSpace E F n → Prop} (z : colSpace E F n)
    (base : P (colSpace E F n).point) (step : ∀ j x, P (enter E F j n x)) : P z := by
  obtain ⟨(⟨⟩|⟨j,x⟩),rfl⟩ := (quotientColMap E F n).surjective z
  · exact base
  · exact step j x

def descend {n : ℕ} {Z : BasedSpace.{u}} (hZ : IsCGWH Z)
    (g : ∀ j, BasedMap (E.obj (F.obj j) n) Z)
    (hg : ∀ {j k} (f : j ⟶ k) x, g k (E.map (F.map f) n x) = g j x) :
    BasedMap (colSpace E F n) Z := by
  let w : Pieces E F n → Z := Sum.elim (fun _ => Z.point) (fun y => g y.1 y.2)
  apply reflectionDesc (X := rawCol E F n) hZ.2
  refine ⟨⟨Quot.lift w ?_, continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨continuous_const,continuous_sigma fun j => (g j).hom.continuous⟩)⟩,rfl⟩
  intro z y h
  cases h with
  | base j => exact (g j).point_eq
  | arrow f x => exact (hg f x).symm

theorem colContinuous {n : ℕ} {L Z : Type*} [TopologicalSpace L] [LocallyCompactSpace L]
    [TopologicalSpace Z] (g : L × colSpace E F n → Z)
    (h0 : Continuous (fun t => g (t,(colSpace E F n).point)))
    (h : ∀ j, Continuous (fun z : L × E.obj (F.obj j) n => g (z.1,enter E F j n z.2))) :
    Continuous g := by
  let u : colSpace E F n → C(L,Z) := fun x => ⟨fun t => g (t,x),by
    refine colInd E F (P := fun x => Continuous (fun t => g (t,x))) x h0 ?_
    intro j y
    exact (h j).comp (continuous_id.prodMk continuous_const)⟩
  have hu : Continuous u := by
    rw [(quotientColMap E F n).continuous_iff]
    exact continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,continuous_sigma fun j =>
      ContinuousMap.continuous_of_continuous_uncurry _ ((h j).comp continuous_swap)⟩
  exact (hu.comp continuous_snd).eval continuous_fst

def out (c : convenient E) (s : Cocone F) (n : ℕ) :
    BasedMap (colSpace E F n) (E.obj s.pt n) :=
  descend E F (c _ _) (fun j => E.map (s.ι.app j) n) (by
    intro j k f x
    have e := congrArg (fun a : F.obj j ⟶ s.pt => E.map a n x) (s.w f)
    rw [E.comp] at e
    exact e)


def seqColAct (n : ℕ) (t : I) :
    BasedMap (colSpace seq G n) (colSpace seq G (n+1)) :=
  descend seq G (colCG seq G convenientSeq _) (fun j => (enter seq G j (n+1)).comp
    ⟨⟨fun x => (G.obj j).obj.structureMap n (suspMk _ t x),
      ((G.obj j).obj.structureMap n).hom.continuous.comp
        ((continuous_suspMk _).comp (continuous_const.prodMk continuous_id))⟩,
      (congrArg ((G.obj j).obj.structureMap n) (suspMk_eq_point (.inr (.inr rfl)))).trans
        ((G.obj j).obj.structureMap n).point_eq⟩) (by
    intro j k f x
    exact (congrArg (enter seq G k (n+1)) ((G.map f).hom.commute n t x).symm).trans
      (enter_map seq G f _ _))

def seqCol : Seq.{u} where
  obj := {
    stage := colSpace seq G
    structureMap := fun n => suspDesc ⟨fun z => seqColAct G n z.1 z.2,by
      apply colContinuous seq G
      · exact continuous_const.congr (fun t => (seqColAct G n t).point_eq.symm)
      · intro j
        exact (enter seq G j (n+1)).hom.continuous.comp
          (((G.obj j).obj.structureMap n).hom.continuous.comp (continuous_suspMk _))⟩ (by
      rintro ⟨t,z⟩ h
      change seqColAct G n t z = _
      rcases (show t = 0 ∨ t = 1 ∨ z = _ from h) with ht|ht|hz
      · apply colInd seq G z (seqColAct G n t).point_eq
        intro j x
        exact (congrArg (enter seq G j (n+1))
          ((congrArg ((G.obj j).obj.structureMap n) (suspMk_eq_point (.inl ht))).trans
            ((G.obj j).obj.structureMap n).point_eq)).trans (enter seq G j (n+1)).point_eq
      · apply colInd seq G z (seqColAct G n t).point_eq
        intro j x
        exact (congrArg (enter seq G j (n+1))
          ((congrArg ((G.obj j).obj.structureMap n) (suspMk_eq_point (.inr (.inl ht)))).trans
            ((G.obj j).obj.structureMap n).point_eq)).trans (enter seq G j (n+1)).point_eq
      · exact (congrArg (seqColAct G n t) hz).trans (seqColAct G n t).point_eq) }
  property := colCG seq G convenientSeq

def orthColAct {m n : ℕ} (a : J m n) :
    BasedMap (colSpace orth O m) (colSpace orth O n) :=
  descend orth O (colCG orth O convenientOrth n) (fun j => (enter orth O j n).comp
    ⟨⟨(O.obj j).val.act a, ((O.obj j).property.continuous m n).comp
      (continuous_const.prodMk continuous_id)⟩,(O.obj j).property.based a⟩) (by
    intro j k f x
    exact (congrArg (enter orth O k n) ((O.map f).natural a x).symm).trans
      (enter_map orth O f _ _))

def orthCol : OrthogonalSpectrum.{u} :=
  ⟨⟨colSpace orth O,fun a => orthColAct O a⟩,{
    convenient := colCG orth O convenientOrth
    continuous := by
      intro m n
      apply colContinuous orth O
      · exact continuous_const.congr fun a => (orthColAct O a).point_eq.symm
      · exact fun j => (enter orth O j n).hom.continuous.comp ((O.obj j).property.continuous m n)
    infinity := by
      intro m n z
      refine colInd orth O (P := fun x => orthColAct O (∞ : J m n) x = (colSpace orth O n).point) z (orthColAct O _).point_eq ?_
      exact fun j x => (congrArg (enter orth O j n) ((O.obj j).property.infinity m n x)).trans
        (enter orth O j n).point_eq
    based := fun a => (orthColAct O a).point_eq
    identity := by
      intro n z
      refine colInd orth O (P := fun x => orthColAct O (unit n) x = x) z (orthColAct O _).point_eq ?_
      exact fun j x => congrArg (enter orth O j n) ((O.obj j).property.identity n x)
    composition := by
      intro l m n a b z
      refine colInd orth O (P := fun x => orthColAct O (compose a b) x = orthColAct O a (orthColAct O b x)) z ?_ ?_
      · exact (orthColAct O (compose a b)).point_eq.trans
          ((congrArg (orthColAct O a) (orthColAct O b).point_eq).trans
            (orthColAct O a).point_eq).symm
      · exact fun j x => congrArg (enter orth O j n) ((O.obj j).property.composition a b x) }⟩


def seqCocone : Cocone G where
  pt := seqCol G
  ι := {
    app := fun j => ObjectProperty.homMk ⟨enter seq G j,fun _ _ _ => rfl⟩
    naturality := fun _ _ f => seqConcrete.ext (fun n x => enter_map seq G f n x) }

def orthCocone : Cocone O where
  pt := orthCol O
  ι := {
    app := fun j => ⟨enter orth O j,fun _ _ => rfl⟩
    naturality := fun _ _ f => orthConcrete.ext (fun n x => enter_map orth O f n x) }

theorem colMaps {n} {Z : BasedSpace.{u}} (f g : BasedMap (colSpace E F n) Z)
    (h : ∀ j x, f (enter E F j n x) = g (enter E F j n x)) (x : colSpace E F n) :
    f x = g x :=
  colInd E F (P := fun z => f z = g z) x (f.point_eq.trans g.point_eq.symm) h

def seqDesc (s : Cocone G) : (seqCocone G).pt ⟶ s.pt :=
  ObjectProperty.homMk {
    level := out seq G convenientSeq s
    commute := by
      intro n t x
      let f := out seq G convenientSeq s
      change f (n+1) (seqColAct G n t x) = s.pt.obj.structureMap n (suspMk _ t (f n x))
      apply colInd seq G x
      · rw [BasedMap.point_eq,BasedMap.point_eq,BasedMap.point_eq]
        exact ((congrArg (s.pt.obj.structureMap n) (suspMk_eq_point (X := s.pt.obj.stage n) (t := t) (.inr (.inr rfl)))).trans (s.pt.obj.structureMap n).point_eq).symm
      · exact fun j z => (s.ι.app j).hom.commute n t z }

def orthDesc (s : Cocone O) : (orthCocone O).pt ⟶ s.pt where
  level := out orth O convenientOrth s
  natural := by
    intro m n a x
    let f := out orth O convenientOrth s
    change f n (orthColAct O a x) = s.pt.val.act a (f m x)
    apply colInd orth O x
    · rw [BasedMap.point_eq,BasedMap.point_eq,BasedMap.point_eq]
      exact (s.pt.property.based a).symm
    · exact fun j z => (s.ι.app j).natural a z

def seqColimit : IsColimit (seqCocone G) where
  desc := seqDesc G
  fac _ _ := seqConcrete.ext (fun _ _ => rfl)
  uniq s f hf := seqConcrete.ext (fun n => colMaps seq G (f.hom.level n)
    (out seq G convenientSeq s n) (fun j x =>
      congrArg (fun g : G.obj j ⟶ s.pt => g.hom.level n x) (hf j)))

def orthColimit : IsColimit (orthCocone O) where
  desc := orthDesc O
  fac _ _ := orthConcrete.ext (fun _ _ => rfl)
  uniq s f hf := orthConcrete.ext (fun n => colMaps orth O (f.level n)
    (out orth O convenientOrth s n) (fun j x =>
      congrArg (fun g : O.obj j ⟶ s.pt => g.level n x) (hf j)))

theorem seqColimits : HasColimitsOfSize.{u,u} Seq.{u} :=
  ⟨fun _ _ => ⟨fun G => HasColimit.mk ⟨_,seqColimit G⟩⟩⟩

theorem orthColimits : HasColimitsOfSize.{u,u} OrthogonalSpectrum.{u} :=
  ⟨fun _ _ => ⟨fun O => HasColimit.mk ⟨_,orthColimit O⟩⟩⟩
end Pointwise


section Enrichment
open Spaces SpaceBridge TopologicalSpace Topology
open scoped OnePoint
open private intoK mapLaw mappingCG smashQ smashBase adj from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private continuous_from_kification_id compactlyGenerated_prod_compact
  compactlyGenerated_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

variable {A B C : BasedSpace.{u}} {X Y Z : D}

theorem compactProdCG (T : CompHaus.{u}) (M : Type u) [TopologicalSpace M]
    [UCompactlyGeneratedSpace.{u} M] : UCompactlyGeneratedSpace.{u} (T × M) := by
  have : UCompactlyGeneratedSpace.{u} (M × T) := compactlyGenerated_prod_compact T
  let e := Homeomorph.prodComm M T
  exact uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced

theorem prodCG (A B : BasedSpace.{u}) : UCompactlyGeneratedSpace.{u} (product A B) :=
  @compactlyGenerated_kification.{u} (A × B) _

theorem rawPair (A B : BasedSpace.{u}) :
    Continuous (X := product A B) (Y := A × B) id :=
  @continuous_from_kification_id.{u} (A × B) _

theorem mkPair {S : Type*} [TopologicalSpace S] [UCompactlyGeneratedSpace.{u} S]
    {a : S → A} {b : S → B} (ha : Continuous a) (hb : Continuous b) :
    Continuous (Y := product A B) (fun s => (a s,b s)) :=
  @intoK.{u} S (A × B) _ instTopologicalSpaceProd _ _ (ha.prodMk hb)

theorem mapTest {S : Type u} [TopologicalSpace S] [UCompactlyGeneratedSpace.{u} S]
    (ha : IsCGWH A) (f : S → mappingSpace A B) :
    Continuous f ↔ ∀ (T : CompHaus.{u}) (a : C(T,A)) (s : C(T,S)),
      Continuous (fun t => (show BasedMap A B from f (s t)) (a t)) := by
  have := ha.1
  rw [mapLaw (X := A) (Y := B) f]
  constructor
  · intro h T a s
    exact @Continuous.comp T (A × S) B _ (compactlyGenerated.{u} _) _ _ _ h
      (intoK (a.continuous.prodMk s.continuous))
  · intro h
    apply continuous_from_compactlyGenerated
    intro T g
    exact h T ⟨_,g.continuous.fst⟩ ⟨_,g.continuous.snd⟩

theorem homTest (c : Concrete E) (H : Mapping E)
    {S : Type u} [TopologicalSpace S] [UCompactlyGeneratedSpace.{u} S]
    (f : S → (X ⟶ Y)) :
    Continuous (Y := H.space X Y) f ↔
    ∀ (T : CompHaus.{u}) (s : C(T,S)) n (x : C(T,E.obj X n)),
      Continuous (fun t => E.map (f (s t)) n (x t)) := by
  constructor
  · intro h T s n x
    exact ((H.probes X Y T (f ∘ s)).mp (h.comp s.continuous) n).comp
      (continuous_id.prodMk x.continuous)
  · intro h
    apply continuous_from_uCompactlyGeneratedSpace.{u}
    intro T s
    apply (H.probes X Y T (f ∘ s)).mpr
    intro n
    have := (c.cg X n).1
    have := compactProdCG T (E.obj X n)
    apply continuous_from_uCompactlyGeneratedSpace.{u}
    intro L g
    exact h L (s.comp ⟨_,g.continuous.fst⟩) n ⟨_,g.continuous.snd⟩

theorem prePost (c : Concrete E) (H : Mapping E) {S : Type u} [TopologicalSpace S]
    [UCompactlyGeneratedSpace.{u} S] (f : S → (X ⟶ Y)) (g : S → (Y ⟶ Z))
    (hf : Continuous (Y := H.space X Y) f) (hg : Continuous (Y := H.space Y Z) g) :
    Continuous (Y := H.space X Z) (fun s => f s ≫ g s) := by
  apply (homTest c H _).mpr
  intro T s n x
  have a := (homTest c H f).mp hf T s n x
  exact ((homTest c H g).mp hg T s n ⟨_,a⟩).congr (fun t =>
    congrArg (fun u : BasedMap (E.obj X n) (E.obj Z n) => u (x t))
      (E.comp (f (s t)) (g (s t)) n).symm)

theorem smashParam {L : Type} [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (f : L × smash A B → C)
    (h : ∀ (T : CompHaus.{u}) (l : C(T,L)) (a : C(T,A)) (b : C(T,B)),
      Continuous (fun t => f (l t,smashPoint A B (a t) (b t)))) : Continuous f := by
  apply (smashQ A B).continuous_lift_prod_right
  have := prodCG A B
  have := compactLeft L (product A B)
  apply continuous_from_uCompactlyGeneratedSpace.{u}
  intro T g
  have hg := (rawPair A B).comp g.continuous.snd
  exact h T ⟨_,g.continuous.fst⟩ ⟨_,hg.fst⟩ ⟨_,hg.snd⟩

def tensorAct (K : BasedSpace.{u}) {L : Type} [TopologicalSpace L] [CompactSpace L]
    [T2Space L] (f : L → BasedMap A B)
    (h : Continuous (fun z : L × A => f z.1 z.2)) :
    C(L × smash K A, smash K B) := by
  let w (l : L) (z : K × A) := smashPoint K B z.1 (f l z.2)
  have hw (l : L) (z : K × A) (hz : z.1 = K.point ∨ z.2 = A.point) :
      w l z = (smash K B).point :=
    smashBase (hz.imp_right fun hx => (congrArg (f l) hx).trans (f l).point_eq)
  let g (l : L) : smash K A → smash K B :=
    Quot.lift (w l) (fun z z' hz => (hw l z hz.1).trans (hw l z' hz.2).symm)
  refine ⟨fun z => g z.1 z.2,smashParam _ ?_⟩
  intro T l a b
  exact (smashQ K B).continuous.comp (mkPair a.continuous
    (h.comp (l.continuous.prodMk b.continuous)))


variable (c : Concrete E) (H : Mapping E) (K : Objects.{u})
def atK (f : BasedMap K.val (H.space X Y)) (k : K.val) : X ⟶ Y := f k

theorem atKpoint (f : BasedMap K.val (H.space X Y)) :
    atK H K f K.val.point = H.zero X Y := f.point_eq

structure TensorData (H : Mapping E) (K : Objects.{u}) (X : D) where
  obj : D
  a : BasedMap K.val (H.space X obj)
  quotient : ∀ n, IsQuotientMap (X := product K.val (E.obj X n))
    (fun z => E.map (atK H K a z.1) n z.2)
  extend : ∀ (Y : D) (g : BasedMap K.val (H.space X Y)),
    ∃ f : obj ⟶ Y, ∀ k, atK H K a k ≫ f = atK H K g k

structure CotensorData (H : Mapping E) (K : Objects.{u}) (X : D) where
  obj : D
  b : BasedMap K.val (H.space obj X)
  sep : ∀ n (x y : E.obj obj n), (∀ k, E.map (atK H K b k) n x =
    E.map (atK H K b k) n y) → x = y
  test : ∀ n (T : CompHaus.{u}) (f : T → E.obj obj n),
    (∀ (L : CompHaus.{u}) (s : C(L,T)) (k : C(L,K.val)),
      Continuous (fun t => E.map (atK H K b (k t)) n (f (s t)))) → Continuous f
  extend : ∀ (Y : D) (g : BasedMap K.val (H.space Y X)),
    ∃ f : Y ⟶ obj, ∀ k, f ≫ atK H K b k = atK H K g k

theorem repHomeo (Z : BasedSpace.{u}) (hz : IsCGWH Z)
    (r : Z → K.val → (X ⟶ Y))
    (base : ∀ z, r z K.val.point = H.zero X Y)
    (inj : ∀ z w, (∀ k, r z k = r w k) → z = w)
    (sur : ∀ g : BasedMap K.val (H.space X Y), ∃ z, ∀ k, r z k = atK H K g k)
    (fw : ∀ (T : CompHaus.{u}) (f : C(T,Z)) (k : C(T,K.val)),
      Continuous (Y := H.space X Y) (fun t => r (f t) (k t)))
    (bw : ∀ (T : CompHaus.{u}) (f : T → Z),
      (∀ (L : CompHaus.{u}) (s : C(L,T)) (k : C(L,K.val)),
        Continuous (Y := H.space X Y) (fun t => r (f (s t)) (k t))) → Continuous f) :
    ∃ e : Z ≃ₜ mappingSpace K.val (H.space X Y),
      ∀ z k, (show BasedMap K.val (H.space X Y) from e z) k = r z k := by
  have := K.property.1
  have := hz.1
  let F : Z → mappingSpace K.val (H.space X Y) := fun z =>
    (⟨⟨r z,continuous_from_uCompactlyGeneratedSpace.{u} _ fun T k =>
       fw T (ContinuousMap.const T z) k⟩,base z⟩ : BasedMap K.val (H.space X Y))
  have hf : Function.Bijective F := by
    constructor
    · intro z w h
      exact inj z w (fun k => congrArg
        (fun g : BasedMap K.val (H.space X Y) => g k) h)
    · intro g
      obtain ⟨z,h⟩ := sur g
      exact ⟨z,BasedMap.ext h⟩
  let e := Equiv.ofBijective F hf
  have ht : UCompactlyGeneratedSpace.{u} (mappingSpace K.val (H.space X Y)) := (mappingCG (X := K.val) (H.convenient X Y)).1
  refine ⟨⟨e,(mapTest K.property F).mpr (fun T k s => fw T s k),?_⟩,fun _ _ => rfl⟩
  apply continuous_from_uCompactlyGeneratedSpace.{u}
  intro T g
  apply bw T
  intro L s k
  have h := (mapTest K.property g).mp g.continuous L k s
  apply h.congr
  intro t
  exact congrArg (fun u : BasedMap K.val (H.space X Y) => u (k t)) (e.apply_symm_apply (g (s t))).symm

include c in
theorem tensorHomeo (P : TensorData H K X) (Y : D) :
    ∃ e : H.space P.obj Y ≃ₜ mappingSpace K.val (H.space X Y),
      ∀ (f : P.obj ⟶ Y) k, (show BasedMap K.val (H.space X Y) from e f) k =
        atK H K P.a k ≫ f := by
  have := K.property.1
  refine repHomeo H K _ (H.convenient P.obj Y)
    (fun f k => atK H K P.a k ≫ f) ?_ ?_ (P.extend Y) ?_ ?_
  · intro f
    rw [atKpoint]
    apply c.ext
    intro n x
    erw [E.comp,H.constant]
    exact (congrArg (E.map f n) (H.constant X P.obj n x)).trans (E.map f n).point_eq
  · intro f g h
    apply c.ext
    intro n x
    obtain ⟨⟨k,z⟩,rfl⟩ := (P.quotient n).surjective x
    have e := congrArg (fun a : X ⟶ Y => E.map a n z) (h k)
    erw [E.comp,E.comp] at e
    exact e
  · intro T f k
    exact prePost c H _ _ (P.a.hom.continuous.comp k.continuous) f.continuous
  · intro T f h
    apply (H.probes P.obj Y T f).mpr
    intro n
    apply (P.quotient n).continuous_lift_prod_right
    have := prodCG K.val (E.obj X n)
    have := compactProdCG T (product K.val (E.obj X n))
    apply continuous_from_uCompactlyGeneratedSpace.{u}
    intro L g
    have hg := (rawPair K.val (E.obj X n)).comp g.continuous.snd
    let s : C(L,T) := ⟨_,g.continuous.fst⟩
    let k : C(L,K.val) := ⟨_,hg.fst⟩
    have hh := (H.probes X Y L _).mp (h L s k) n
    apply (hh.comp (continuous_id.prodMk hg.snd)).congr
    intro t
    exact congrArg (fun a : BasedMap (E.obj X n) (E.obj Y n) => a (g t).2.2)
      (E.comp (atK H K P.a (k t)) (f (s t)) n)

include c in
theorem cotensorHomeo (P : CotensorData H K X) (Y : D) :
    ∃ e : H.space Y P.obj ≃ₜ mappingSpace K.val (H.space Y X),
      ∀ (f : Y ⟶ P.obj) k, (show BasedMap K.val (H.space Y X) from e f) k =
        f ≫ atK H K P.b k := by
  refine repHomeo H K _ (H.convenient Y P.obj)
    (fun f k => f ≫ atK H K P.b k) ?_ ?_ (P.extend Y) ?_ ?_
  · intro f
    rw [atKpoint]
    apply c.ext
    intro n x
    erw [E.comp,H.constant]
    exact (H.constant Y X n x).symm
  · intro f g h
    apply c.ext
    intro n x
    apply P.sep
    intro k
    have e := congrArg (fun a : Y ⟶ X => E.map a n x) (h k)
    erw [E.comp,E.comp] at e
    exact e
  · intro T f k
    exact prePost c H _ _ f.continuous (P.b.hom.continuous.comp k.continuous)
  · intro T f h
    apply (homTest c H f).mpr
    intro L s n x
    apply P.test
    intro M d k
    have hh := (H.probes Y X M _).mp (h M (s.comp d) k) n
    apply (hh.comp (continuous_id.prodMk (x.continuous.comp d.continuous))).congr
    intro t
    exact congrArg (fun a : BasedMap (E.obj Y n) (E.obj X n) => a (x (d t)))
      (E.comp (f (s (d t))) (atK H K P.b (k t)) n)


include c in
theorem enrichedOfData
    (t : ∀ (K : Objects.{u}) X, TensorData H K X)
    (b : ∀ (K : Objects.{u}) X, CotensorData H K X) : enriched H :=
  ⟨composition c H,fun K X =>
    ⟨⟨_,(t K X).a,tensorHomeo c H K (t K X)⟩,
     ⟨_,(b K X).b,cotensorHomeo c H K (b K X)⟩⟩⟩

def coLevel (c : Concrete E) (f : BasedMap K.val (H.space X Y)) (n : ℕ) :
    BasedMap (E.obj X n) (mappingSpace K.val (E.obj Y n)) := by
  have := (c.cg X n).1
  have := K.property.1
  let u (x : E.obj X n) (k : K.val) := E.map (atK H K f k) n x
  have h (T : CompHaus.{u}) (k : C(T,K.val)) (x : C(T,E.obj X n)) :
      Continuous (fun t => u (x t) (k t)) :=
    (homTest c H (atK H K f)).mp f.hom.continuous T k n x
  let g (x : E.obj X n) : BasedMap K.val (E.obj Y n) :=
    ⟨⟨u x,continuous_from_uCompactlyGeneratedSpace.{u} _ fun T k =>
      h T k (ContinuousMap.const T x)⟩,by
        change E.map (atK H K f K.val.point) n x = _
        rw [atKpoint,H.constant]⟩
  exact ⟨⟨g,(mapTest K.property g).mpr h⟩,
    BasedMap.ext (fun k => (E.map (atK H K f k) n).point_eq)⟩

def tensorLevel (c : Concrete E) (f : BasedMap K.val (H.space X Y)) (n : ℕ) :
    BasedMap (smash K.val (E.obj X n)) (E.obj Y n) :=
  let _ := K.property.1
  let _ := (c.cg X n).1
  adj.symm (coLevel H K c f n)

def coAct {L : Type} [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (ha : IsCGWH A) (f : L → BasedMap A B)
    (h : Continuous (fun z : L × A => f z.1 z.2)) :
    C(L × mappingSpace K.val A,mappingSpace K.val B) := by
  have := (mappingCG (X := K.val) ha).1
  have := compactLeft L (mappingSpace K.val A)
  let g (z : L × mappingSpace K.val A) :=
    (f z.1).comp (show BasedMap K.val A from z.2)
  refine ⟨g,(mapTest K.property g).mpr ?_⟩
  intro T a s
  have hc := (mapTest K.property (fun x : mappingSpace K.val A => x)).mp
    continuous_id T a ⟨_,s.continuous.snd⟩
  exact h.comp (s.continuous.fst.prodMk hc)

def tag (k : K.val) (A : BasedSpace.{u}) (ha : IsCGWH A) :
    BasedMap A (smash K.val A) := by
  have := ha.1
  exact ⟨⟨smashPoint K.val A k,(smashQ K.val A).continuous.comp
    (mkPair continuous_const continuous_id)⟩,smashBase (.inr rfl)⟩

def readAt (k : K.val) (A : BasedSpace.{u}) (ha : IsCGWH A) :
    BasedMap (mappingSpace K.val A) A := by
  have := (mappingCG (X := K.val) ha).1
  exact ⟨⟨fun f => (show BasedMap K.val A from f) k,
    continuous_from_uCompactlyGeneratedSpace.{u} _ (fun T g =>
      (mapTest K.property g).mp g.continuous T (ContinuousMap.const T k)
        (ContinuousMap.id T))⟩,rfl⟩

theorem pairTest (A : BasedSpace.{u}) (ha : IsCGWH A) (T : CompHaus.{u})
    (f : T → mappingSpace K.val A)
    (h : ∀ (L : CompHaus.{u}) (s : C(L,T)) (k : C(L,K.val)),
      Continuous (fun t => readAt K (k t) A ha (f (s t)))) : Continuous f :=
  (mapTest K.property f).mpr (fun L k s => h L s k)

def seqStep (X : Seq.{u}) (n : ℕ) (t : I) : BasedMap (X.obj.stage n) (X.obj.stage (n+1)) :=
  ⟨⟨fun x => X.obj.structureMap n (suspMk _ t x),
    (X.obj.structureMap n).hom.continuous.comp
      ((continuous_suspMk _).comp (continuous_const.prodMk continuous_id))⟩,
    (congrArg (X.obj.structureMap n) (suspMk_eq_point (.inr (.inr rfl)))).trans
      (X.obj.structureMap n).point_eq⟩

theorem seqStepContinuous (X : Seq.{u}) (n : ℕ) :
    Continuous (fun z : I × X.obj.stage n => seqStep X n z.1 z.2) :=
  (X.obj.structureMap n).hom.continuous.comp (continuous_suspMk _)

def orthStep (X : OrthogonalSpectrum.{u}) {m n} (a : J m n) :
    BasedMap (X.val.level m) (X.val.level n) :=
  ⟨⟨X.val.act a,(X.property.continuous m n).comp (continuous_const.prodMk continuous_id)⟩,
    X.property.based a⟩

theorem tensorActBase {L : Type} [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (f : L → BasedMap A B) (h : Continuous (fun z : L × A => f z.1 z.2)) (l : L)
    (x : smash K.val A) (hz : (∀ y, f l y = B.point) ∨ x = (smash K.val A).point) :
    tensorAct K.val f h (l,x) = (smash K.val B).point := by
  rcases hz with h₁|rfl
  · obtain ⟨⟨a,y⟩,rfl⟩ := (smashQ K.val A).surjective x
    exact smashBase (.inr (h₁ y))
  · exact smashBase (.inl rfl)

def seqTensor (X : Seq.{u}) : Seq.{u} where
  obj := {
    stage := fun n => smash K.val (X.obj.stage n)
    structureMap := fun n => suspDesc (tensorAct K.val (seqStep X n) (seqStepContinuous X n))
      (by
        rintro ⟨t,x⟩ h
        apply tensorActBase
        rcases (show t = 0 ∨ t = 1 ∨ x = _ from h) with h|h|h
        · exact .inl fun y => (congrArg (X.obj.structureMap n)
            (suspMk_eq_point (.inl h))).trans (X.obj.structureMap n).point_eq
        · exact .inl fun y => (congrArg (X.obj.structureMap n)
            (suspMk_eq_point (.inr (.inl h)))).trans (X.obj.structureMap n).point_eq
        · exact .inr h) }
  property n := smash_isCGWH _ _ K.property (X.property n)

def seqCotensor (X : Seq.{u}) : Seq.{u} where
  obj := {
    stage := fun n => mappingSpace K.val (X.obj.stage n)
    structureMap := fun n => suspDesc (coAct K (X.property n) (seqStep X n)
      (seqStepContinuous X n)) (by
        rintro ⟨t,f⟩ h
        apply BasedMap.ext
        intro k
        let g : BasedMap K.val (X.obj.stage n) := f
        change X.obj.structureMap n (suspMk _ t (g k)) = (X.obj.stage (n+1)).point
        have ht : t = 0 ∨ t = 1 ∨ g k = (X.obj.stage n).point :=
          h.imp_right (Or.imp_right (fun hf => congrArg
            (fun a : BasedMap K.val (X.obj.stage n) => a k) hf))
        rw [suspMk_eq_point ht,BasedMap.point_eq]) }
  property n := mappingCG (X.property n)


def orthTensor (X : OrthogonalSpectrum.{u}) : OrthogonalSpectrum.{u} :=
  ⟨{ level := fun n => smash K.val (X.val.level n)
     act := fun {m n} a x => tensorAct K.val (orthStep X) (X.property.continuous m n) (a,x) },
   { convenient := fun n => smash_isCGWH _ _ K.property (X.property.convenient n)
     continuous := fun m n => (tensorAct K.val (orthStep X) (X.property.continuous m n)).continuous
     infinity := fun m n x => tensorActBase K (orthStep X) (X.property.continuous m n) _ x
       (.inl (X.property.infinity m n))
     based := fun {m n} a => tensorActBase K (orthStep X) (X.property.continuous m n) a _
       (.inr rfl)
     identity := by
       intro n x
       obtain ⟨⟨k,y⟩,rfl⟩ := (smashQ K.val (X.val.level n)).surjective x
       exact congrArg (smashPoint K.val _ k) (X.property.identity n y)
     composition := by
       intro l m n a b x
       obtain ⟨⟨k,y⟩,rfl⟩ := (smashQ K.val (X.val.level l)).surjective x
       exact congrArg (smashPoint K.val _ k) (X.property.composition a b y) }⟩

def orthCotensor (X : OrthogonalSpectrum.{u}) : OrthogonalSpectrum.{u} :=
  ⟨{ level := fun n => mappingSpace K.val (X.val.level n)
     act := fun {m n} a x => coAct K (X.property.convenient m) (orthStep X)
       (X.property.continuous m n) (a,x) },
   { convenient := fun n => mappingCG (X.property.convenient n)
     continuous := fun m n => (coAct K (X.property.convenient m) (orthStep X)
       (X.property.continuous m n)).continuous
     infinity := fun m n x => BasedMap.ext fun k => X.property.infinity m n
       ((show BasedMap K.val (X.val.level m) from x) k)
     based := fun a => BasedMap.ext fun _ => X.property.based a
     identity := fun n x => BasedMap.ext fun k => X.property.identity n
       ((show BasedMap K.val (X.val.level n) from x) k)
     composition := fun {l _m _n} a b x => BasedMap.ext fun k => X.property.composition a b
       ((show BasedMap K.val (X.val.level l) from x) k) }⟩

def familyMap (c : Concrete E) (f : K.val → (X ⟶ Y))
    (h0 : ∀ n x, E.map (f K.val.point) n x = (E.obj Y n).point)
    (h : ∀ (T : CompHaus.{u}) (k : C(T,K.val)) n (x : C(T,E.obj X n)),
      Continuous (fun t => E.map (f (k t)) n (x t))) : BasedMap K.val (H.space X Y) :=
  let _ := K.property.1
  ⟨⟨f,(homTest c H f).mpr h⟩,c.ext (fun n x => (h0 n x).trans (H.constant X Y n x).symm)⟩

def seqTag (X : Seq.{u}) (k : K.val) : X ⟶ seqTensor K X :=
  ObjectProperty.homMk ⟨fun n => tag K k _ (X.property n),fun _ _ _ => rfl⟩

def orthTag (X : OrthogonalSpectrum.{u}) (k : K.val) : X ⟶ orthTensor K X :=
  ⟨fun n => tag K k _ (X.property.convenient n),fun _ _ => rfl⟩

def seqRead (X : Seq.{u}) (k : K.val) : seqCotensor K X ⟶ X :=
  ObjectProperty.homMk ⟨fun n => readAt K k _ (X.property n),fun _ _ _ => rfl⟩

def orthRead (X : OrthogonalSpectrum.{u}) (k : K.val) : orthCotensor K X ⟶ X :=
  ⟨fun n => readAt K k _ (X.property.convenient n),fun _ _ => rfl⟩

theorem readPoint (A : BasedSpace.{u}) (f : mappingSpace K.val A) :
    (show BasedMap K.val A from f) K.val.point = A.point :=
  (show BasedMap K.val A from f).point_eq

theorem readCont (A : BasedSpace.{u}) (T : CompHaus.{u}) (k : C(T,K.val))
    (x : C(T,mappingSpace K.val A)) :
    Continuous (fun t => (show BasedMap K.val A from x t) (k t)) :=
  (mapTest K.property x).mp x.continuous T k (ContinuousMap.id T)

def seqTensorData (H : Mapping seq.{u}) (X : Seq.{u}) : TensorData H K X where
  obj := seqTensor K X
  a := familyMap H K seqConcrete (seqTag K X) (fun n x =>
    smashBase (X := K.val) (A := X.obj.stage n) (a := x) (.inl rfl))
    (fun _ k n x => (smashQ K.val (X.obj.stage n)).continuous.comp
      (mkPair k.continuous x.continuous))
  quotient n := smashQ K.val (X.obj.stage n)
  extend Y g := by
    let f : SpectrumMap (seqTensor K X).obj Y.obj :=
      ⟨tensorLevel H K seqConcrete g, by
        intro n t z
        obtain ⟨⟨k,x⟩,rfl⟩ := (smashQ K.val (X.obj.stage n)).surjective z
        exact (atK H K g k).hom.commute n t x⟩
    exact ⟨ObjectProperty.homMk f,fun k => seqConcrete.ext (fun _ _ => rfl)⟩

def orthTensorData (H : Mapping orth.{u}) (X : OrthogonalSpectrum.{u}) : TensorData H K X where
  obj := orthTensor K X
  a := familyMap H K orthConcrete (orthTag K X) (fun n x =>
    smashBase (X := K.val) (A := X.val.level n) (a := x) (.inl rfl))
    (fun _ k n x => (smashQ K.val (X.val.level n)).continuous.comp
      (mkPair k.continuous x.continuous))
  quotient n := smashQ K.val (X.val.level n)
  extend Y g := by
    let f : Map (orthTensor K X) Y :=
      ⟨tensorLevel H K orthConcrete g, by
        intro m n a z
        obtain ⟨⟨k,x⟩,rfl⟩ := (smashQ K.val (X.val.level m)).surjective z
        exact (atK H K g k).natural a x⟩
    exact ⟨f,fun k => orthConcrete.ext (fun _ _ => rfl)⟩

def seqCotensorData (H : Mapping seq.{u}) (X : Seq.{u}) : CotensorData H K X where
  obj := seqCotensor K X
  b := familyMap H K seqConcrete (seqRead K X) (fun n => readPoint K (X.obj.stage n))
    (fun T k n => readCont K (X.obj.stage n) T k)
  sep _ _ _ h := BasedMap.ext h
  test n := pairTest K _ (X.property n)
  extend Y g := by
    let f : SpectrumMap Y.obj (seqCotensor K X).obj :=
      ⟨coLevel H K seqConcrete g,fun n t y =>
        BasedMap.ext fun k => (atK H K g k).hom.commute n t y⟩
    exact ⟨ObjectProperty.homMk f,fun k => seqConcrete.ext (fun _ _ => rfl)⟩

def orthCotensorData (H : Mapping orth.{u}) (X : OrthogonalSpectrum.{u}) :
    CotensorData H K X where
  obj := orthCotensor K X
  b := familyMap H K orthConcrete (orthRead K X) (fun n => readPoint K (X.val.level n))
    (fun T k n => readCont K (X.val.level n) T k)
  sep _ _ _ h := BasedMap.ext h
  test n := pairTest K _ (X.property.convenient n)
  extend Y g := by
    let f : Map Y (orthCotensor K X) :=
      ⟨coLevel H K orthConcrete g,fun a y =>
        BasedMap.ext fun k => (atK H K g k).natural a y⟩
    exact ⟨f,fun k => orthConcrete.ext (fun _ _ => rfl)⟩

theorem seqEnriched (H : Mapping seq.{u}) : enriched H :=
  enrichedOfData seqConcrete H (fun K => seqTensorData K H) (fun K => seqCotensorData K H)

theorem orthEnriched (H : Mapping orth.{u}) : enriched H :=
  enrichedOfData orthConcrete H (fun K => orthTensorData K H) (fun K => orthCotensorData K H)
end Enrichment


section Smallness
open Spaces SpaceBridge TopologicalSpace Topology
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private eq_collapse isClosed_point from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

def intervalObj : Objects.{u} :=
  ⟨based (ULift.{u} I) (ULift.up (0 : I)),
    ⟨inferInstanceAs (UCompactlyGeneratedSpace.{u} (ULift.{u} I)),
      weakHausdorff_of_t2 (A := ULift.{u} I)⟩⟩

def tip : intervalObj.{u}.val := ULift.up (1 : I)

theorem tip_ne : tip.{u} ≠ intervalObj.val.point := fun h =>
  one_ne_zero (congrArg (fun x : ULift.{u} I => x.down) h)

variable (A : BasedSpace.{u})

theorem coneEmbed (ha : IsCGWH A) :
    IsEmbedding (smashPoint intervalObj.val A tip) := by
  let K := intervalObj.{u}.val
  have eql (k : K) (x y : A) :
      smashPoint K A tip x = smashPoint K A k y ↔
      (tip,x) = (k,y) ∨ x = A.point ∧ (k = K.point ∨ y = A.point) := by
    rw [show smashPoint K A tip x = smashPoint K A k y ↔
      (tip,x) = (k,y) ∨ (tip = K.point ∨ x = A.point) ∧ (k = K.point ∨ y = A.point) from
        eq_collapse (fun p : K × A => p.1 = K.point ∨ p.2 = A.point) _ _]
    exact or_congr Iff.rfl (and_congr (or_iff_right tip_ne) Iff.rfl)
  have := ha.1
  have := intervalObj.{u}.property.1
  apply IsClosedEmbedding.isEmbedding
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (tag intervalObj tip A ha).hom.continuous
  · intro x y h
    rcases (eql _ _ _).mp h with h|⟨h,h'⟩
    · exact congrArg Prod.snd h
    · exact h.trans (h'.resolve_left tip_ne).symm
  · intro S hS
    apply (smashQ K A).isCoinducing.isClosed_preimage.mp
    have hp := rawPair K A
    have h₁ : IsClosed {z : product K A | z.1 = tip ∧ z.2 ∈ S} :=
      ((isClosed_point intervalObj.property.2 tip).preimage hp.fst).inter (hS.preimage hp.snd)
    have h₂ : IsClosed {z : product K A | A.point ∈ S ∧ (z.1 = K.point ∨ z.2 = A.point)} :=
      isClosed_const.inter (((isClosed_point intervalObj.property.2 K.point).preimage hp.fst).union
        ((isClosed_point ha.2 A.point).preimage hp.snd))
    convert h₁.union h₂ using 1
    ext z
    constructor
    · rintro ⟨x,hx,he⟩
      rcases (eql z.1 x z.2).mp he with h|⟨rfl,h⟩
      · exact .inl ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h) ▸ hx⟩
      · exact .inr ⟨hx,h⟩
    · rintro (⟨e,h⟩|⟨h,h'⟩)
      · exact ⟨z.2,h,(eql _ _ _).mpr (.inl (Prod.ext e.symm rfl))⟩
      · exact ⟨A.point,h,(eql _ _ _).mpr (.inr ⟨rfl,h'⟩)⟩

def scale (t : I) (k : intervalObj.{u}.val) : intervalObj.{u}.val :=
  ULift.up (t * (show ULift.{u} I from k).down)

def contract : (ContinuousMap.const (smash intervalObj.val A)
    (smash intervalObj.val A).point).Homotopy (ContinuousMap.id _) := by
  let K := intervalObj.{u}.val
  let w (t : I) (z : K × A) := smashPoint K A (scale t z.1) z.2
  have base (t : I) (z : K × A) (h : z.1 = K.point ∨ z.2 = A.point) :
      w t z = (smash K A).point := by
    apply smashBase
    rcases h with h|h
    · left
      rw [h]
      exact congrArg ULift.up (mul_zero t)
    · exact .inr h
  let g (t : I) : smash K A → smash K A :=
    Quot.lift (w t) (fun z y h => (base t z h.1).trans (base t y h.2).symm)
  refine { toFun := fun z => g z.1 z.2
           continuous_toFun := smashParam _ ?_
           map_zero_left := ?_
           map_one_left := ?_ }
  · intro T t k a
    have hk : Continuous (Y := ULift.{u} I) (fun x => k x) := k.continuous
    have hs : Continuous (Y := K) (fun x => scale (t x) (k x)) :=
      continuous_uliftUp.comp (t.continuous.mul (continuous_uliftDown.comp hk))
    exact (smashQ K A).continuous.comp (mkPair hs a.continuous)
  · intro z
    obtain ⟨⟨k,x⟩,rfl⟩ := (smashQ K A).surjective z
    exact smashBase (X := K) (A := A) (x := scale 0 k) (a := x)
      (.inl (congrArg ULift.up (zero_mul (show ULift.{u} I from k).down)))
  · intro z
    obtain ⟨⟨k,x⟩,rfl⟩ := (smashQ K A).surjective z
    exact congrArg (fun y : K => smashPoint K A y x)
      (show scale 1 k = k from congrArg ULift.up (one_mul (show ULift.{u} I from k).down))

def ConeTargets (E : Levels D) : Prop :=
  ∀ X : D, ∃ (Y : D) (i : X ⟶ Y), (∀ n, IsEmbedding (E.map i n).hom) ∧
    ∀ n, (ContinuousMap.const (E.obj Y n) (E.obj Y n).point).Homotopic (ContinuousMap.id _)

theorem seqTargets : ConeTargets seq.{u} :=
  fun X => ⟨seqTensor intervalObj X,seqTag intervalObj X tip,
    fun n => coneEmbed _ (X.property n),fun n => ⟨contract (X.obj.stage n)⟩⟩

theorem orthTargets : ConeTargets orth.{u} :=
  fun X => ⟨orthTensor intervalObj X,orthTag intervalObj X tip,
    fun n => coneEmbed _ (X.property.convenient n),fun n => ⟨contract (X.val.level n)⟩⟩


variable {X Y : D}

theorem cofEmbedding (c : Concrete E) (W : Powers E) (t : ConeTargets E)
    (i : X ⟶ Y) (hi : cof E i) (n : ℕ) : IsEmbedding (E.map i n).hom := by
  obtain ⟨Z,a,ha,hz⟩ := t X
  let T := W X Empty
  obtain ⟨p,_⟩ := c.zero Z T.obj
  obtain ⟨b,_⟩ := c.zero Y T.obj
  have wp : weak E p := by
    intro m
    apply HWeakLaws.ofHomotopyInverse
    let g := (BasedMap.const (E.obj T.obj m) (E.obj Z m)).hom
    refine ⟨g,hz m,?_⟩
    have h : (E.map p m).hom.comp g = ContinuousMap.id (E.obj T.obj m) :=
      ContinuousMap.ext fun _ => (T.coord m).injective (ContinuousMap.ext fun k => nomatch k)
    rw [h]
  have := hi p ⟨terminalFib T p,wp⟩
  have sq : CommSq a i p b := ⟨power_ext c T (fun _ _ k => nomatch k)⟩
  apply IsEmbedding.of_comp (E.map i n).hom.continuous (E.map sq.lift n).hom.continuous
  change IsEmbedding ((E.map sq.lift n).comp (E.map i n)).hom
  rw [← E.comp,sq.fac_left]
  exact ha n

variable {R : Type u} [Category.{u} R]

structure FinalLevels (E : Levels D) (F : R ⥤ D) where
  s : Cocone F
  hc : IsColimit s
  cover : ∀ (n : ℕ) (z : E.obj s.pt n),
    z = (E.obj s.pt n).point ∨ ∃ j x, E.map (s.ι.app j) n x = z
  closed : ∀ n (S : Set (E.obj s.pt n)),
    (∀ j, IsClosed ((E.map (s.ι.app j) n).hom ⁻¹' S)) → IsClosed S

theorem finalClosed (E : Levels D) (F : R ⥤ D) (n : ℕ) (S : Set (colSpace E F n))
    (h : ∀ j, IsClosed ((enter E F j n).hom ⁻¹' S)) : IsClosed S := by
  apply (quotientColMap E F n).isCoinducing.isClosed_preimage.mp
  rw [isClosed_sum_iff]
  exact ⟨isClosed_discrete _,isClosed_sigma_iff.mpr h⟩

theorem finalCover (E : Levels D) (F : R ⥤ D) (n : ℕ) (z : colSpace E F n) :
    z = (colSpace E F n).point ∨ ∃ j x, enter E F j n x = z :=
  colInd E F (P := fun z => z = (colSpace E F n).point ∨ ∃ j x, enter E F j n x = z) z (.inl rfl) (fun j x => .inr ⟨j,x,rfl⟩)

def seqFinal (F : R ⥤ Seq.{u}) : FinalLevels seq F :=
  ⟨seqCocone F,seqColimit F,finalCover seq F,finalClosed seq F⟩

def orthFinal (F : R ⥤ OrthogonalSpectrum.{u}) : FinalLevels orth F :=
  ⟨orthCocone F,orthColimit F,finalCover orth F,finalClosed orth F⟩

section Countable
variable {S : Type u} [LinearOrder S] {F : S ⥤ D}

theorem stageMono (s : Cocone F) (n : ℕ) :
    Monotone (fun j => ( Set.range (E.map (s.ι.app j) n).hom : Set (E.obj s.pt n))) := by
  intro j k hjk
  rintro _ ⟨x,rfl⟩
  let f : j ⟶ k := homOfLE hjk
  refine ⟨E.map (F.map f) n x,?_⟩
  have h := congrArg (fun a : F.obj j ⟶ s.pt => E.map a n x) (s.w f)
  rw [E.comp] at h
  exact h

theorem boundedImage (c : Concrete E) (e : ℕ ≃o S) (P : FinalLevels E F) (n : ℕ)
    {L : Type} [TopologicalSpace L] [CompactSpace L] (f : C(L,E.obj P.s.pt n)) :
    ∃ j : S, ∀ z : L, f z ∈ Set.range (E.map (P.s.ι.app j) n).hom := by
  classical
  let U (i : ℕ) : Set (E.obj P.s.pt n) := Set.range (E.map (P.s.ι.app (e i)) n).hom
  have mon : Monotone U := (stageMono (E := E) P.s n).comp e.monotone
  have cover (x : E.obj P.s.pt n) : ∃ i, x ∈ U i := by
    rcases P.cover n x with rfl|⟨j,y,h⟩
    · exact ⟨0,_,(E.map (P.s.ι.app (e 0)) n).point_eq⟩
    · obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨i,y,h⟩
  by_contra! bad
  choose x hx using fun i => bad (e i)
  let tail (i : ℕ) := {y : E.obj P.s.pt n | ∃ k, i ≤ k ∧ f (x k) = y}
  have := (c.cg P.s.pt n).1
  have closed (i : ℕ) : IsClosed (tail i) := by
    apply P.closed
    intro j
    obtain ⟨l,rfl⟩ := e.surjective j
    let a := (E.map (P.s.ι.app (e l)) n).hom
    have ht : a ⁻¹' tail i = ⋃ k : Fin l, {y | i ≤ k.val ∧ a y = f (x k.val)} := by
      ext y
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨k,hk,eq⟩
        have hkl : k < l := by
          by_contra! h
          exact hx k (mon h (show f (x k) ∈ U l from ⟨y,eq.symm⟩))
        exact ⟨⟨k,hkl⟩,hk,eq.symm⟩
      · rintro ⟨k,hk,eq⟩
        exact ⟨k.val,hk,eq.symm⟩
    rw [ht]
    exact isClosed_iUnion_of_finite fun k => isClosed_const.inter
      ((isClosed_point (c.cg P.s.pt n).2 (f (x k.val))).preimage a.continuous)
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => f ⁻¹' tail i)
    (fun _ _ ⟨k,hk,h⟩ => ⟨k,Nat.le_of_succ_le hk,h⟩)
    (fun i => ⟨x i,i,le_rfl,rfl⟩) (((closed 0).preimage f.continuous).isCompact)
    (fun i => (closed i).preimage f.continuous)
  obtain ⟨i,hi⟩ := cover (f y)
  obtain ⟨k,hk,he⟩ := Set.mem_iInter.mp hy i
  exact hx k (mon hk (he.symm ▸ hi))


theorem preserveTower (c : Concrete E) (W : Powers E) (t : ConeTargets E)
    (e : ℕ ≃o S) (P : FinalLevels E F) (hi : ∀ j, cof E (P.s.ι.app j))
    {m : ℕ} {K : TopCat.{0}} [CompactSpace K] (A : FreeAt E m K) :
    PreservesColimit F (coyoneda.obj (Opposite.op A.obj)) := by
  apply preservesColimit_of_preserves_colimit_cocone P.hc
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro x
    change A.obj ⟶ P.s.pt at x
    change ∃ (j : S) (a : A.obj ⟶ F.obj j), x = a ≫ P.s.ι.app j
    obtain ⟨j,hj⟩ := boundedImage c e P m (evalGen A x)
    have emb := cofEmbedding c W t _ (hi j) m
    choose g hg using hj
    have cg : Continuous g := emb.continuous_iff.mpr
      ((evalGen A x).continuous.congr fun z => (hg z).symm)
    obtain ⟨a,ha⟩ := (A.universal (F.obj j)).2 ⟨g,cg⟩
    refine ⟨j,a,(A.universal _).1 ?_⟩
    change evalGen A x = evalGen A (a ≫ P.s.ι.app j)
    rw [evalPost,show evalGen A a = ⟨g,cg⟩ from ha]
    exact ContinuousMap.ext fun z => (hg z).symm
  · intro j x y h
    change A.obj ⟶ F.obj j at x y
    change x ≫ P.s.ι.app j = y ≫ P.s.ι.app j at h
    have hh := congrArg (evalGen A) h
    rw [evalPost,evalPost] at hh
    have eq : x = y := (A.universal _).1 (ContinuousMap.ext fun z =>
      (cofEmbedding c W t _ (hi j) m).injective (DFunLike.congr_fun hh z))
    subst y
    exact ⟨j,𝟙 j,rfl⟩

end Countable


attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType
variable [HasColimitsOfSize.{u,u} D]

theorem smallSystem (c : Concrete E) (W : Powers E) (t : ConeTargets E)
    (P : ∀ F : Cardinal.aleph0.{u}.ord.ToType ⥤ D, FinalLevels E F)
    {s : ℕ → Test} (G : System E s) (hR : fib E ⊓ weak E ≤ (gens G).rlp)
    (hK : ∀ n, CompactSpace (s n).src) : HasSmallObjectArgument.{u} (gens G) := by
  let e : ℕ ≃o Cardinal.aleph0.{u}.ord.ToType :=
    ULift.orderIso.{u}.symm.trans
      (OrderIso.ofRelIsoLT (Nonempty.some (by simp [← Ordinal.type_eq])))
  refine ⟨⟨Cardinal.aleph0.{u}, inferInstance, inferInstance, {
    isSmall := by exact isSmall_ofHoms _
    preservesColimit := ?_ }⟩⟩
  rintro A B X Y i ⟨⟨m,n⟩⟩ f hf
  have := hK n
  let Q := P hf.F
  refine preserveTower c W t e Q ?_ (G m n).left
  intro j
  have le : (coproducts.{u} (ofHoms (gens G).homFamily)).pushouts ≤
      (fib E ⊓ weak E).llp := by
    rw [ofHoms_homFamily]
    refine le_trans (pushouts_le_llp_rlp (coproducts.{u} (gens G))) ?_
    rw [rlp_coproducts]
    exact antitone_llp hR
  let h := (hf.transfiniteCompositionOfShape (gens G).homFamily).ofLE le
  have he : (fib E ⊓ weak E).llp (hf.incl.app j) := h.mem_incl_app j
  let iso := hf.isColimit.coconePointUniqueUpToIso Q.hc
  have eq : hf.incl.app j ≫ iso.hom = Q.s.ι.app j :=
    hf.isColimit.comp_coconePointUniqueUpToIso_hom Q.hc j
  rw [← eq]
  exact (fib E ⊓ weak E).llp.comp_mem _ _ he (MorphismProperty.of_isIso _ _)

end Smallness

open P202Specs.Topology
theorem finish [HasLimitsOfSize.{u,u} D] [HasColimitsOfSize.{u,u} D]
    (c : Concrete E) (W : Powers E) (t : ConeTargets E) (free : hasBasedFree E)
    (P : ∀ F : Cardinal.aleph0.{u}.ord.ToType ⥤ D, FinalLevels E F)
    (he : enriched (mapping c)) : level E := by
  have hb : HasSmallObjectArgument.{u} (gens (boundaries free)) :=
    smallSystem c W t P _ (bdRight c.cg _).symm.le
      (fun n => isCompact_iff_compactSpace.mp (closedBoundary n).isCompact)
  have hj : HasSmallObjectArgument.{u} (gens (cylinders free)) :=
    smallSystem c W t P _ (by rw [cylinderRight]; exact inf_le_left)
      (fun n => inferInstanceAs (CompactSpace (Disk n)))
  exact levelOfSmall c W free he

theorem both : LevelSpec.both.{u} := by
  have := seqLimits.{u}
  have := seqColimits.{u}
  have := orthLimits.{u}
  have := orthColimits.{u}
  exact ⟨finish seqConcrete seqPowers seqTargets seqFree seqFinal (seqEnriched _),
    finish orthConcrete orthPowers orthTargets orthFree orthFinal (orthEnriched _)⟩
end IndexGeometry.TOP05.LevelModel
