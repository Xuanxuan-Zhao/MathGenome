import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.FilteredNerves
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeCubeLifting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationRestriction
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.MinimalKanFactorization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationUnionUnit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Quillen
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationJoin
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationFiniteTests
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationTestAcyclic

noncomputable section
open CategoryTheory CategoryTheory.Limits Set Topology
namespace IndexGeometry.TOP05.PermutationUnit.Unions
open OrthogonalSpec ConvolutionSpec PermutationSpec
universe u

open TopologicalSpace

/-- A separable compact test factors through one closed stage. Either its
dense sequence is bounded, or it provides a countable cofinal family. -/
theorem boundedRange {J : Type u} [LinearOrder J] [OrderBot J]
    {X : Type u} [TopologicalSpace X] [T1Space X]
    (V : J → Set X) (mon : Monotone V) (cover : ∀ x, ∃ j, x ∈ V j)
    (cl : ∀ j, IsClosed (V j))
    (fin : ∀ S : Set X, (∀ j, IsClosed (V j ∩ S)) → IsClosed S)
    {L : Type} [TopologicalSpace L] [CompactSpace L] [SeparableSpace L] [Nonempty L]
    (f : C(L,X)) : ∃ j, ∀ z, f z ∈ V j := by
  classical
  choose a ha using fun i => cover (f (denseSeq L i))
  by_cases h : BddAbove (range a)
  · obtain ⟨j,hj⟩ := h
    refine ⟨j, fun z => ?_⟩
    exact closure_minimal (t := f ⁻¹' V j)
      (by rintro _ ⟨i,rfl⟩; exact mon (hj (mem_range_self i)) (ha i))
      ((cl j).preimage f.continuous) (denseRange_denseSeq L z)
  let e (i : ℕ) := (Finset.range (i+1)).sup a
  have co (j : J) : ∃ l, ∀ k, l ≤ k → j ≤ e k := by
    by_contra! b
    apply h
    refine ⟨j, ?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨k,hk,lt⟩ := b i
    exact (Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans lt.le
  by_contra! bad
  choose x hx using fun k => bad (e k)
  let tail (i : ℕ) := {y : X | ∃ k, i ≤ k ∧ f (x k) = y}
  have closed (i : ℕ) : IsClosed (tail i) := by
    apply fin
    intro j
    obtain ⟨l,hl⟩ := co j
    apply Set.Finite.isClosed
    apply ((Set.finite_Iio l).image (fun k => f (x k))).subset
    rintro _ ⟨hy,k,_,rfl⟩
    exact ⟨k, lt_of_not_ge (fun hk => hx k (mon (hl k hk) hy)),rfl⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => f ⁻¹' tail i)
    (fun _ _ ⟨k,hk,hk'⟩ => ⟨k,Nat.le_of_succ_le hk,hk'⟩)
    (fun i => ⟨x i,i,le_rfl,rfl⟩) (((closed 0).preimage f.continuous).isCompact)
    (fun i => (closed i).preimage f.continuous)
  obtain ⟨j,hj⟩ := cover (f y)
  obtain ⟨l,hl⟩ := co j
  obtain ⟨k,hk,he⟩ := Set.mem_iInter.mp hy l
  exact hx k (mon (hl k hk) (he.symm ▸ hj))

open private isClosed_point from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

section
variable {J : Type u} [LinearOrder J] [OrderBot J] {G : J ⥤ Sp.{u}} (c : Cocone G)

abbrev leg (j : J) (n : ℕ) := (LevelSpec.orth.map (c.ι.app j) n).hom

theorem simplexBound (hc : IsColimit c)
    (emb : ∀ j n, IsClosedEmbedding (leg c j n)) (n : ℕ) (q : Deg)
    (f : C(D q, LevelSpec.orth.obj c.pt n)) :
    ∃ j, ∀ z, f z ∈ range (leg c j n) := by
  have H := Quillen.finalOn (LevelModel.orthFinal G) c hc
  have : UCompactlyGeneratedSpace.{u} (LevelSpec.orth.obj c.pt n) := (c.pt.property.convenient n).1
  have : SecondCountableTopology (D q) := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (q.unop.len+1))).secondCountableTopology
  have : T1Space (LevelSpec.orth.obj c.pt n) :=
    ⟨isClosed_point (c.pt.property.convenient n).2⟩
  refine @boundedRange J _ _ (LevelSpec.orth.obj c.pt n) (inferInstanceAs (TopologicalSpace (LevelSpec.orth.obj c.pt n))) inferInstance (fun j => range (leg c j n)) (LevelModel.stageMono (E := LevelSpec.orth) c n) ?_
    (fun j => (emb j n).isClosed_range) ?_ (D q) inferInstance inferInstance inferInstance inferInstance f
  · intro x
    rcases H.1 n x with h|⟨j,y,h⟩
    · exact ⟨⊥,_,(LevelSpec.orth.map (c.ι.app ⊥) n).point_eq.trans h.symm⟩
    · exact ⟨j,y,h⟩
  · intro S hs
    apply H.2 n
    intro j
    simpa only [preimage_inter, preimage_range, univ_inter] using
      (hs j).preimage (leg c j n).continuous

abbrev simplex (X : SimSpec.{u}) (n : ℕ) (q : Deg) := (X.level n).obj.obj q

abbrev atSimplex {X Y : SimSpec.{u}} (f : X ⟶ Y) (n : ℕ) (q : Deg)
    (x : simplex X n q) : simplex Y n q := ((show Hom X Y from f).app n).app q x

theorem simplexLift (hc : IsColimit c)
    (emb : ∀ j n, IsClosedEmbedding (leg c j n)) (n : ℕ) (q : Deg)
    (x : simplex (U.obj c.pt) n q) :
    ∃ j y, atSimplex (U.map (c.ι.app j)) n q y = x := by
  let f := ev (A := c.pt.val.level n) (q := q) x
  obtain ⟨j,hj⟩ := simplexBound c hc emb n q f
  choose b hb using hj
  have e : leg c j n ∘ b = f := funext hb
  have cont : Continuous b := (emb j n).isEmbedding.continuous_iff.mpr
    (e.symm ▸ f.continuous : Continuous (leg c j n ∘ b))
  refine ⟨j,pack (A := (G.obj j).val.level n) (q := q) ⟨b,cont⟩,?_⟩
  apply (TopCat.toSSetObjEquiv (TopCat.of (c.pt.val.level n)) q).injective
  exact ContinuousMap.ext hb

omit [OrderBot J] in
theorem simplexInj (emb : ∀ j n, IsClosedEmbedding (leg c j n))
    (j : J) (n : ℕ) (q : Deg) : Function.Injective (atSimplex (U.map (c.ι.app j)) n q) := by
  intro x y h
  apply (TopCat.toSSetObjEquiv (TopCat.of ((G.obj j).val.level n)) q).injective
  apply ContinuousMap.ext
  intro t
  apply (emb j n).injective
  exact congrArg (fun z => ev (A := c.pt.val.level n) (q := q) z t) h
end

section Descent

variable {J : Type u} [LinearOrder J] [OrderBot J] {G : J ⥤ SimSpec.{u}}

/-- Colimits can be checked on the underlying sets of simplices for
increasing unions. Injectivity of each leg detects all identifications. -/
def colimitOfUnion (c : Cocone G)
    (cov : ∀ n q (x : simplex c.pt n q), ∃ j y, atSimplex (c.ι.app j) n q y = x)
    (inj : ∀ j n q, Function.Injective (atSimplex (c.ι.app j) n q)) : IsColimit c := by
  classical
  have cp := cov
  choose ix rep eq using cp
  let d (s : Cocone G) (n : ℕ) (q : Deg) (x : simplex c.pt n q) :=
    atSimplex (s.ι.app (ix n q x)) n q (rep n q x)
  have step (s : Cocone G) (n : ℕ) (q : Deg) {i j : J} (a : i ⟶ j)
      (x : simplex (G.obj i) n q) :
      atSimplex (s.ι.app j) n q (atSimplex (G.map a) n q x) =
        atSimplex (s.ι.app i) n q x :=
    congrArg (fun f => atSimplex f n q x) (s.w a)
  have fac (s : Cocone G) (n : ℕ) (q : Deg) (j : J) (y : simplex (G.obj j) n q) :
      d s n q (atSimplex (c.ι.app j) n q y) = atSimplex (s.ι.app j) n q y := by
    let x := atSimplex (c.ι.app j) n q y
    let i := ix n q x
    let a : i ⟶ max i j := homOfLE (le_max_left _ _)
    let b : j ⟶ max i j := homOfLE (le_max_right _ _)
    exact (step s n q a (rep n q x)).symm.trans ((congrArg
      (atSimplex (s.ι.app (max i j)) n q) (inj _ n q
        ((step c n q a _).trans ((eq n q x).trans (step c n q b y).symm)))).trans
          (step s n q b y))
  let desc (s : Cocone G) : Hom c.pt s.pt := {
    app := fun n => {
      app := fun q => TypeCat.ofHom (d s n q)
      naturality := by
        intro p q f
        ext x
        obtain ⟨j,y,rfl⟩ := cov n p x
        have e (t : Cocone G) :
            (t.pt.level n).obj.map f (atSimplex (t.ι.app j) n p y) =
              atSimplex (t.ι.app j) n q (( (G.obj j).level n).obj.map f y) :=
          (ConcreteCategory.congr_hom (((show Hom _ _ from t.ι.app j).app n).naturality f) y).symm
        change d s n q ((c.pt.level n).obj.map f (atSimplex (c.ι.app j) n p y)) =
          (s.pt.level n).obj.map f (d s n p (atSimplex (c.ι.app j) n p y))
        rw [e c,fac,fac,e s] }
    pt := by
      intro n q
      have e (t : Cocone G) : atSimplex (t.ι.app ⊥) n q (((G.obj ⊥).level n).pt q) =
          (t.pt.level n).pt q := (show Hom _ _ from t.ι.app ⊥).pt n q
      change d s n q ((c.pt.level n).pt q) = (s.pt.level n).pt q
      rw [← e c,fac,e s]
    nat := by
      intro q m n a x
      obtain ⟨j,y,rfl⟩ := cov m q x
      have e (t : Cocone G) : atSimplex (t.ι.app j) n q ((G.obj j).act a y) =
          t.pt.act a (atSimplex (t.ι.app j) m q y) := (show Hom _ _ from t.ι.app j).nat a y
      change d s n q (c.pt.act a (atSimplex (c.ι.app j) m q y)) =
        s.pt.act a (d s m q (atSimplex (c.ι.app j) m q y))
      rw [← e c,fac,fac,e s] }
  refine IsColimit.mk (fun s => desc s) ?_ ?_
  · intro s j
    apply Hom.ext
    funext n
    ext q y
    exact fac s n q j y
  · intro s f hf
    apply Hom.ext
    funext n
    ext q x
    obtain ⟨j,y,rfl⟩ := cov n q x
    exact (congrArg (fun g => atSimplex g n q y) (hf j)).trans (fac s n q j y).symm
end Descent

def singularColimit {J : Type u} [LinearOrder J] [OrderBot J] {G : J ⥤ Sp.{u}}
    (c : Cocone G) (hc : IsColimit c)
    (emb : ∀ j n, IsClosedEmbedding (leg c j n)) : IsColimit (U.mapCocone c) :=
  colimitOfUnion _ (simplexLift c hc emb) (simplexInj c emb)


/-- When the order has a largest element the colimit test reduces to
the test there, with no hypotheses on transition maps. -/
theorem unitOfTop {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)
    {J : Type u} [LinearOrder J] [OrderTop J] (G : J ⥤ SimSpec.{u})
    (c : Cocone G) (hc : IsColimit c)
    (h : stable (adj.unit.app (G.obj ⊤))) : stable (adj.unit.app c.pt) := by
  let i := c.ι.app ⊤
  have hi : IsIso i := hc.isIso_ι_app_of_isTerminal _ isTerminalTop
  let L := levelWeak.{u}.Q
  let T := P ⋙ U
  intro Z hz
  have aux {A B : SimSpec.{u}} (g : A ⟶ B) [IsIso g] :
      Function.Bijective (fun x : L.obj B ⟶ L.obj Z => L.map g ≫ x) :=
    ⟨fun _ _ e => (cancel_epi (L.map g)).mp e, fun a => ⟨inv (L.map g) ≫ a, by simp⟩⟩
  have eq : (fun x : L.obj c.pt ⟶ L.obj Z => L.map i ≫ x) ∘
      (fun x : L.obj (T.obj c.pt) ⟶ L.obj Z => L.map (adj.unit.app c.pt) ≫ x) =
      (fun x : L.obj (T.obj (G.obj ⊤)) ⟶ L.obj Z =>
        L.map (adj.unit.app (G.obj ⊤)) ≫ x) ∘
      (fun x : L.obj (T.obj c.pt) ⟶ L.obj Z => L.map (T.map i) ≫ x) := by
    funext x
    simp only [Function.comp_apply, ← Category.assoc, ← Functor.map_comp]
    exact congrArg (fun f => L.map f ≫ x) (adj.unit.naturality i)
  apply (Function.Bijective.of_comp_iff' (aux i) (fun x : L.obj (T.obj c.pt) ⟶ L.obj Z => L.map (adj.unit.app c.pt) ≫ x)).mp
  exact (congrArg Function.Bijective eq).mpr ((h Z hz).comp (aux (T.map i)))


/-- Apply the topological union argument to the prolongation of the given
simplicial diagram, before testing the unit in the localization. -/
def prolongedUnion {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)
    {J : Type u} [LinearOrder J] [OrderBot J] {G : J ⥤ SimSpec.{u}}
    (c : Cocone G) (hc : IsColimit c)
    (emb : ∀ j n, IsClosedEmbedding (leg (P.mapCocone c) j n)) :
    IsColimit ((P ⋙ U).mapCocone c) := by
  have : PreservesColimitsOfSize.{u,u} P := adj.leftAdjoint_preservesColimits
  exact singularColimit (P.mapCocone c) (isColimitOfPreserves P hc) emb


open JointGeometry.Spectra.Specs LevelModel LevelSpec
open private weakHausdorff_quotient from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

section OrderedColimits
variable {J : Type u} [LinearOrder J] [OrderBot J] (G : J ⥤ Sp.{u}) (n : ℕ)

abbrev Stage (i : J) := orth.obj (G.obj i) n
abbrev move {i j : J} (h : i ≤ j) := (orth.map (G.map (homOfLE h)) n).hom

omit [OrderBot J] in
lemma move_comp {i j k : J} (h : i ≤ j) (l : j ≤ k) (x : Stage G n i) :
    move G n l (move G n h x) = move G n (h.trans l) x := by
  change (orth.map (G.map (homOfLE h) ≫ G.map (homOfLE l)) n) x = _
  rw [← G.map_comp]
  rfl

def projectTo (j : J) : Pieces orth G n → Stage G n j :=
  Sum.elim (fun _ => (Stage G n j).point)
    (fun z => if h : z.1 ≤ j then move G n h z.2 else (Stage G n j).point)

omit [OrderBot J] in
lemma continuous_projectTo (j : J) : Continuous (projectTo G n j) := by
  apply continuous_sum_dom.mpr
  refine ⟨continuous_const,continuous_sigma fun i => ?_⟩
  simp only [Function.comp_apply, projectTo, Sum.elim_inr]
  by_cases hi : i ≤ j
  · simpa only [dite_eq_left hi] using (move G n hi).continuous
  · simp only [dite_eq_right hi, continuous_const]

def indexOfPiece : Pieces orth G n → J :=
  Sum.elim (fun _ => ⊥) Sigma.fst

lemma pieceBound (K : CompHaus.{u}) (a : C(K,Pieces orth G n)) :
    ∃ j, ∀ t, indexOfPiece G n (a t) ≤ j := by
  let : TopologicalSpace J := ⊥
  let : DiscreteTopology J := ⟨rfl⟩
  have h : Continuous (indexOfPiece G n) :=
    continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun _ => continuous_const⟩
  obtain ⟨j,hj⟩ := (isCompact_range (h.comp a.continuous)).finite_of_discrete.bddAbove
  exact ⟨j,fun t => hj (mem_range_self t)⟩

abbrev raw (x : Pieces orth G n) : rawCol orth G n := Quot.mk _ x

lemma raw_project (j : J) (x : Pieces orth G n) (h : indexOfPiece G n x ≤ j) :
    raw G n (.inr ⟨j,projectTo G n j x⟩) = raw G n x := by
  rcases x with _|⟨i,y⟩
  · exact Quot.sound (.base j)
  · change i ≤ j at h
    simp only [projectTo, Sum.elim_inr, dite_eq_left h]
    exact (Quot.sound (Glue.arrow (E := orth) (F := G) (n := n) (homOfLE h) y)).symm

lemma raw_eventually {x y : Pieces orth G n} (h : raw G n x = raw G n y) :
    ∃ j : J, ∀ k, j ≤ k → projectTo G n k x = projectTo G n k y := by
  have e := Quot.eqvGen_exact h
  clear h
  induction e with
  | rel x y r =>
    cases r with
    | base i =>
      refine ⟨i,fun k hk => ?_⟩
      simp only [projectTo, Sum.elim_inr, Sum.elim_inl, dite_eq_left hk]
      exact (orth.map (G.map (homOfLE hk)) n).point_eq
    | @arrow i j f x =>
      refine ⟨j,fun k hk => ?_⟩
      have hi := (leOfHom f).trans hk
      simp only [projectTo, Sum.elim_inr, dite_eq_left hi, dite_eq_left hk]
      exact (move_comp G n (leOfHom f) hk x).symm
  | refl x => exact ⟨⊥,fun _ _ => rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨j,fun k hk => (hj k hk).symm⟩
  | trans _ _ _ _ _ ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨max i j,fun k hk => (hi k (le_of_max_le_left hk)).trans
      (hj k (le_of_max_le_right hk))⟩

variable (inj : ∀ {i j : J} (f : i ⟶ j), Function.Injective (orth.map (G.map f) n).hom)
include inj

lemma raw_injective (j : J) :
    Function.Injective (fun x : Stage G n j => raw G n (.inr ⟨j,x⟩)) := by
  intro x y h
  obtain ⟨i,hi⟩ := raw_eventually G n h
  have e := hi (max i j) (le_max_left _ _)
  have hj := le_max_right i j
  simp only [projectTo, Sum.elim_inr, dite_eq_left hj] at e
  exact inj (homOfLE hj) e

lemma raw_weakHausdorff : WeakHausdorff.{u} (rawCol orth G n) := by
  let : ∀ j, UCompactlyGeneratedSpace.{u} (Stage G n j) :=
    fun j => ((G.obj j).property.convenient n).1
  apply weakHausdorff_quotient (q := raw G n) isQuotientMap_quot_mk
  intro K a b
  obtain ⟨i,hi⟩ := pieceBound G n K a
  obtain ⟨j,hj⟩ := pieceBound G n K b
  let k := max i j
  let p : C(Pieces orth G n,Stage G n k) := ⟨_,continuous_projectTo G n k⟩
  convert ((G.obj k).property.convenient n).2 K (p.comp a) (p.comp b) using 1
  ext t
  change raw G n (a t) = raw G n (b t) ↔ projectTo G n k (a t) = projectTo G n k (b t)
  rw [← raw_project G n k (a t) ((hi t).trans (le_max_left _ _)),
      ← raw_project G n k (b t) ((hj t).trans (le_max_right _ _))]
  exact (raw_injective G n inj k).eq_iff

lemma enter_injective (j : J) : Function.Injective (enter orth G j n).hom := by
  intro x y h
  let r := reflectionDesc (raw_weakHausdorff G n inj) (BasedMap.id (rawCol orth G n))
  exact raw_injective G n inj j (congrArg r h)

omit inj in
lemma leg_injective (c : Cocone G) (hc : IsColimit c)
    (hi : ∀ {i j : J} (f : i ⟶ j), Function.Injective (orth.map (G.map f) n).hom)
    (j : J) : Function.Injective (leg c j n) := by
  intro x y h
  let d := hc.desc (orthCocone G)
  have eq (z : Stage G n j) : orth.map d n (leg c j n z) = enter orth G j n z := by
    change orth.map (c.ι.app j ≫ d) n z = _
    rw [show c.ι.app j ≫ d = _ from hc.fac (orthCocone G) j]
    rfl
  exact enter_injective G n hi j ((eq x).symm.trans ((congrArg (orth.map d n) h).trans (eq y)))

omit inj in
theorem leg_closedEmbedding (c : Cocone G) (hc : IsColimit c)
    (ht : ∀ {i j : J} (f : i ⟶ j), IsClosedEmbedding (orth.map (G.map f) n).hom)
    (j : J) : IsClosedEmbedding (leg c j n) := by
  have hi := leg_injective G n c hc (fun f => (ht f).injective)
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (leg c j n).continuous (hi j)
  intro S hS
  apply (Quillen.finalOn (orthFinal G) c hc).2 n
  intro i
  have w {a b : J} (f : a ⟶ b) (x : Stage G n a) :
      leg c b n (orth.map (G.map f) n x) = leg c a n x :=
    congrArg (fun g => orth.map g n x) (c.w f)
  change IsClosed (leg c i n ⁻¹' (leg c j n '' S))
  rcases le_total j i with h|h
  · let f := homOfLE h
    have e : (leg c j n : _ → _) = (leg c i n : _ → _) ∘ (orth.map (G.map f) n).hom := by
      funext x
      exact (w f x).symm
    rw [e,image_comp,preimage_image_eq _ (hi i)]
    exact (ht f).isClosedMap S hS
  · let f := homOfLE h
    have e : (leg c i n : _ → _) = (leg c j n : _ → _) ∘ (orth.map (G.map f) n).hom := by
      funext x
      exact (w f x).symm
    rw [e,preimage_comp,preimage_image_eq _ (hi j)]
    exact hS.preimage (orth.map (G.map f) n).hom.continuous
end OrderedColimits

section Cone
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open scoped Simplicial
open SSet.modelCategoryQuillen
open private fillEnd whisker_zero from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.MinimalKanFactorization

/-- A contraction and Kan lifting extend every simplicial boundary. -/
theorem extendBoundary (A : BasedSpace.{u}) [SSet.KanComplex (sing A)]
    (H : (ContinuousMap.const A A.point).Homotopy (ContinuousMap.id A))
    (k : ℕ) (x : (∂Δ[k] : SSet.{u}) ⟶ sing A) :
    ∃ y : (Δ[k] : SSet.{u}) ⟶ sing A, ∂Δ[k].ι ≫ y = x := by
  let B : (Δ[k] : SSet.{u}).Subcomplex := ∂Δ[k]
  let p := terminal.from (sing A)
  let z : TopCat.of A ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const A A.point)
  let T : TopCat.Homotopy z (𝟙 (TopCat.of A)) := H
  let R := TopCat.Homotopy.toSSet T
  let v : (Δ[k] : SSet.{u}) ⟶ sing A := {
    app := fun q => TypeCat.ofHom (fun _ => (singularLevel A).pt q)
    naturality := by intros; rfl }
  let s := x ▷ Δ[1] ≫ R.h
  have h₀ : SSet.ι₀ ≫ s = B.ι ≫ v := by
    unfold s
    rw [SSet.ι₀_comp_assoc, R.h₀]
    rfl
  have h₁ : SSet.ι₁ ≫ s = x := by
    unfold s
    rw [SSet.ι₁_comp_assoc, R.h₁, TopCat.toSSet.map_id, Category.comp_id]
  obtain ⟨F,hF,_,_⟩ := fillEnd B p 1 v s (v ≫ p)
    (by rw [whisker_zero,Category.assoc,h₀]) (terminalIsTerminal.hom_ext _ _) rfl
  refine ⟨SSet.ι₁ ≫ F,?_⟩
  change B.ι ≫ SSet.ι₁ ≫ F = _
  rw [← SSet.ι₁_comp_assoc,hF,h₁]

lemma extendToCone (kan : ∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj)
    {X Y : SimSpec.{u}} (f : X ⟶ Y) (hf : PermutationSpec.trivial.llp f)
    (A : Sp.{u}) (a : X ⟶ U.obj (orthTensor intervalObj A)) :
    ∃ b : Y ⟶ U.obj (orthTensor intervalObj A), f ≫ b = a := by
  let B := orthTensor intervalObj A
  let p := forgetPoint (U.obj B)
  have ht : PermutationSpec.trivial p := by
    intro n k
    constructor
    intro x y sq
    have : SSet.KanComplex (sing (B.val.level n)) := kan B n
    obtain ⟨l,hl⟩ := extendBoundary (B.val.level n) (contract (A.val.level n)) k x
    exact ⟨⟨⟨l,hl,by ext; rfl⟩⟩⟩
  have := hf p ht
  have sq : CommSq a f p (forgetPoint Y) := ⟨by apply Hom.ext; funext n; rfl⟩
  exact ⟨sq.lift,sq.fac_left⟩
end Cone

/-- A closed embedding composite detects a closed embedding through a
compactly generated weak Hausdorff intermediate space. -/
theorem closedOfComp {X Y Z : BasedSpace.{u}} (hy : IsCGWH Y)
    (f : C(X,Y)) (g : C(Y,Z)) (h : IsClosedEmbedding (g.comp f)) :
    IsClosedEmbedding f := by
  refine ⟨IsEmbedding.of_comp f.continuous g.continuous h.isEmbedding,?_⟩
  have := hy.1
  apply UCompactlyGeneratedSpace.isClosed
  intro K a
  let S := (g.comp a) ⁻¹' range (g.comp f)
  have hs : IsClosed S := h.isClosed_range.preimage (g.comp a).continuous
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs.isCompact
  choose b hb using fun t : S => (show ∃ x, g (f x) = g (a t.val) from t.property)
  have cb : Continuous b := h.isEmbedding.continuous_iff.mpr (by
    rw [show (g.comp f) ∘ b = (g.comp a) ∘ Subtype.val from funext hb]
    exact (g.comp a).continuous.comp continuous_subtype_val)
  let u : C(CompHaus.of S,Y) := ⟨fun t => f (b t),f.continuous.comp cb⟩
  let v : C(CompHaus.of S,Y) := ⟨fun t => a t.val,a.continuous.comp continuous_subtype_val⟩
  convert hs.isClosedMap_subtype_val _ (hy.2 (CompHaus.of S) u v) using 1
  ext t
  constructor
  · rintro ⟨x,hx⟩
    let s : S := ⟨t,x,congrArg g hx⟩
    have e : b s = x := h.injective ((hb s).trans (congrArg g hx).symm)
    exact ⟨s,(congrArg f e).trans hx,rfl⟩
  · rintro ⟨s,he,rfl⟩
    exact ⟨b s,he⟩

open Spaces SpaceBridge
open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private eq_collapse from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

lemma tip_closed (A : BasedSpace.{u}) (ha : IsCGWH A) :
    IsClosedEmbedding (smashPoint intervalObj.val A tip) := by
  let K := intervalObj.{u}.val
  refine ⟨coneEmbed A ha,?_⟩
  apply (smashQ K A).isCoinducing.isClosed_preimage.mp
  have := ha.1
  have := intervalObj.{u}.property.1
  have hp := rawPair K A
  have cl : IsClosed {z : product K A | z.1 = tip ∨ z.1 = K.point ∨ z.2 = A.point} :=
    ((isClosed_point intervalObj.property.2 tip).preimage hp.fst).union
      (((isClosed_point intervalObj.property.2 K.point).preimage hp.fst).union
        ((isClosed_point ha.2 A.point).preimage hp.snd))
  convert cl using 1
  ext z
  constructor
  · rintro ⟨x,hx⟩
    rcases (eq_collapse (fun p : K × A => p.1 = K.point ∨ p.2 = A.point)
      (tip,x) (z.1,z.2)).mp hx with h|h
    · exact .inl (congrArg Prod.fst h).symm
    · exact .inr h.2
  · rintro (h|h)
    · exact ⟨z.2,congrArg (fun t => smashPoint K A t z.2) h.symm⟩
    · exact ⟨A.point,(smashBase (.inr rfl)).trans (smashBase h).symm⟩

theorem prolongation_closedEmbedding {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)
    (kan : ∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj)
    {X Y : SimSpec.{u}} (f : X ⟶ Y) (hf : PermutationSpec.trivial.llp f) (n : ℕ) :
    IsClosedEmbedding (orth.map (P.map f) n).hom := by
  let a := orthTag intervalObj (P.obj X) tip
  obtain ⟨b,hb⟩ := extendToCone kan f hf (P.obj X) (adj.homEquiv X _ a)
  let g := (adj.homEquiv Y _).symm b
  have e : P.map f ≫ g = a := by
    unfold g
    rw [← adj.homEquiv_naturality_left_symm,hb,Equiv.symm_apply_apply]
  apply closedOfComp (X := orth.obj (P.obj X) n) (Y := orth.obj (P.obj Y) n)
    (Z := orth.obj (orthTensor intervalObj (P.obj X)) n)
    ((P.obj Y).property.convenient n) _ (orth.map g n).hom
  change IsClosedEmbedding (orth.map (P.map f ≫ g) n).hom
  rw [e]
  exact tip_closed _ ((P.obj X).property.convenient n)

/-- The composite with singular preserves these particular colimits by
the closed embedding theorem and compactness of simplices. -/
def unitTargetColimit {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)
    (kan : ∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj)
    {J : Type u} [LinearOrder J] [OrderBot J] {G : J ⥤ SimSpec.{u}}
    (c : Cocone G) (hc : IsColimit c)
    (hf : ∀ {i j} (f : i ⟶ j), PermutationSpec.trivial.llp (G.map f)) :
    IsColimit ((P ⋙ U).mapCocone c) := by
  have : PreservesColimitsOfSize.{u,u} P := adj.leftAdjoint_preservesColimits
  exact prolongedUnion adj c hc (fun j n =>
    leg_closedEmbedding (G ⋙ P) n (P.mapCocone c) (isColimitOfPreserves P hc)
      (fun f => prolongation_closedEmbedding adj kan _ (hf f) n) j)


open KTheoryFoundations.TopologyModelSpec (realization)
open KTheoryFoundations.Topology (whiteheadCompatibility)
open KTheoryFoundations.Topology.RelativeCubeLifting (weakEquivalence_iff_hasRelativeCubeLifting)
open P202Specs.Topology (CubeBoundary UnitCube)
open private compactMaps_lift compactMap_lift_relative realizedPostcomp from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.FilteredNerves

/-- Relative cube tests commute with filtered simplicial colimits, even
when the maps of the diagrams are not monomorphisms. -/
theorem weakFiltered {J : Type u} [SmallCategory J] [IsFiltered J]
    {G H : J ⥤ SSet.{u}} (α : G ⟶ H) (c : Cocone G) (d : Cocone H)
    (hc : IsColimit c) (hd : IsColimit d) (f : c.pt ⟶ d.pt)
    (comm : ∀ i, c.ι.app i ≫ f = α.app i ≫ d.ι.app i)
    (h : ∀ i, PermutationSpec.weak (α.app i)) : PermutationSpec.weak f := by
  apply (whiteheadCompatibility (realization.map f).hom).mp
  apply (weakEquivalence_iff_hasRelativeCubeLifting _).mpr
  intro n a b hab
  have : CompactSpace (↥(CubeBoundary n)) :=
    isCompact_iff_compactSpace.mp (closedBoundary n).isCompact
  let q : C(↥(CubeBoundary n),UnitCube n) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨i,x,hx⟩ := compactMaps_lift hc a
  have e : b.comp q = (realization.map (d.ι.app i)).hom.comp
      ((realization.map (α.app i)).hom.comp x) := by
    rw [realizedPostcomp, ← comm, ← realizedPostcomp, hx]
    exact ContinuousMap.ext fun t => (hab t).symm
  obtain ⟨k,g,y,hy,ey⟩ := compactMap_lift_relative hd q b _ e
  let z := (realization.map (G.map g)).hom.comp x
  have hz : (realization.map (c.ι.app k)).hom.comp z = a := by
    unfold z
    rw [realizedPostcomp,c.w,hx]
  have ez : (realization.map (α.app k)).hom.comp z = y.comp q := by
    unfold z
    rw [ey,realizedPostcomp,realizedPostcomp,α.naturality]
  have wk := (whiteheadCompatibility (realization.map (α.app k)).hom).mpr (h k)
  obtain ⟨w,hw,⟨L⟩⟩ := (weakEquivalence_iff_hasRelativeCubeLifting _).mp wk n z y
    (fun t => DFunLike.congr_fun ez t)
  refine ⟨(realization.map (c.ι.app k)).hom.comp w, ?_, ?_⟩
  · intro t
    exact (congrArg (realization.map (c.ι.app k)) (hw t)).trans (DFunLike.congr_fun hz t)
  · have R := L.compContinuousMap (realization.map (d.ι.app k)).hom
    rw [hy,realizedPostcomp,← comm,← realizedPostcomp] at R
    exact ⟨R⟩

open PermutationUnitSpec (evaluate)

/-- Any system of weak equivalence tests preserving a pair of filtered
colimits carries pointwise equivalences to an equivalence of their vertices. -/
theorem testFiltered {J : Type u} [SmallCategory J] [IsFiltered J]
    {G H : J ⥤ SimSpec.{u}} (α : G ⟶ H) (c : Cocone G) (d : Cocone H)
    (hc : IsColimit c) (hd : IsColimit d) (f : c.pt ⟶ d.pt)
    (comm : ∀ i, c.ι.app i ≫ f = α.app i ≫ d.ι.app i)
    (T : SimSpec.{u} ⥤ SSet.{u}) [PreservesColimit G T] [PreservesColimit H T]
    (h : ∀ i, PermutationSpec.weak (T.map (α.app i))) :
    PermutationSpec.weak (T.map f) := by
  refine weakFiltered (Functor.whiskerRight α T) (T.mapCocone c) (T.mapCocone d)
    (isColimitOfPreserves T hc) (isColimitOfPreserves T hd) (T.map f) ?_ h
  intro i
  change T.map (c.ι.app i) ≫ T.map f = T.map (α.app i) ≫ T.map (d.ι.app i)
  rw [← T.map_comp,← T.map_comp,comm]

/-- Reduction to a functorial omega replacement commuting levelwise with
these two colimits. No stable closure property is used in the reduction. -/
theorem unitOfReplacement {P : SimSpec.{u} ⥤ Sp.{u}} (adj : P ⊣ U)
    (kan : ∀ A : Sp.{u}, ∀ n, SSet.KanComplex ((singular A).level n).obj)
    {J : Type u} [LinearOrder J] [OrderBot J] {G : J ⥤ SimSpec.{u}}
    (c : Cocone G) (hc : IsColimit c)
    (hf : ∀ {i j} (f : i ⟶ j), PermutationSpec.trivial.llp (G.map f))
    (h : ∀ i, stable (adj.unit.app (G.obj i)))
    (R : SimSpec.{u} ⥤ SimSpec.{u}) (r : 𝟭 _ ⟶ R)
    (ho : ∀ X, omega (R.obj X)) (hr : ∀ X, stable (r.app X))
    (hG : ∀ n, PreservesColimit G (R ⋙ evaluate n))
    (hH : ∀ n, PreservesColimit (G ⋙ P ⋙ U) (R ⋙ evaluate n)) :
    stable (adj.unit.app c.pt) := by
  have detect {X Y : SimSpec.{u}} (f : X ⟶ Y) : stable f ↔ levelWeak (R.map f) :=
    (PermutationRestriction.stableSquare (f := f) (g := R.map f) (r.naturality f)
      (hr X) (hr Y)).trans (PermutationRestriction.stableOmega _ (ho X) (ho Y))
  apply (detect _).mpr
  intro n
  let T := R ⋙ evaluate n
  have : PreservesColimit G T := hG n
  have : PreservesColimit (G ⋙ P ⋙ U) T := hH n
  exact testFiltered (G := G) (H := G ⋙ P ⋙ U) (Functor.whiskerLeft G adj.unit) c ((P ⋙ U).mapCocone c)
    hc (unitTargetColimit adj kan c hc hf) (adj.unit.app c.pt)
    (fun i => adj.unit.naturality (c.ι.app i)) T (fun i => (detect _).mp (h i) n)


namespace Pointwise
variable {J : Type u} [SmallCategory J] [IsFiltered J] (G : J ⥤ SimSpec.{u})

abbrev levels (n : ℕ) := G ⋙ evaluate n
abbrev L (n : ℕ) := colimit (levels G n)
abbrev incl (n : ℕ) (j : J) := colimit.ι (levels G n) j
abbrev evq (q : Deg) := (evaluation Deg (Type u)).obj q

def stageColimit (n : ℕ) (q : Deg) :=
  isColimitOfPreserves (evq q) (colimit.isColimit (levels G n))

omit [IsFiltered J] in
lemma reps (n : ℕ) (q : Deg) (x : (L G n).obj q) :
    ∃ j y, (incl G n j).app q y = x :=
  Types.jointly_surjective_of_isColimit (stageColimit G n q) x

abbrev baseAt (n : ℕ) (q : Deg) (j : J) :=
  (incl G n j).app q (((G.obj j).level n).pt q)

lemma base_eq (n : ℕ) (q : Deg) (i j : J) : baseAt G n q i = baseAt G n q j := by
  have aux {k l : J} (f : k ⟶ l) : baseAt G n q k = baseAt G n q l := by
    have e := colimit.w (levels G n) f
    unfold baseAt incl
    rw [← e]
    exact congrArg ((incl G n l).app q) ((show Hom _ _ from G.map f).pt n q)
  exact (aux (IsFiltered.leftToMax i j)).trans (aux (IsFiltered.rightToMax i j)).symm

omit [IsFiltered J] in
lemma incl_map {p q : Deg} (f : p ⟶ q) (n : ℕ) (j : J) (x : simplex (G.obj j) n p) :
    (L G n).map f ((incl G n j).app p x) =
      (incl G n j).app q (((G.obj j).level n).obj.map f x) :=
  (ConcreteCategory.congr_hom ((incl G n j).naturality f) x).symm

def basedLevel (n : ℕ) : Based.{u} where
  obj := L G n
  pt q := baseAt G n q (Classical.choice (IsFiltered.nonempty (C := J)))
  nat := by
    intro p q f
    let j := Classical.choice (IsFiltered.nonempty (C := J))
    change (L G n).map f ((incl G n j).app p (((G.obj j).level n).pt p)) =
      (incl G n j).app q (((G.obj j).level n).pt q)
    erw [incl_map G f n j (((G.obj j).level n).pt p), ((G.obj j).level n).nat f]

def actionCocone {q : Deg} {m n : ℕ} (a : PermutationSpec.Arrow q m n) :
    Cocone (levels G m ⋙ evq q) where
  pt := (L G n).obj q
  ι := {
    app := fun j => TypeCat.ofHom fun x => (incl G n j).app q ((G.obj j).act a x)
    naturality := by
      intro i j f
      ext x
      change (incl G n j).app q ((G.obj j).act a (atSimplex (G.map f) m q x)) =
        (incl G n i).app q ((G.obj i).act a x)
      rw [show (G.obj j).act a (atSimplex (G.map f) m q x) =
        atSimplex (G.map f) n q ((G.obj i).act a x) from
          ((show Hom _ _ from G.map f).nat a x).symm]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (colimit.w (levels G n) f) q) _ }

def action {q : Deg} {m n : ℕ} (a : PermutationSpec.Arrow q m n) :
    (L G m).obj q → (L G n).obj q :=
  (stageColimit G m q).desc (actionCocone G a)

omit [IsFiltered J] in
lemma act_incl {q : Deg} {m n : ℕ} (a : PermutationSpec.Arrow q m n)
    (j : J) (x : simplex (G.obj j) m q) :
    action G a ((incl G m j).app q x) = (incl G n j).app q ((G.obj j).act a x) :=
  ConcreteCategory.congr_hom ((stageColimit G m q).fac (actionCocone G a) j) x

def vertex : SimSpec.{u} where
  level := basedLevel G
  act := action G
  nat := by
    intro p q m n f a x
    obtain ⟨j,y,rfl⟩ := reps G m p x
    change (L G n).map f (action G a ((incl G m j).app p y)) =
      action G (pull f a) ((L G m).map f ((incl G m j).app p y))
    erw [act_incl G a j y, incl_map G f n j _, incl_map G f m j y,
      act_incl G (pull f a) j _, (G.obj j).nat]
  zero := by
    intro q m n x
    obtain ⟨j,y,rfl⟩ := reps G m q x
    exact (act_incl G _ j y).trans ((congrArg ((incl G n j).app q)
      ((G.obj j).zero (n := n) y)).trans (base_eq G n q j _))
  base := by
    intro q m n a
    let j := Classical.choice (IsFiltered.nonempty (C := J))
    exact (act_incl G a j _).trans (congrArg ((incl G n j).app q) ((G.obj j).base a))
  ident := by
    intro q n x
    obtain ⟨j,y,rfl⟩ := reps G n q x
    exact (act_incl G _ j y).trans (congrArg ((incl G n j).app q) ((G.obj j).ident y))
  comp := by
    intro q a b c i j k h x
    obtain ⟨l,y,rfl⟩ := reps G a q x
    erw [act_incl G k l y,act_incl G i l y,act_incl G j l _,(G.obj l).comp i j k h]

def cocone : Cocone G where
  pt := vertex G
  ι := {
    app := fun j => (show Hom (G.obj j) (vertex G) from
      ⟨fun n => incl G n j,fun n q => base_eq G n q j _, fun a x => (act_incl G a j x).symm⟩)
    naturality := by
      intro i j f
      apply Hom.ext
      funext n
      exact colimit.w (levels G n) f }

def desc (s : Cocone G) : Hom (vertex G) s.pt where
  app n := colimit.desc (levels G n) ((evaluate n).mapCocone s)
  pt := by
    intro n q
    let j := Classical.choice (IsFiltered.nonempty (C := J))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (colimit.ι_desc ((evaluate n).mapCocone s) j) q) (((G.obj j).level n).pt q)).trans
        ((show Hom _ _ from s.ι.app j).pt n q)
  nat := by
    intro q m n a x
    obtain ⟨j,y,rfl⟩ := reps G m q x
    have fac (r : ℕ) (z : simplex (G.obj j) r q) :
        (colimit.desc (levels G r) ((evaluate r).mapCocone s)).app q
          ((incl G r j).app q z) = atSimplex (s.ι.app j) r q z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (colimit.ι_desc ((evaluate r).mapCocone s) j) q) z
    change (colimit.desc (levels G n) ((evaluate n).mapCocone s)).app q
      (action G a ((incl G m j).app q y)) = _
    erw [act_incl G a j y,fac n _,fac m y]
    exact (show Hom _ _ from s.ι.app j).nat a y

def colim : IsColimit (cocone G) where
  desc s := desc G s
  fac s j := by
    apply Hom.ext
    funext n
    exact colimit.ι_desc ((evaluate n).mapCocone s) j
  uniq s f w := by
    apply Hom.ext
    funext n
    apply (colimit.isColimit (levels G n)).hom_ext
    intro j
    exact (congrArg (fun g => (evaluate n).map g) (w j)).trans
      (colimit.ι_desc ((evaluate n).mapCocone s) j).symm

theorem evaluation_preserves (n : ℕ) : PreservesColimit G (evaluate n) :=
  preservesColimit_of_preserves_colimit_cocone (colim G) (colimit.isColimit (levels G n))

end Pointwise


theorem levelWeakFiltered {J : Type u} [SmallCategory J] [IsFiltered J]
    {G H : J ⥤ SimSpec.{u}} (α : G ⟶ H) (c : Cocone G) (d : Cocone H)
    (hc : IsColimit c) (hd : IsColimit d) (f : c.pt ⟶ d.pt)
    (comm : ∀ i, c.ι.app i ≫ f = α.app i ≫ d.ι.app i)
    (h : ∀ i, levelWeak (α.app i)) : levelWeak f := by
  intro n
  have := Pointwise.evaluation_preserves G n
  have := Pointwise.evaluation_preserves H n
  exact testFiltered α c d hc hd f comm (evaluate n) (fun i => h i n)


namespace Projective
open MorphismProperty
attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

variable {C : Type (u+1)} [Category.{u} C] {J : Type u} [SmallCategory J]
  {I : Type u} {A B : I → C} (s : ∀ i, A i ⟶ B i)

/-- Finite presentability of both ends detects commutativity and
existence of the two sides of a lifting problem at a common stage. -/
theorem rlpFiltered [IsFiltered J] (ha : ∀ i, IsFinitelyPresentable.{u} (A i))
    (hb : ∀ i, IsFinitelyPresentable.{u} (B i))
    {G H : J ⥤ C} (p : G ⟶ H) (c : Cocone G) (d : Cocone H)
    (hc : IsColimit c) (hd : IsColimit d) (f : c.pt ⟶ d.pt)
    (comm : ∀ j, c.ι.app j ≫ f = p.app j ≫ d.ι.app j)
    (hp : ∀ j, (ofHoms s).rlp (p.app j)) : (ofHoms s).rlp f := by
  rintro _ _ _ ⟨i⟩
  constructor
  intro a b sq
  have := ha i
  have := hb i
  obtain ⟨j,x,hx⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc a
  obtain ⟨k,y,hy⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hd b
  have e : (x ≫ p.app j) ≫ d.ι.app j = (s i ≫ y) ≫ d.ι.app k := by
    rw [Category.assoc, ← comm, ← Category.assoc,hx,sq.w,Category.assoc,hy]
  obtain ⟨l,g,h,eq⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hd _ _ e
  have := hp l _ (ofHoms.mk (f := s) i)
  have t : CommSq (x ≫ G.map g) (s i) (p.app l) (y ≫ H.map h) :=
    ⟨by rw [Category.assoc,p.naturality,← Category.assoc,eq,Category.assoc]⟩
  refine ⟨⟨⟨t.lift ≫ c.ι.app l,?_,?_⟩⟩⟩
  · rw [← Category.assoc,t.fac_left,Category.assoc,c.w,hx]
  · rw [Category.assoc,comm,← Category.assoc,t.fac_right,Category.assoc,d.w,hy]

variable [HasColimitsOfSize.{u,u} C]

def generators (J : Type u) [SmallCategory J] : MorphismProperty (J ⥤ C) :=
  ofHoms (fun ji : J × I => (evaluationLeftAdjoint C ji.1).map (s ji.2))

theorem pointwise {G H : J ⥤ C} (p : G ⟶ H) :
    (generators s J).rlp p ↔ ∀ j, (ofHoms s).rlp (p.app j) := by
  constructor
  · rintro hp j _ _ _ ⟨i⟩
    exact ((evaluationAdjunctionRight C j).hasLiftingProperty_iff (s i) p).mp
      (hp _ (.mk (j,i)))
  · rintro hp _ _ _ ⟨⟨j,i⟩⟩
    exact ((evaluationAdjunctionRight C j).hasLiftingProperty_iff (s i) p).mpr
      (hp j _ (.mk i))

theorem small (J : Type u) [SmallCategory J]
    (ha : ∀ i, IsFinitelyPresentable.{u} (A i)) :
    HasSmallObjectArgument.{u} (generators s J) := by
  refine ⟨⟨Cardinal.aleph0.{u}, inferInstance, inferInstance, {
    isSmall := by unfold generators; exact isSmall_ofHoms _
    preservesColimit := ?_ }⟩⟩
  rintro _ _ _ _ _ ⟨⟨j,i⟩⟩ f hf
  have := ha i
  have : ((evaluation J C).obj j).IsFinitelyAccessible.{u} :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr
      ⟨fun _ _ _ => inferInstance⟩
  have : IsFinitelyPresentable.{u} ((evaluationLeftAdjoint C j).obj (A i)) :=
    (evaluationAdjunctionRight C j).isCardinalPresentable_leftAdjoint_obj _ _
  infer_instance

theorem llpColimit {G H : J ⥤ C} {p : G ⟶ H}
    (hp : (generators s J).rlp.llp p) : (ofHoms s).rlp.llp (colim.map p) := by
  intro X Y f hf
  exact (colimConstAdj.hasLiftingProperty_iff p f).mpr
    (hp _ ((pointwise s _).mpr (fun _ => hf)))

omit [HasColimitsOfSize.{u,u} C] in
lemma thinProducts [HasTerminal C] (K : Type u) [Subsingleton K] :
    HasProductsOfShape K C := by
  constructor
  intro F
  cases isEmpty_or_nonempty K with
  | inl h =>
    let c : Cone F := { pt := ⊤_ C
                        π := Discrete.natTrans fun i => isEmptyElim i.as }
    exact HasLimit.mk ⟨c, (isLimitEquivIsTerminalOfIsEmpty C c).symm terminalIsTerminal⟩
  | inr h =>
    obtain ⟨k⟩ := h
    have t : IsInitial (Discrete.mk k) := IsInitial.ofUniqueHom
      (fun j => eqToHom (Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
    exact HasLimit.mk ⟨_,limitOfDiagramInitial t F⟩

theorem llpApp [HasTerminal C] [Quiver.IsThin J] {G H : J ⥤ C} {p : G ⟶ H}
    (hp : (generators s J).rlp.llp p) (j : J) : (ofHoms s).rlp.llp (p.app j) := by
  have : ∀ i j : J, HasProductsOfShape (i ⟶ j) C := fun i j => thinProducts _
  intro X Y g hg
  apply ((evaluationAdjunctionLeft C j).hasLiftingProperty_iff p g).mpr
  apply hp
  rw [pointwise]
  intro k D E i hi
  have : ∀ _ : k ⟶ j, HasLiftingProperty i g := fun _ => hg i hi
  exact inferInstanceAs (HasLiftingProperty i (Limits.Pi.map (fun _ : k ⟶ j => g)))

end Projective

open scoped Simplicial
open MorphismProperty

attribute [local instance] Cardinal.fact_isRegular_aleph0
theorem freeFinite {F : ℕ → SSet.{u} ⥤ SimSpec.{u}} (a : ∀ m, F m ⊣ evaluate m)
    (m : ℕ) (K : SSet.{u}) [K.Finite] : IsFinitelyPresentable.{u} ((F m).obj K) := by
  have : (evaluate m).IsFinitelyAccessible.{u} :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr
      ⟨fun _ _ _ => ⟨fun {G} => Pointwise.evaluation_preserves G m⟩⟩
  exact (a m).isCardinalPresentable_leftAdjoint_obj _ _

section Diagrams
variable {J : Type u} [SmallCategory J] [IsFiltered J] [Quiver.IsThin J]
  [HasColimitsOfSize.{u,u} SimSpec.{u}]

/-- Projective replacement of a whole diagram. Both the stages and the
ordinary colimit are cofibrant, regardless of the transition maps. -/
theorem cofibrantDiagram (F : ℕ → SSet.{u} ⥤ SimSpec.{u})
    (a : ∀ m, F m ⊣ evaluate m)
    (hr : (PermutationUnitSpec.boundaries F).rlp = PermutationSpec.trivial)
    (G : J ⥤ SimSpec.{u}) :
    ∃ (Q : J ⥤ SimSpec.{u}) (q : Q ⟶ G), (∀ j, cofibrant (Q.obj j)) ∧
      cofibrant (colimit Q) ∧ (∀ j, PermutationSpec.trivial (q.app j)) ∧
      ∀ {D E : J ⥤ SimSpec.{u}} (p : D ⟶ E), (∀ j, PermutationSpec.trivial (p.app j)) →
        ∀ b : Q ⟶ E, ∃ l : Q ⟶ D, l ≫ p = b := by
  have : HasTerminal SimSpec.{u} := terminalOne.hasTerminal
  let s := fun i : ULift.{u} (ℕ × ℕ) => (F i.down.1).map ∂Δ[i.down.2].ι
  have : HasSmallObjectArgument.{u} (Projective.generators s J) :=
    Projective.small s J (fun i : ULift.{u} (ℕ × ℕ) => freeFinite a i.down.1 (∂Δ[i.down.2] : SSet.{u}))
  let W := (Projective.generators s J).rlp
  let t := factorizationData W.llp W (initial.to G)
  have eq : (ofHoms s).rlp = PermutationSpec.trivial := by
    rw [← hr]
    have e : ofHoms s = PermutationUnitSpec.boundaries F := by
      apply le_antisymm
      · rintro _ _ _ ⟨i⟩; exact ofHoms.mk (i := i.down) (f := fun i : ℕ × ℕ => (F i.1).map ∂Δ[i.2].ι)
      · rintro _ _ _ ⟨i⟩; exact ofHoms.mk (f := s) (ULift.up i)
    rw [e]
  refine ⟨t.Z,t.p,?_,?_,?_,?_⟩
  · intro j
    apply cofibrantOfInitial (f := t.i.app j)
      (IsInitial.isInitialObj ((evaluation J SimSpec).obj j) _ initialIsInitial)
    rw [← eq]
    exact Projective.llpApp s t.hi j
  · apply cofibrantOfInitial (f := colim.map t.i)
      (IsInitial.isInitialObj colim _ initialIsInitial)
    rw [← eq]
    exact Projective.llpColimit s t.hi
  · rw [← eq]
    exact (Projective.pointwise s _).mp t.hp
  · intro D E p hp b
    rw [← eq] at hp
    have := t.hi p ((Projective.pointwise s p).mpr hp)
    have sq : CommSq (initial.to D) t.i p b := ⟨initialIsInitial.hom_ext _ _⟩
    exact ⟨sq.lift,sq.fac_right⟩

omit [HasColimitsOfSize.{u,u} SimSpec.{u}] in
lemma stableOfLevel {X Y : SimSpec.{u}} {f : X ⟶ Y} (h : levelWeak f) : stable f := by
  have : IsIso (levelWeak.Q.map f) := levelWeak.Q_inverts f h
  intro Z _
  exact ⟨fun _ _ e => (cancel_epi (levelWeak.Q.map f)).mp e, fun a =>
    ⟨inv (levelWeak.Q.map f) ≫ a, by simp⟩⟩

open PermutationRestriction (stableSquare stableOmega)

/-- A projective small object argument lifts a map of cofibrant diagrams
to a map between omega spectra. Only the left maps of the factorization
are needed at the colimit. -/
theorem stableColimitCofibrant
    {I : Type u} {A B : I → SimSpec.{u}} (s : ∀ i, A i ⟶ B i)
    (ha : ∀ i, IsFinitelyPresentable.{u} (A i))
    (fib : ∀ X, (ofHoms s).rlp (forgetPoint X) → omega X)
    (acyc : ∀ {X Y : SimSpec.{u}} (i : X ⟶ Y), cofibrant X →
      (ofHoms s).rlp.llp i → stable i)
    {G H : J ⥤ SimSpec.{u}} (α : G ⟶ H)
    (hg : ∀ j, cofibrant (G.obj j)) (hg' : cofibrant (colimit G))
    (hh : ∀ j, cofibrant (H.obj j)) (hh' : cofibrant (colimit H))
    (h : ∀ j, stable (α.app j)) : stable (colim.map α) := by
  have : HasTerminal SimSpec.{u} := terminalOne.hasTerminal
  have : HasSmallObjectArgument.{u} (Projective.generators s J) := Projective.small s J ha
  let W := (Projective.generators s J).rlp
  let z (D : J ⥤ SimSpec.{u}) : D ⟶ (Functor.const J).obj one :=
    { app := fun j => forgetPoint (D.obj j)
      naturality := by intros; exact terminalOne.hom_ext _ _ }
  let t := factorizationData W.llp W (z G)
  let u := factorizationData W.llp W (z H)
  have := t.hi u.p u.hp
  have sq : CommSq (α ≫ u.i) t.i u.p t.p := by
    constructor
    apply NatTrans.ext; funext j
    exact terminalOne.hom_ext _ _
  let β := sq.lift
  have e : α ≫ u.i = t.i ≫ β := sq.fac_left.symm
  have hw (j : J) : levelWeak (β.app j) := by
    have ot : omega (t.Z.obj j) := fib _ (by
      rw [terminalOne.hom_ext (forgetPoint _) (t.p.app j)]
      exact (Projective.pointwise s _).mp t.hp j)
    have ou : omega (u.Z.obj j) := fib _ (by
      rw [terminalOne.hom_ext (forgetPoint _) (u.p.app j)]
      exact (Projective.pointwise s _).mp u.hp j)
    apply (stableOmega _ ot ou).mp
    exact (stableSquare (f := α.app j) (g := β.app j) (NatTrans.congr_app e j)
      (acyc _ (hg j) (Projective.llpApp s t.hi j))
      (acyc _ (hh j) (Projective.llpApp s u.hi j))).mp (h j)
  have ec : colim.map α ≫ colim.map u.i = colim.map t.i ≫ colim.map β := by
    rw [← colim.map_comp,← colim.map_comp,e]
  apply (stableSquare ec (acyc _ hg' (Projective.llpColimit s t.hi))
    (acyc _ hh' (Projective.llpColimit s u.hi))).mpr
  exact stableOfLevel (levelWeakFiltered β _ _ (colimit.isColimit t.Z) (colimit.isColimit u.Z)
    (colim.map β) (fun j => colimit.ι_map β j) hw)

theorem stableColimit
    (F : ℕ → SSet.{u} ⥤ SimSpec.{u}) (a : ∀ m, F m ⊣ evaluate m)
    (hr : (PermutationUnitSpec.boundaries F).rlp = PermutationSpec.trivial)
    {I : Type u} {A B : I → SimSpec.{u}} (s : ∀ i, A i ⟶ B i)
    (ha : ∀ i, IsFinitelyPresentable.{u} (A i))
    (fib : ∀ X, (ofHoms s).rlp (forgetPoint X) → omega X)
    (acyc : ∀ {X Y : SimSpec.{u}} (i : X ⟶ Y), cofibrant X →
      (ofHoms s).rlp.llp i → stable i)
    {G H : J ⥤ SimSpec.{u}} (α : G ⟶ H) (h : ∀ j, stable (α.app j)) :
    stable (colim.map α) := by
  obtain ⟨Q,q,hQ,hQc,tq,lift⟩ := cofibrantDiagram F a hr G
  obtain ⟨R,r,hR,hRc,tr,_⟩ := cofibrantDiagram F a hr H
  obtain ⟨β,e⟩ := lift r tr (q ≫ α)
  have hb (j) : stable (β.app j) :=
    (stableSquare (f := β.app j) (g := α.app j) (NatTrans.congr_app e j)
      (stableOfLevel (trivialLevel (tq j))) (stableOfLevel (trivialLevel (tr j)))).mpr (h j)
  have ec : colim.map β ≫ colim.map r = colim.map q ≫ colim.map α := by
    rw [← colim.map_comp,← colim.map_comp,e]
  have aux {D E : J ⥤ SimSpec.{u}} (p : D ⟶ E)
      (t : ∀ j, PermutationSpec.trivial (p.app j)) : stable (colim.map p) :=
    stableOfLevel (levelWeakFiltered p _ _ (colimit.isColimit D) (colimit.isColimit E)
      (colim.map p) (fun j => colimit.ι_map p j) (fun j => trivialLevel (t j)))
  exact (stableSquare ec (aux q tq) (aux r tr)).mp
    (stableColimitCofibrant s ha fib acyc β hQ hQc hR hRc hb)
end Diagrams

/-- Reduction of the full union step to identifying a family of stable
generators. The reduction uses only finite presentability of the sources. -/
theorem unionOfGenerators
    {I : Type u} {A B : I → SimSpec.{u}} (s : ∀ i, A i ⟶ B i)
    (ha : ∀ i, IsFinitelyPresentable.{u} (A i))
    (fib : ∀ X, (ofHoms s).rlp (forgetPoint X) → omega X)
    (acyc : ∀ {X Y : SimSpec.{u}} (i : X ⟶ Y), cofibrant X →
      (ofHoms s).rlp.llp i → stable i) : PermutationUnionUnitSpec.unionUnit.{u} := by
  intro P adj kan _ F a hc _ hr J _ _ _ G c h _ hf hu
  let H := G ⋙ P ⋙ U
  let d : Cocone H := (P ⋙ U).mapCocone c
  have hd : IsColimit d := unitTargetColimit adj kan c h hf
  let α : G ⟶ H := Functor.whiskerLeft G adj.unit
  let e := (colimit.isColimit G).coconePointUniqueUpToIso h
  let l := (colimit.isColimit H).coconePointUniqueUpToIso hd
  have eq : colim.map α ≫ l.hom = e.hom ≫ adj.unit.app c.pt := by
    apply colimit.hom_ext
    intro j
    rw [← Category.assoc,colimit.ι_map,Category.assoc,
      show colimit.ι H j ≫ l.hom = d.ι.app j from
        (colimit.isColimit H).comp_coconePointUniqueUpToIso_hom hd j,
      ← Category.assoc,show colimit.ι G j ≫ e.hom = c.ι.app j from
        (colimit.isColimit G).comp_coconePointUniqueUpToIso_hom h j]
    exact (adj.unit.naturality (c.ι.app j)).symm
  have isoStable {X Y : SimSpec.{u}} (i : X ≅ Y) : stable i.hom := by
    intro Z _
    exact ⟨fun _ _ u => (cancel_epi (levelWeak.Q.map i.hom)).mp u,fun b =>
      ⟨levelWeak.Q.map i.inv ≫ b,by simp⟩⟩
  exact (PermutationRestriction.stableSquare eq (isoStable e) (isoStable l)).mp
    (stableColimit F a hr s ha fib acyc α hu)

end IndexGeometry.TOP05.PermutationUnit.Unions

namespace IndexGeometry.TOP05.PermutationUnit
open Unions
universe u

/-- The unit is stable on a well-ordered union of cofibrations if it is
stable at each stage. The free evaluation adjunctions supply the finite
tests used in the projective factorizations of the diagrams. -/
theorem unionUnit : PermutationUnionUnitSpec.unionUnit.{u} := by
  intro P adj kan hp F a hc hs hr
  obtain ⟨I, A, B, s, ha, eq, sub⟩ := finiteTests F a (freeFinite a)
  have fib : ∀ X, (MorphismProperty.ofHoms s).rlp (forgetPoint X) → PermutationSpec.omega X := by
    rw [eq]
    exact testOmega
  exact unionOfGenerators s ha fib (testAcyclic F hr _ sub eq) P adj kan hp F a hc hs hr

end IndexGeometry.TOP05.PermutationUnit
