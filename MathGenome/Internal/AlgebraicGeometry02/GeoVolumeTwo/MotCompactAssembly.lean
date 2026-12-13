import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactAssembly
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMapping

/-!
# Colimits assembled from finite subcomplexes

For a diagram on K, let P be the finite subcomplexes and W the incidence
subcomplex of the product of the nerve of P with K. Write π and ρ for
the projections from W to K and to the nerve.

* System.coherent constructs a section of the family of cocone categories
  by filling one simplex at a time. Its vertices are prescribed.
* Cover.cofinal shows that pulling back along π induces a weak equivalence
  of spaces of transformations into any constant diagram.
* Assembly.optimal gives a diagram r and a transformation from π followed
  by f to ρ followed by r. Assembly.leftInitial proves the universal
  property of this left Kan extension using relative boundary fillers.
* Compose.composeRep combines these comparisons by filling a 3-horn.
  This keeps the original colimit apex as the actual vertex of the result.

This uses the finite-subset argument of paper.tex, lines 7550–7554 and
7644–7652. Compare HTT 4.2.3.8–11 for the mixed simplicial set method.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotCompactAssembly
open Mot Mot.MappingCore MotMappingCore Pointwise SSet

variable {P : Type u} [Preorder P] {J C : SSet.{u}}

structure System (P : Type u) [Preorder P] where
  F : P → SSet.{u}
  res : ∀ {i j : P}, i ≤ j → (F j ⟶ F i)
  unit : ∀ i, res (le_refl i) = 𝟙 _
  comp : ∀ {i j k : P} (a : i ≤ j) (b : j ≤ k), res b ≫ res a = res (a.trans b)

namespace System
variable (D : System P)
abbrev atFirst {m n} (x : (nerve P).obj m) (f : m ⟶ n) : P :=
  ((nerve P).map f x).obj 0

lemma grows {m n l} (x : (nerve P).obj m) (f : m ⟶ n) (g : n ⟶ l) :
    atFirst x f ≤ atFirst x (f ≫ g) :=
  leOfHom (((nerve P).map f x).map (homOfLE (Fin.zero_le (g.unop.toOrderHom 0))))

/-- Over a chain, record the simplex on every face and every piece below
the first vertex of that face. This also encodes the degeneracy conditions. -/
structure Node (d : ∀ i, Vertex (D.F i)) (m : SimplexCategoryᵒᵖ) where
  x : (nerve P).obj m
  val : ∀ {n} (f : m ⟶ n) i, i ≤ atFirst x f → (D.F i).obj n
  compat : ∀ {n} (f : m ⟶ n) i j (h : i ≤ j) (k : j ≤ atFirst x f),
    (D.res h).app _ (val f j k) = val f i (h.trans k)
  nat : ∀ {n l} (f : m ⟶ n) (g : n ⟶ l) i (h : i ≤ atFirst x f),
    (D.F i).map g (val f i h) = val (f ≫ g) i (h.trans (grows x f g))
  vert : ∀ f : m ⟶ Opposite.op ⦋0⦌, val f _ le_rfl = d (atFirst x f)

variable (d : ∀ i, Vertex (D.F i))

lemma node_ext {m} (a c : D.Node d m) (e : a.x = c.x)
    (h : ∀ {n} (f : m ⟶ n) i (l : i ≤ atFirst a.x f),
      a.val f i l = c.val f i (by rw [← e]; exact l)) : a = c := by
  cases a; cases c; dsimp at e; subst_vars
  congr 1
  exact funext fun _ => funext fun f => funext fun i => funext (h f i)

def total : SSet.{u} where
  obj := D.Node d
  map {m n} f := ↾fun a => {
    x := (nerve P).map f a.x
    val := fun g i h => a.val (f ≫ g) i h
    compat := fun g => a.compat (f ≫ g)
    nat := fun g => a.nat (f ≫ g)
    vert := fun g => a.vert (f ≫ g) }
  map_id := by
    intro m
    ext a
    refine node_ext D d _ _ rfl ?_
    intro n f i l
    change a.val (𝟙 m ≫ f) i _ = a.val f i _
    generalize_proofs h
    simp only [Category.id_comp]
  map_comp := by
    intro m n k f g
    ext a
    exact node_ext D d _ _ rfl fun _ _ _ => rfl

def proj : D.total d ⟶ nerve P where
  app _ := ↾fun a => a.x
  naturality _ _ _ := rfl

variable {D d}
abbrev low (b : J ⟶ nerve P) {m} (z : J.obj m) := (b.app _ z).obj 0
lemma inc (b : J ⟶ nerve P) {m n} (z : J.obj m) (f : m ⟶ n) :
    low b z ≤ low b (J.map f z) := by
  unfold low
  rw [NatTrans.naturality_apply]
  exact grows (b.app _ z) (𝟙 _) f

abbrev here {m} (a : D.Node d m) (i : P) (h : i ≤ a.x.obj 0) := a.val (𝟙 _) i h

lemma here_nat {m n} (a : D.Node d m) (f : m ⟶ n) (i : P) (h : i ≤ a.x.obj 0) :
    (D.F i).map f (here a i h) =
      here ((D.total d).map f a) i (h.trans (grows a.x (𝟙 _) f)) := by
  unfold here
  refine (a.nat (𝟙 _) f i h).trans ?_
  change a.val (𝟙 m ≫ f) i _ = a.val (f ≫ 𝟙 n) i _
  simp only [Category.id_comp,Category.comp_id]

lemma here_vert (a : D.Node d (Opposite.op ⦋0⦌)) :
    here a _ le_rfl = d (a.x.obj 0) := a.vert (𝟙 _)

lemma build (b : J ⟶ nerve P)
    (v : ∀ {m} (z : J.obj m) i, i ≤ low b z → (D.F i).obj m)
    (c : ∀ {m} (z : J.obj m) i j (h : i ≤ j) (k : j ≤ low b z),
      (D.res h).app _ (v z j k) = v z i (h.trans k))
    (r : ∀ {m n} (z : J.obj m) (f : m ⟶ n) i (h : i ≤ low b z),
      (D.F i).map f (v z i h) = v (J.map f z) i (h.trans (inc b z f)))
    (t : ∀ z : Vertex J, v z _ le_rfl = d (low b z)) :
    ∃ a : J ⟶ D.total d, a ≫ D.proj d = b ∧
      ∀ {m} (z : J.obj m) {n} (f : m ⟶ n) i (h : i ≤ low b (J.map f z)),
      ∃ k, (a.app _ z).val f i k = v (J.map f z) i h := by
  have e {m n} (z : J.obj m) (f : m ⟶ n) : low b (J.map f z) = atFirst (b.app _ z) f := by
    unfold low; rw [NatTrans.naturality_apply]
  let a (m) (z : J.obj m) : D.Node d m := {
    x := b.app _ z
    val := fun f i h => v (J.map f z) i (by rw [e]; exact h)
    compat := fun f i j h k => c _ _ _ h _
    nat := by
      intro n l f g i h
      rw [r]
      simp only [Functor.map_comp_apply]
    vert := by
      intro f
      have aux (i : P) (eq : low b (J.map f z) = i) (h : i ≤ low b (J.map f z)) : v (J.map f z) i h = d i := by subst i; exact t _
      exact aux _ (e z f) _ }
  let p : J ⟶ D.total d := {
    app := fun m => ↾(a m)
    naturality := by
      intro m n f
      apply ConcreteCategory.hom_ext; intro z
      refine node_ext D d _ _ (by exact NatTrans.naturality_apply b f z) ?_
      intro l g i h
      change v (J.map g (J.map f z)) i _ = v (J.map (f ≫ g) z) i _
      simp only [Functor.map_comp_apply] }
  exact ⟨p,rfl,fun {_} z {_} f i h => ⟨by change i ≤ atFirst (b.app _ z) f; rwa [← e],rfl⟩⟩

open Mot.MappingUniversal MotMappingPointwise Border Comparison
open CategoryTheory.Limits

lemma fill [C.Quasicategory] {n : ℕ} (a : (∂Δ[n+1] : SSet) ⟶ C)
    (h : ∀ y, Contractible (mappingSpace (a.app _ (point 0)) y)) :
    ∃ g : Δ[n+1] ⟶ C, ∂Δ[n+1].ι ≫ g = a := by
  have : (𝟙_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) isTerminalTensorUnit).mpr ⟨innerFibrations.id_mem _⟩
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  have loc : ∀ y, Local (toUnit C) (a.app _ (point 0)) y := by
    intro y T U e b s t _ _ _
    let M := mappingSpace (a.app _ (point 0)) y
    have tr : Mot.Kan.Trivial (toUnit M) := by
      apply (MotKan.boundary _).mp
      intro k
      constructor
      intro v w sq
      obtain ⟨r,hr⟩ := h y k v
      exact ⟨⟨r,hr,isTerminalTensorUnit.hom_ext _ _⟩⟩
    have : HasLiftingProperty U.ι (toUnit M) := tr _ (by exact inferInstanceAs (Mono U.ι))
    have sq : CommSq (restrictTo e s t) U.ι (toUnit M) (toUnit T) :=
      ⟨isTerminalTensorUnit.hom_ext _ _⟩
    refine ⟨_,(mem sq.lift).1,(mem sq.lift).2,by rw [← Category.assoc,sq.fac_left]; rfl,?_⟩
    apply uncurry_injective
    exact isTerminalTensorUnit.hom_ext _ _
  obtain ⟨g,r,_⟩ := boundaryLift n (toUnit C) a (toUnit _) (isTerminalTensorUnit.hom_ext _ _) (loc _)
  exact ⟨g,r⟩

variable {b : J ⟶ nerve P} {U : J.Subcomplex} {a : (U : SSet) ⟶ D.total d}
lemma over (w : a ≫ D.proj d = U.ι ≫ b) {m} (z : (U : SSet).obj m) :
    (a.app _ z).x = b.app _ z.val :=
  by have q := ConcreteCategory.congr_hom (NatTrans.congr_app w m) z; exact q

def readAt (w : a ≫ D.proj d = U.ι ≫ b) {m} (z : (U : SSet).obj m) (i : P)
    (h : i ≤ low b z.val) := here (a.app _ z) i (by rw [over w]; exact h)

lemma readNat (w : a ≫ D.proj d = U.ι ≫ b) {m n} (z : (U : SSet).obj m) (f : m ⟶ n)
    (i : P) (h : i ≤ low b z.val) :
    (D.F i).map f (readAt w z i h) =
      readAt w ((U : SSet).map f z) i (h.trans (inc b z.val f)) := by
  unfold readAt
  refine (here_nat _ _ _ _).trans ?_
  simp only [NatTrans.naturality_apply]

lemma readVert (w : a ≫ D.proj d = U.ι ≫ b) (z : Vertex (U : SSet)) :
    readAt w z _ le_rfl = d (low b z.val) := by
  have h : low b z.val = (a.app _ z).x.obj 0 := by rw [over w]
  suffices ∀ i (e : i = (a.app _ z).x.obj 0) (k : i ≤ (a.app _ z).x.obj 0), here (a.app _ z) i k = d i from this _ h _
  rintro _ rfl k; exact here_vert _

lemma patch (w : a ≫ D.proj d = U.ι ≫ b) (i : P)
    (hi : ∀ {m} (z : J.obj m), i ≤ low b z)
    (out : ∀ {m} (z : J.obj m), z ∉ U.obj m → low b z = i)
    (g : J ⟶ D.F i)
    (hg : ∀ {m} (z : (U : SSet).obj m), g.app _ z.val = readAt w z i (hi _))
    (hv : ∀ z : Vertex J, z ∉ U.obj _ → g.app _ z = d i) :
    ∃ p : J ⟶ D.total d, U.ι ≫ p = a ∧ p ≫ D.proj d = b := by
  classical
  let v {m} (z : J.obj m) (j : P) (h : j ≤ low b z) :=
    if hz : z ∈ U.obj m then readAt w ⟨z,hz⟩ j h
    else (D.res (h.trans (out z hz).le)).app _ (g.app _ z)
  have old {m} (z : (U : SSet).obj m) j (h : j ≤ low b z.val) :
      v z.val j h = readAt w z j h := dite_eq_left z.property
  have new {m} (z : J.obj m) j (h : j ≤ i) :
      v z j (h.trans (hi z)) = (D.res h).app _ (g.app _ z) := by
    by_cases hz : z ∈ U.obj m
    · rw [old (⟨z,hz⟩ : (U : SSet).obj m),hg (⟨z,hz⟩ : (U : SSet).obj m)]
      exact ((a.app _ ⟨z,hz⟩).compat (𝟙 _) j i h _).symm
    · exact dite_eq_right hz
  have c {m} (z : J.obj m) j k (h : j ≤ k) (l : k ≤ low b z) :
      (D.res h).app _ (v z k l) = v z j (h.trans l) := by
    by_cases hz : z ∈ U.obj m
    · simp only [v,dite_eq_left hz]
      exact (a.app _ ⟨z,hz⟩).compat (𝟙 _) j k h _
    · simp only [v,dite_eq_right hz]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (D.comp h (l.trans (out z hz).le)) _) _
  have r {m n} (z : J.obj m) (f : m ⟶ n) j (h : j ≤ low b z) :
      (D.F j).map f (v z j h) = v (J.map f z) j (h.trans (inc b z f)) := by
    by_cases hz : z ∈ U.obj m
    · have hz2 : J.map f z ∈ U.obj n := U.map f hz
      simp only [v,dite_eq_left hz,dite_eq_left hz2]
      exact readNat w ⟨z,hz⟩ f j h
    · have l := h.trans (out z hz).le
      rw [new z j l,new _ j l, NatTrans.naturality_apply]
      rw [NatTrans.naturality_apply]
  have t (z : Vertex J) : v z _ le_rfl = d (low b z) := by
    by_cases hz : z ∈ U.obj _
    · exact (old ⟨z,hz⟩ _ le_rfl).trans (readVert w _)
    · suffices ∀ j (l : j = i) (h : j ≤ low b z), v z j h = d j from this _ (out z hz) _
      rintro _ rfl h
      rw [new z _ le_rfl,D.unit,hv z hz]
      rfl
  obtain ⟨p,hp,e⟩ := build (D := D) (d := d) b v c r t
  refine ⟨p,?_,hp⟩
  apply NatTrans.ext; funext m
  apply ConcreteCategory.hom_ext; intro z
  have eq : (p.app _ z.val).x = (a.app _ z).x :=
    by have q := ConcreteCategory.congr_hom (NatTrans.congr_app hp m) z.val; exact q.trans (over w z).symm
  refine node_ext D d _ _ eq ?_
  intro n f j l
  have k : j ≤ low b (J.map f z.val) := by
    unfold low
    rw [NatTrans.naturality_apply,← over w z,← eq]
    exact l
  obtain ⟨_,he⟩ := e z.val f j k
  refine he.trans ((old ((U : SSet).map f z) j k).trans ?_)
  unfold readAt here
  simp only [NatTrans.naturality_apply]
  change (a.app _ z).val (f ≫ 𝟙 _) j _ = (a.app _ z).val f j _
  simp only [Category.comp_id]

/-- Choose the interior over the first piece. The boundary may already
carry data on larger pieces, which patch preserves. -/
theorem coherent (D : System P) (d : ∀ i, Vertex (D.F i))
    [∀ i, (D.F i).Quasicategory]
    (hd : ∀ i y, Contractible (mappingSpace (d i) y)) :
    ∃ p : nerve P ⟶ D.total d, p ≫ D.proj d = 𝟙 _ := by
  apply skeletalLift
  intro n x a w
  rw [Category.comp_id] at w ⊢
  let b := SSet.yonedaEquiv.symm x.val
  let i := x.val.obj 0
  have hi {m} (z : (Δ[n] : SSet).obj m) : i ≤ low b z :=
    leOfHom (x.val.map (homOfLE (Fin.zero_le (stdSimplex.asOrderHom z 0))))
  have out {m} (z : (Δ[n] : SSet).obj m) (hz : z ∉ (∂Δ[n]).obj m) : low b z = i := by
    have hs : Function.Surjective (stdSimplex.asOrderHom z) := not_not.mp hz
    obtain ⟨j,hj⟩ := hs 0
    exact congrArg x.val.obj (le_antisymm (((stdSimplex.asOrderHom z).monotone
      (Fin.zero_le j)).trans hj.le) (Fin.zero_le _))
  let r : (∂Δ[n] : SSet) ⟶ D.F i := {
    app := fun m => ↾fun z => readAt w z i (hi z.val)
    naturality := by
      intro m l f
      apply ConcreteCategory.hom_ext; intro z
      exact (readNat w z f i (hi z.val)).symm }
  cases n with
  | zero =>
    refine patch w i hi out (SSet.const (d i)) ?_ (fun z _ => by
      exact constVertex _ _)
    intro m z
    obtain ⟨z,h⟩ := z
    rw [boundary_zero] at h
    contradiction
  | succ n =>
    have eq : r.app _ (point 0) = d i := readVert w (point 0)
    obtain ⟨g,hg⟩ := fill r (by rw [eq]; exact hd i)
    refine patch w i hi out g ?_ ?_
    · intro m z
      have q := ConcreteCategory.congr_hom (NatTrans.congr_app hg m) z
      exact q
    · intro z hz
      rw [boundary_obj_eq_univ 0 (n+1) (by omega)] at hz
      exact (hz trivial).elim

end System

open Mot.MappingUniversal MotMappingPointwise Comparison
variable {K : SSet.{u}} (A : P → K.Subcomplex) (hA : Monotone A) (f : K ⟶ C)
include hA in
def restrictPiece {i j : P} (h : i ≤ j) :
    cocones ((A j).ι ≫ f) ⟶ cocones ((A i).ι ≫ f) :=
  let a := Subcomplex.homOfLE (hA h)
  mapPaths (𝟙 C) ((pre a).app C)
    (by rw [Category.id_comp,fixedDiagram,fixedDiagram,Category.assoc,name,name,curry_pre_app]; rfl)
    (by rw [Category.id_comp,diagonal,diagonal,curry_pre_app]; rfl)

def pieces (hA : Monotone A) : System P where
  F i := cocones ((A i).ι ≫ f)
  res h := restrictPiece A hA f h
  unit i := by
    apply over_ext
    · rfl
    · let p := leg (fixedDiagram ((A i).ι ≫ f)) (diagonal (A i : SSet) C)
      change p ≫ act ((pre (𝟙 (A i : SSet))).app C) = 𝟙 _ ≫ p
      rw [pre_id,act,NatTrans.id_app,CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]
  comp := by
    intro i j k h l
    apply over_ext
    · rfl
    · let p := leg (fixedDiagram ((A k).ι ≫ f)) (diagonal (A k : SSet) C)
      let a := Subcomplex.homOfLE (hA h)
      let b := Subcomplex.homOfLE (hA l)
      change (p ≫ act ((pre b).app C)) ≫ act ((pre a).app C) =
        p ≫ act ((pre (a ≫ b)).app C)
      rw [Category.assoc,act,act,← Functor.map_comp,← NatTrans.comp_app,← pre_map]

def tips (d : ∀ i, Vertex (cocones ((A i).ι ≫ f))) :
    ((pieces A f hA).total d) ⟶ C where
  app _ := ↾fun z => (System.here z _ le_rfl).val.1
  naturality := by
    intro m n g
    apply ConcreteCategory.hom_ext; intro z
    let D := pieces A f hA
    let w := (D.total d).map g z
    let i := z.x.obj 0
    let j := w.x.obj 0
    have h : i ≤ j := System.grows z.x (𝟙 _) g
    have q := (System.here_nat z g i le_rfl).trans (w.compat (𝟙 _) i j h le_rfl).symm
    exact (congrArg (fun t : (cocones ((A i).ι ≫ f)).obj n => t.val.1) q).symm

abbrev FinitePieces (K : SSet.{u}) := { A : K.Subcomplex // SSet.Finite A }

/-- Pairs of a simplex of K and a chain whose first piece contains it. -/
def incidence (hA : Monotone A) : (K ⊗ nerve P).Subcomplex where
  obj m := { z | z.1 ∈ (A (z.2.obj 0)).obj m }
  map {m n} g := by
    intro z hz
    exact hA (System.grows z.2 (𝟙 _) g) n ((A (z.2.obj 0)).map g hz)

open MotMappingPointwise.Border
def evaluateLeg (f : J ⟶ C) : J ⊗ cocones f ⟶ Arr C :=
  Border.swap (leg (fixedDiagram f) (diagonal J C))

lemma evaluateLeg_src (f : J ⟶ C) :
    evaluateLeg f ≫ src C = fst _ _ ≫ f := by
  have h := (endsOf (𝟙 (paths (fixedDiagram f) (diagonal J C)))).1
  simp only [Category.id_comp] at h
  refine (swapEnd (leg (fixedDiagram f) (diagonal J C)) 0).trans ?_
  unfold src at h
  rw [h]
  unfold fixedDiagram Mot.name
  rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry]
  rfl

lemma evaluateLeg_tgt (f : J ⟶ C) :
    evaluateLeg f ≫ tgt C = snd _ _ ≫ base (fixedDiagram f) (diagonal J C) := by
  have h := (endsOf (𝟙 (paths (fixedDiagram f) (diagonal J C)))).2
  simp only [Category.id_comp] at h
  refine (swapEnd (leg (fixedDiagram f) (diagonal J C)) 1).trans ?_
  unfold tgt at h
  rw [h,diagonal,uncurry_natural_left,uncurry_curry]
  rfl

include hA in
lemma evaluateRes {i j : P} (h : i ≤ j) :
    ((A i : SSet) ◁ restrictPiece A hA f h) ≫ evaluateLeg ((A i).ι ≫ f) =
    (Subcomplex.homOfLE (hA h) ▷ _) ≫ evaluateLeg ((A j).ι ≫ f) := by
  unfold evaluateLeg
  exact (swapLeft (leg (fixedDiagram ((A i).ι ≫ f)) (diagonal (A i : SSet) C)) (restrictPiece A hA f h)).symm.trans (swapPre (leg (fixedDiagram ((A j).ι ≫ f)) (diagonal (A j : SSet) C)) (Subcomplex.homOfLE (hA h)))

variable (d : ∀ i, Vertex (cocones ((A i).ι ≫ f)))
  (s : nerve P ⟶ (pieces A f hA).total d) (hs : s ≫ (pieces A f hA).proj d = 𝟙 _)

include hs in
lemma starts {m} (z : (nerve P).obj m) : (s.app _ z).x = z := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app hs m) z
  exact e

def legAt (hs : s ≫ (pieces A f hA).proj d = 𝟙 _) {m} (z : (nerve P).obj m)
    (i : P) (h : i ≤ z.obj 0) : (cocones ((A i).ι ≫ f)).obj m :=
  System.here (s.app _ z) i (by rw [starts A hA f d s hs]; exact h)

include hs in
lemma legNat {m n} (z : (nerve P).obj m) (g : m ⟶ n) (i : P) (h : i ≤ z.obj 0) :
    (cocones ((A i).ι ≫ f)).map g (legAt A hA f d s hs z i h) =
      legAt A hA f d s hs ((nerve P).map g z) i (h.trans (System.grows z (𝟙 _) g)) := by
  unfold legAt
  refine (System.here_nat (s.app _ z) g i (by rw [starts A hA f d s hs]; exact h)).trans ?_
  simp only [NatTrans.naturality_apply]

set_option maxHeartbeats 500000 in
def incidenceLeg (hs : s ≫ (pieces A f hA).proj d = 𝟙 _) :
    (incidence A hA : SSet) ⟶ Arr C where
  app m := ↾fun z =>
    (evaluateLeg ((A (z.val.2.obj 0)).ι ≫ f)).app m
      (⟨z.val.1,z.property⟩,legAt A hA f d s hs z.val.2 _ le_rfl)
  naturality := by
    intro m n g
    apply ConcreteCategory.hom_ext; intro z
    let i := z.val.2.obj 0
    let y := (nerve P).map g z.val.2
    let j := y.obj 0
    have h : i ≤ j := System.grows z.val.2 (𝟙 _) g
    let a : (A i : SSet).obj m := ⟨z.val.1,z.property⟩
    let b := legAt A hA f d s hs z.val.2 i le_rfl
    let b' := legAt A hA f d s hs y j le_rfl
    have eq : (cocones ((A i).ι ≫ f)).map g b =
        (restrictPiece A hA f h).app _ b' :=
      (legNat A hA f d s hs z.val.2 g i le_rfl).trans
        ((s.app _ y).compat (𝟙 _) i j h _).symm
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app (evaluateRes A hA f h) n)
      (show ((A i : SSet) ⊗ cocones ((A j).ι ≫ f)).obj n from ((A i : SSet).map g a,b'))
    refine k.symm.trans ?_
    change (evaluateLeg ((A i).ι ≫ f)).app n
      ((A i : SSet).map g a,(restrictPiece A hA f h).app _ b') =
        (Arr C).map g ((evaluateLeg ((A i).ι ≫ f)).app m (a,b))
    rw [← eq]
    have e := NatTrans.naturality_apply (evaluateLeg ((A i).ι ≫ f)) g (show ((A i : SSet) ⊗ cocones ((A i).ι ≫ f)).obj m from (a,b))
    exact e

include hs in
lemma incidence_src : incidenceLeg A hA f d s hs ≫ src C =
    (incidence A hA).ι ≫ fst _ _ ≫ f := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  let i := z.val.2.obj 0
  let a : ((A i : SSet) ⊗ cocones ((A i).ι ≫ f)).obj m :=
    (⟨z.val.1,z.property⟩,legAt A hA f d s hs z.val.2 i le_rfl)
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (evaluateLeg_src ((A i).ι ≫ f)) m) a
  exact e

include hs in
lemma incidence_tgt : incidenceLeg A hA f d s hs ≫ tgt C =
    (incidence A hA).ι ≫ snd _ _ ≫ s ≫ tips A hA f d := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  let i := z.val.2.obj 0
  let a : ((A i : SSet) ⊗ cocones ((A i).ι ≫ f)).obj m :=
    (⟨z.val.1,z.property⟩,legAt A hA f d s hs z.val.2 i le_rfl)
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (evaluateLeg_tgt ((A i).ι ≫ f)) m) a
  refine e.trans ?_
  let y := s.app _ z.val.2
  have q : i = y.x.obj 0 := congrArg (fun t : (nerve P).obj m => t.obj 0)
    (starts A hA f d s hs z.val.2).symm
  suffices ∀ j (l : j = y.x.obj 0) (h : j ≤ y.x.obj 0),
      (System.here y j h).val.1 = (System.here y _ le_rfl).val.1 from this i q q.le
  rintro j rfl h
  rfl

namespace Cover
variable {X : SSet.{u}}
abbrev index (X : SSet.{u}) := nerve (FinitePieces X)

def upper (a : FinitePieces X) : (index X).Subcomplex where
  obj _ := {z | a ≤ z.obj 0}
  map {_ _} g := by
    intro z h
    exact le_trans h (System.grows z (𝟙 _) g)


def enlarge (a b : FinitePieces X) : FinitePieces X :=
  ⟨a.val ⊔ b.val,by
    rw [sup_eq_iSup,finite_iSup_iff]
    rintro (_|_)
    · exact b.property
    · exact a.property⟩

/-- Adjoining a to every term of a chain deforms the nerve onto the
chains of pieces containing a, fixing that subcomplex throughout. -/
lemma deformation (a : FinitePieces X) :
    ∃ (r : index X ⟶ (upper a : SSet)) (H : index X ⊗ Δ[1] ⟶ index X),
      MotKan.endpoint _ 0 ≫ H = 𝟙 _ ∧ MotKan.endpoint _ 1 ≫ H = r ≫ (upper a).ι ∧
      ((upper a).ι ▷ _) ≫ H = fst _ _ ≫ (upper a).ι := by
  let v (m : SimplexCategoryᵒᵖ) (z : (index X ⊗ Δ[1]).obj m)
      (i : Fin (m.unop.len+1)) :=
    if stdSimplex.asOrderHom z.2 i = 0 then z.1.obj i else enlarge a (z.1.obj i)
  have mv (m) (z : (index X ⊗ Δ[1]).obj m) : Monotone (v m z) := by
    intro i j h
    have e : z.1.obj i ≤ z.1.obj j := leOfHom (z.1.map (homOfLE h))
    dsimp only [v]
    split_ifs with hi hj hj
    · exact e
    · exact le_trans e (show (z.1.obj j).val ≤ a.val ⊔ (z.1.obj j).val from le_sup_right)
    · exact (hi (le_antisymm (((stdSimplex.asOrderHom z.2).monotone h).trans hj.le)
        (Fin.zero_le _))).elim
    · exact sup_le_sup_left (show (z.1.obj i).val ≤ (z.1.obj j).val from e) a.val
  let H : index X ⊗ Δ[1] ⟶ index X := {
    app := fun m => ↾fun z => (mv m z).functor
    naturality := by intro m n g; ext z i; rfl }
  have ran : Subcomplex.range (MotKan.endpoint _ 1 ≫ H) ≤ upper a := by
    intro m z hz
    obtain ⟨x,rfl⟩ := hz
    exact show a.val ≤ a.val ⊔ (x.obj 0).val from le_sup_left
  refine ⟨Subcomplex.lift _ ran,H,?_,(Subcomplex.lift_ι _ _).symm,?_⟩
  · ext m z i; rfl
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    apply nerve.ext_of_isThin
    funext i
    change (if stdSimplex.asOrderHom z.2 i = 0 then z.1.val.obj i
      else enlarge a (z.1.val.obj i)) = z.1.val.obj i
    split
    · rfl
    · have e : a ≤ z.1.val.obj i := le_trans z.1.property
        (leOfHom (z.1.val.map (homOfLE (Fin.zero_le i))))
      exact Subtype.ext (sup_eq_right.mpr e)

variable {T : SSet.{u}}

lemma shrink [C.Quasicategory] (U : T.Subcomplex) (b : T ⟶ C) (y : Vertex C)
    (r : T ⟶ (U : SSet)) (h : (U : SSet) ⟶ Arr (U : SSet))
    (h₀ : h ≫ src _ = 𝟙 _) (h₁ : h ≫ tgt _ = U.ι ≫ r)
    (hb : h ≫ act (U.ι ≫ b) = still (U.ι ≫ b)) (rb : r ≫ U.ι ≫ b = b)
    (a : (U : SSet) ⟶ Arr C) (s : a ≫ src C = U.ι ≫ b) (t : a ≫ tgt C = SSet.const y) :
    ∃ e : T ⟶ Arr C, e ≫ src C = b ∧ e ≫ tgt C = SSet.const y ∧ U.ι ≫ e = a := by
  have ec : h ≫ act (SSet.const y) = U.ι ≫ still b ≫ act (SSet.const y) := by
    apply uncurry_injective
    rw [act,act,uncurry_natural_right,uncurry_natural_left,uncurry_natural_right,
      comp_const,comp_const,comp_const]
  obtain ⟨z,l,k,_,u⟩ := fillLim U.ι (still b) y (𝟙 C) (r ≫ a) (h ≫ act a)
    (by rw [Category.assoc,s,rb,act,CategoryTheory.Functor.map_id,Category.comp_id,tgt,stillEnd])
    (by rw [Category.assoc,t,comp_const,stillPost,comp_const,tgt,stillEnd])
    (by rw [tgt,ev]; change (h ≫ tgt _) ≫ a = _; rw [h₁,Category.assoc])
    (by rw [Category.assoc,act,act,← CategoryTheory.Functor.map_comp,s,hb,
      act,CategoryTheory.Functor.map_id,Category.comp_id,stillPre])
    (by rw [Category.assoc,act,act,← CategoryTheory.Functor.map_comp,t]; exact ec)
  refine ⟨z ≫ src _,?_,?_,?_⟩
  · rw [src,← ev,l,act,CategoryTheory.Functor.map_id,Category.comp_id,stillEnd]
  · rw [src,← ev,k,stillPost,stillEnd,comp_const]
  · rw [← Category.assoc,u,src,ev]
    change (h ≫ src _) ≫ a = _
    rw [h₀,Category.id_comp]

lemma boxExtend [C.Quasicategory] (p : FinitePieces X) (S : T.Subcomplex)
    (b : T ⟶ C) (y : Vertex C)
    (a : ((upper p).unionProd S : SSet) ⟶ Arr C)
    (s : a ≫ src C = ((upper p).unionProd S).ι ≫ snd _ _ ≫ b)
    (t : a ≫ tgt C = SSet.const y) :
    ∃ e : index X ⊗ T ⟶ Arr C, e ≫ src C = snd _ _ ≫ b ∧ e ≫ tgt C = SSet.const y ∧
      ((upper p).unionProd S).ι ≫ e = a := by
  obtain ⟨r,H,h₀,h₁,w⟩ := deformation p
  let U := (upper p).unionProd S
  let R : index X ⊗ T ⟶ (U : SSet) := (r ▷ T) ≫ Subcomplex.unionProd.ι₂ _ _
  let M : Δ[1] ⊗ (U : SSet) ⟶ index X ⊗ T :=
    lift (lift (snd _ _ ≫ U.ι ≫ fst _ _) (fst _ _) ≫ H) (snd _ _ ≫ U.ι ≫ snd _ _)
  have ran : Subcomplex.range M ≤ U := by
    intro m z hz
    obtain ⟨v,rfl⟩ := hz
    apply (Subcomplex.mem_unionProd_iff _ _ _).mpr
    rcases (Subcomplex.mem_unionProd_iff _ _ _).mp v.2.property with l|l
    · exact .inl l
    · let u : ((upper p : SSet) ⊗ Δ[1]).obj m := (⟨v.2.val.1,l⟩,v.1)
      have e : (M.app _ v).1 = v.2.val.1 := by
        have q := ConcreteCategory.congr_hom (NatTrans.congr_app w m) u
        exact q
      exact .inr (e.symm ▸ l)
  let h := curry (Subcomplex.lift M ran)
  refine shrink U (snd _ _ ≫ b) y R h ?_ ?_ ?_ rfl a s t
  · rw [src,← end_uncurry]
    unfold h
    rw [uncurry_curry]
    apply (cancel_mono U.ι).mp
    rw [Category.assoc,Subcomplex.lift_ι,Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · change (U.ι ≫ fst _ _) ≫ MotKan.endpoint _ 0 ≫ H = _
      rw [h₀,Category.comp_id]
    · rfl
  · rw [tgt,← end_uncurry]
    unfold h
    rw [uncurry_curry]
    apply (cancel_mono U.ι).mp
    rw [Category.assoc,Subcomplex.lift_ι]
    apply CartesianMonoidalCategory.hom_ext
    · change (U.ι ≫ fst _ _) ≫ MotKan.endpoint _ 1 ≫ H = _
      rw [h₁]
      rfl
    · rfl
  · apply uncurry_injective
    unfold h
    rw [act,uncurry_natural_right,uncurry_curry,still,uncurry_curry]
    rfl

section Skeletal
variable {L Y : SSet.{u}}
abbrev Test (L T Y : SSet.{u}) :=
  ∀ m : SimplexCategoryᵒᵖ, (L ⊗ T).obj m → Y.obj m → Prop

def Valid (R : Test L T Y) {B : SSet.{u}} (q : B ⟶ T) (a : L ⊗ B ⟶ Y) :=
  ∀ m (z : (L ⊗ B).obj m), R m (z.1,q.app _ z.2) (a.app _ z)

def allowed (R : Test L T Y) : (T ⊗ Mapping L Y).Subcomplex where
  obj m := {z | ∀ (n) (g : m ⟶ n) (l : L.obj n),
    R n (l,T.map g z.1) (((ihom.ev L).app Y).app n (l,(Mapping L Y).map g z.2))}
  map {m n} f := by
    intro z hz k g l
    have h := hz k (f ≫ g) l
    simp only [Functor.map_comp_apply] at h
    exact h

lemma valid_iff {B : SSet.{u}} (R : Test L T Y) (q : B ⟶ T) (a : B ⟶ Mapping L Y) :
    Valid R q (uncurry a) ↔ Subcomplex.range (lift q a) ≤ allowed R := by
  rw [uncurry_eq]
  constructor
  · intro h m z hz
    obtain ⟨w,rfl⟩ := hz
    intro n g l
    have e := h n (l,B.map g w)
    change R n (l,q.app _ (B.map g w)) (((ihom.ev L).app Y).app n (l,a.app _ (B.map g w))) at e
    rw [NatTrans.naturality_apply,NatTrans.naturality_apply] at e
    exact e
  · intro h m z
    have e := h m (show (lift q a).app _ z.2 ∈ (Subcomplex.range (lift q a)).obj m from
      ⟨z.2,rfl⟩) m (𝟙 _) z.1
    simp only [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at e
    exact e

lemma assembleCells (R : Test L T Y)
    (cell : ∀ n (x : T.nonDegenerate n) (a : L ⊗ (∂Δ[n] : SSet) ⟶ Y),
      Valid R (∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x.val) a →
      ∃ e : L ⊗ Δ[n] ⟶ Y, Valid R (SSet.yonedaEquiv.symm x.val) e ∧ (L ◁ ∂Δ[n].ι) ≫ e = a) :
    ∃ e : L ⊗ T ⟶ Y, Valid R (𝟙 T) e := by
  let U := allowed R
  let p := U.ι ≫ fst T (Mapping L Y)
  let t := U.ι ≫ snd T (Mapping L Y)
  have good {B : SSet.{u}} (a : B ⟶ (U : SSet)) :
      Valid R (a ≫ p) (uncurry (a ≫ t)) := by
    rw [valid_iff]
    intro m z hz
    obtain ⟨w,rfl⟩ := hz
    exact (a.app _ w).property
  suffices ∃ q : T ⟶ (U : SSet), q ≫ p = 𝟙 _ by
    obtain ⟨q,h⟩ := this
    exact ⟨_,h ▸ good q⟩
  apply skeletalLift
  intro n x a w
  rw [Category.comp_id] at w ⊢
  let y := SSet.yonedaEquiv.symm x.val
  have h := good a
  rw [w] at h
  obtain ⟨e,u,v⟩ := cell n x _ h
  have ran : Subcomplex.range (lift y (curry e)) ≤ U :=
    (valid_iff R y _).mp (by rw [uncurry_curry]; exact u)
  refine ⟨Subcomplex.lift _ ran,?_,rfl⟩
  apply (cancel_mono U.ι).mp
  rw [Category.assoc,Subcomplex.lift_ι]
  apply CartesianMonoidalCategory.hom_ext
  · exact w.symm
  · change ∂Δ[n].ι ≫ curry e = a ≫ t
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,v]
end Skeletal

def region (q : T ⟶ X) (S : T.Subcomplex) : (index X ⊗ T).Subcomplex where
  obj m := {z | z.2 ∈ S.obj m ∨ q.app _ z.2 ∈ (z.1.obj 0).val.obj m}
  map {m n} g := by
    intro z hz
    rcases hz with h|h
    · exact Or.inl (S.map g h)
    · right
      change q.app _ (T.map g z.2) ∈ _
      rw [NatTrans.naturality_apply]
      have l : (z.1.obj 0).val ≤ (((index X).map g z.1).obj 0).val :=
        System.grows z.1 (𝟙 _) g
      exact l n ((z.1.obj 0).val.map g h)

def spanPiece {n} (q : T ⟶ X) (x : T _⦋n⦌) : FinitePieces X :=
  ⟨Subcomplex.ofSimplex (q.app _ x),inferInstance⟩

lemma preRegion (q : T ⟶ X) (S : T.Subcomplex) {n} (x : T _⦋n⦌) (hx : x ∉ S.obj _) :
    let y := SSet.yonedaEquiv.symm x
    let p := spanPiece q x
    (region q S).preimage (index X ◁ y) ≤ (upper p).unionProd ∂Δ[n] := by
  intro y p m z hz
  apply (Subcomplex.mem_unionProd_iff _ _ _).mpr
  by_cases h : z.2 ∈ (∂Δ[n]).obj m
  · exact Or.inl h
  right
  obtain ⟨l,hl⟩ := stdSimplex.objEquiv.symm.surjective z.2
  have : Epi l := SimplexCategory.epi_iff_surjective.mpr (by
    rw [← hl] at h
    exact not_not.mp h)
  have eq : y.app _ z.2 = T.map l.op x := by rw [← hl]; rfl
  change y.app _ z.2 ∈ S.obj _ ∨ q.app _ (y.app _ z.2) ∈ (z.1.obj 0).val.obj _ at hz
  rw [eq,NatTrans.naturality_apply] at hz
  rcases hz with h'|h'
  · exact (hx ((Subcomplex.ofSimplex_le_iff x S).mp (by
      rw [← Subcomplex.ofSimplex_map_of_epi l x]
      exact (Subcomplex.ofSimplex_le_iff _ S).mpr h'))).elim
  · change Subcomplex.ofSimplex (q.app _ x) ≤ (z.1.obj 0).val
    rw [← Subcomplex.ofSimplex_map_of_epi l (q.app _ x)]
    exact (Subcomplex.ofSimplex_le_iff _ _).mpr h'

lemma upperRegion (q : T ⟶ X) (S : T.Subcomplex) {n} (x : T _⦋n⦌) :
    Subcomplex.range ((upper (spanPiece q x)).ι ⊗ₘ SSet.yonedaEquiv.symm x) ≤ region q S := by
  intro m z hz
  obtain ⟨v,rfl⟩ := hz
  right
  have l : Subcomplex.ofSimplex (q.app _ x) ≤ (v.1.val.obj 0).val := v.1.property
  apply l m
  change q.app _ ((SSet.yonedaEquiv.symm x).app m v.2) ∈ _
  rw [← NatTrans.comp_app_apply, SSet.yonedaEquiv_symm_comp]
  exact (Subcomplex.mem_ofSimplex_obj_iff _ _).mpr ⟨stdSimplex.objEquiv v.2,rfl⟩

set_option maxHeartbeats 500000 in
/-- Extend a coherent family with fixed target from incident pairs, relative
to a subcomplex of the parameterized source. -/
lemma extend [C.Quasicategory] (q : T ⟶ X) (S : T.Subcomplex) (b : T ⟶ C)
    (y : Vertex C) (a : (region q S : SSet) ⟶ Arr C)
    (s : a ≫ src C = (region q S).ι ≫ snd _ _ ≫ b)
    (t : a ≫ tgt C = SSet.const y) :
    ∃ e : index X ⊗ T ⟶ Arr C, e ≫ src C = snd _ _ ≫ b ∧ e ≫ tgt C = SSet.const y ∧
      (region q S).ι ≫ e = a := by
  let W := region q S
  let R : Test (index X) T (Arr C) := fun m z v =>
    (src C).app _ v = b.app _ z.2 ∧
    (tgt C).app _ v = (SSet.const (X := T) y).app _ z.2 ∧
    ∀ h : z ∈ W.obj m, v = a.app _ ⟨z,h⟩
  have ok {B : SSet.{u}} (u : B ⟶ T) (v : index X ⊗ B ⟶ Arr C) :
      Valid R u v ↔ v ≫ src C = snd _ _ ≫ u ≫ b ∧ v ≫ tgt C = SSet.const y ∧
      ∀ {m} (z : (index X ⊗ B).obj m) (h : (z.1,u.app _ z.2) ∈ W.obj m),
        v.app _ z = a.app _ ⟨_,h⟩ := by
    rw [← comp_const (snd (index X) B ≫ u) y,Category.assoc]
    constructor
    · intro h
      refine ⟨?_,?_,fun z => (h _ z).2.2⟩
      · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
        exact (h m z).1
      · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
        exact (h m z).2.1
    · rintro ⟨l,k,w⟩ m z
      have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app l m) z
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app k m) z
      exact ⟨h₀,h₁,w z⟩
  suffices ∃ e, Valid R (𝟙 T) e by
    obtain ⟨e,h⟩ := this
    obtain ⟨l,k,w⟩ := (ok _ _).mp h
    refine ⟨e,by simpa using l,k,?_⟩
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    exact w z.val z.property
  apply assembleCells
  intro n x v hv
  let u := SSet.yonedaEquiv.symm x.val
  obtain ⟨l,k,w⟩ := (ok _ _).mp hv
  by_cases hx : x.val ∈ S.obj _
  · have h : Subcomplex.range u ≤ S := by
      rw [Subcomplex.range_eq_ofSimplex,Subcomplex.ofSimplex_le_iff]
      exact (SSet.yonedaEquiv.apply_symm_apply x.val).symm ▸ hx
    have r : Subcomplex.range (index X ◁ u) ≤ W := by
      intro m z hz
      obtain ⟨z,rfl⟩ := hz
      exact Or.inl (h m (show u.app m z.2 ∈ (Subcomplex.range u).obj m from ⟨z.2,rfl⟩))
    let j := Subcomplex.lift _ r
    refine ⟨j ≫ a,(ok _ _).mpr ⟨?_,?_,fun z _ => rfl⟩,?_⟩
    · rw [Category.assoc,s]; rfl
    · rw [Category.assoc,t,comp_const]
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
      exact (w z (j.app _ (z.1,z.2.val)).property).symm
  let p := spanPiece q x.val
  let j := Subcomplex.lift _ (upperRegion q S x.val)
  let U := (upper p).unionProd (∂Δ[n])
  let sq := Subcomplex.unionProd.isPushout (upper p) ∂Δ[n]
  have comm : ((upper p).ι ▷ (∂Δ[n] : SSet)) ≫ v =
      ((upper p : SSet) ◁ ∂Δ[n].ι) ≫ j ≫ a := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
    exact w (z.1.val,z.2) (j.app _ (z.1,z.2.val)).property
  let g := sq.desc _ _ comm
  have gv : Subcomplex.unionProd.ι₁ (upper p) ∂Δ[n] ≫ g = v := sq.inl_desc _ _ _
  have ga : Subcomplex.unionProd.ι₂ (upper p) ∂Δ[n] ≫ g = j ≫ a := sq.inr_desc _ _ _
  have gs : g ≫ src C = U.ι ≫ snd _ _ ≫ u ≫ b := by
    apply sq.hom_ext
    · rw [← Category.assoc,gv,l]; rfl
    · rw [← Category.assoc,ga,Category.assoc,s]; rfl
  have gt : g ≫ tgt C = SSet.const y := by
    apply sq.hom_ext
    · rw [← Category.assoc,gv,k,comp_const]
    · rw [← Category.assoc,ga,Category.assoc,t,comp_const,comp_const]
  obtain ⟨e,es,et,eg⟩ := boxExtend p ∂Δ[n] (u ≫ b) y g gs gt
  have ev : (index X ◁ ∂Δ[n].ι) ≫ e = v := by
    rw [← Subcomplex.unionProd.ι₁_ι (upper p) ∂Δ[n],Category.assoc,eg,gv]
  refine ⟨e,(ok _ _).mpr ⟨es,et,?_⟩,ev⟩
  intro m z h
  have mem : z ∈ U.obj m := preRegion q S x.val hx m (show z ∈
      (W.preimage (index X ◁ u)).obj m from h)
  rcases (Subcomplex.mem_unionProd_iff _ _ _).mp mem with hz|hz
  · let z' : (index X ⊗ (∂Δ[n] : SSet)).obj m := (z.1,⟨z.2,hz⟩)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app ev m) z').trans (w z' h)
  · let z' : ((upper p : SSet) ⊗ Δ[n]).obj m := (⟨z.1,hz⟩,z.2)
    have eq : ((upper p).ι ▷ Δ[n]) ≫ e = j ≫ a := by
      rw [← Subcomplex.unionProd.ι₂_ι (upper p) ∂Δ[n],Category.assoc,eg,ga]
    have r := ConcreteCategory.congr_hom (NatTrans.congr_app eq m) z'
    exact r

abbrev Legs (f : K ⟶ C) (y : Vertex C) :=
  mappingSpace (Named f) (frozen K y)

variable {f : K ⟶ C} {y : Vertex C}

def view (a : T ⟶ Legs f y) : K ⊗ T ⟶ Arr C :=
  Border.swap (a ≫ forgetEndpoints _ _)

lemma srcView (a : T ⟶ Legs f y) : view a ≫ src C = fst _ _ ≫ f := by
  rw [view,src,swapEnd]
  change uncurry ((a ≫ forgetEndpoints _ _) ≫ src _) = _
  rw [(mem a).1,constName,Mot.name,uncurry_natural_left,uncurry_curry]
  rfl

lemma tgtView (a : T ⟶ Legs f y) : view a ≫ tgt C = SSet.const y :=
  (swappedEnd _ 1 y).mpr (mem a).2

lemma viewInj {a b : T ⟶ Legs f y} (w : view a = view b) : a = b :=
  mapExt (swapInj w)

lemma viewPre (a : T ⟶ Legs f y) (j : J ⟶ T) :
    view (j ≫ a) = (K ◁ j) ≫ view a := by
  rw [view,Category.assoc,swapLeft]; rfl

lemma packView (a : K ⊗ T ⟶ Arr C) (s : a ≫ src C = fst _ _ ≫ f)
    (t : a ≫ tgt C = SSet.const y) : ∃ d : T ⟶ Legs f y, view d = a := by
  obtain ⟨e,rfl⟩ := swapSurj a
  have l : e ≫ src _ = SSet.const (Named f) := by
    apply uncurry_injective
    rw [src,← swapEnd,constName,Mot.name,uncurry_natural_left,uncurry_curry]
    exact s
  exact ⟨restrictTo e l ((swappedEnd _ 1 y).mp t),rfl⟩

lemma preNamed (j : J ⟶ K) (g : K ⟶ C) :
    ((pre j).app C).app _ (Named g) = Named (j ≫ g) := by
  have e : Mot.name g ≫ (pre j).app C = Mot.name (j ≫ g) := by
    rw [Mot.name,Mot.name,curry_pre_app]; rfl
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app e (Opposite.op ⦋0⦌)) PUnit.unit
  exact h

def pull (j : J ⟶ K) (f : K ⟶ C) (y : Vertex C) : Legs f y ⟶ Legs (j ≫ f) y :=
  restrictTo (forgetEndpoints _ _ ≫ act ((pre j).app C))
    (by
      have e := (mem (𝟙 (Legs f y))).1
      rw [Category.id_comp] at e
      rw [src,ev]
      change (forgetEndpoints _ _ ≫ src _) ≫ _ = _
      rw [e,const_comp,preNamed])
    (by
      have e := (mem (𝟙 (Legs f y))).2
      rw [Category.id_comp] at e
      rw [tgt,ev]
      change (forgetEndpoints _ _ ≫ tgt _) ≫ _ = _
      rw [e,const_comp]; simp only [frozen,diagonalNamed,preNamed,comp_const]; rfl)

lemma viewPull (j : J ⟶ K) (a : T ⟶ Legs f y) :
    view (a ≫ pull j f y) = (j ▷ T) ≫ view a := by
  exact (swapPre (a ≫ forgetEndpoints _ _) j)

lemma pullComp (j : J ⟶ K) (i : T ⟶ J) :
    pull j f y ≫ pull i (j ≫ f) y = pull (i ≫ j) f y := by
  apply viewInj
  rw [viewPull]
  change (i ▷ _) ≫ view (𝟙 _ ≫ pull j f y) = view (𝟙 _ ≫ pull (i ≫ j) f y)
  rw [viewPull,viewPull]
  rfl

abbrev rel (X : SSet.{u}) := region (𝟙 X) ⊥
abbrev π (X : SSet.{u}) := (rel X).ι ≫ snd (index X) X

lemma relExtend [C.Quasicategory] (f : X ⟶ C) (y : Vertex C) (S : T.Subcomplex)
    (a : ((rel X).unionProd S : SSet) ⟶ Arr C)
    (s : a ≫ src C = ((rel X).unionProd S).ι ≫ fst _ _ ≫ snd _ _ ≫ f)
    (t : a ≫ tgt C = SSet.const y) :
    ∃ e : (index X ⊗ X) ⊗ T ⟶ Arr C, e ≫ src C = fst _ _ ≫ snd _ _ ≫ f ∧
      e ≫ tgt C = SSet.const y ∧ ((rel X).unionProd S).ι ≫ e = a := by
  let U := (rel X).unionProd S
  let W := region (fst X T) (S.preimage (snd X T))
  let i := (α_ (index X) X T)
  have v : Subcomplex.range (W.ι ≫ i.inv) ≤ U := by
    intro m z h
    obtain ⟨z,rfl⟩ := h
    apply (Subcomplex.mem_unionProd_iff _ _ _).mpr
    rcases z.property with k|k
    · exact Or.inl k
    · exact Or.inr (Or.inr k)
  have w : Subcomplex.range (U.ι ≫ i.hom) ≤ W := by
    intro m z h
    obtain ⟨z,rfl⟩ := h
    rcases (Subcomplex.mem_unionProd_iff _ _ _).mp z.property with k|k
    · exact Or.inl k
    · rcases k with k|k
      · contradiction
      · exact Or.inr k
  let j := Subcomplex.lift _ v
  let k := Subcomplex.lift _ w
  have eq : k ≫ j = 𝟙 _ := by
    apply (cancel_mono U.ι).mp
    rfl
  obtain ⟨e,l,r,h⟩ := extend (fst X T) (S.preimage (snd X T)) (fst X T ≫ f) y
    (j ≫ a) (by rw [Category.assoc,s]; rfl) (by rw [Category.assoc,t,comp_const])
  refine ⟨i.hom ≫ e,by rw [Category.assoc,l]; rfl,by rw [Category.assoc,r,comp_const],?_⟩
  change k ≫ W.ι ≫ e = _
  rw [h,← Category.assoc,eq,Category.id_comp]

lemma restriction [C.Quasicategory] (f : X ⟶ C) (y : Vertex C) :
    Mot.Kan.Trivial (pull (rel X).ι (snd _ _ ≫ f) y) := by
  apply (MotKan.boundary _).mp
  intro n
  constructor
  intro a b sq
  let U := rel X
  let S := ∂Δ[n]
  let h := Subcomplex.unionProd.isPushout U S
  have w : (U.ι ▷ (S : SSet)) ≫ view a = ((U : SSet) ◁ S.ι) ≫ view b := by
    rw [← viewPull,← viewPre,sq.w]
  let g := h.desc _ _ w
  have u : Subcomplex.unionProd.ι₁ U S ≫ g = view a := h.inl_desc _ _ _
  have v : Subcomplex.unionProd.ι₂ U S ≫ g = view b := h.inr_desc _ _ _
  have s : g ≫ src C = (U.unionProd S).ι ≫ fst _ _ ≫ snd _ _ ≫ f := by
    apply h.hom_ext
    · rw [← Category.assoc,u,srcView]; rfl
    · rw [← Category.assoc,v,srcView]; rfl
  have t : g ≫ tgt C = SSet.const y := by
    apply h.hom_ext
    · rw [← Category.assoc,u,tgtView,comp_const]
    · rw [← Category.assoc,v,tgtView,comp_const]
  obtain ⟨e,l,r,k⟩ := relExtend f y S g s t
  obtain ⟨d,m⟩ := packView (f := snd (index X) X ≫ f) e l r
  refine ⟨⟨d,viewInj ?_,viewInj ?_⟩⟩
  · rw [viewPre,m,← Subcomplex.unionProd.ι₁_ι (rel X) S,Category.assoc,k,u]
  · rw [viewPull,m,← Subcomplex.unionProd.ι₂_ι U S,Category.assoc,k,v]

open MotMappingCopowers
lemma productPull [C.Quasicategory] (f : X ⟶ C) (y : Vertex C) :
    Mot.WeakEquivalence (pull (snd (index X) X) f y) := by
  have hb : SSet.Finite ((⊥ : X.Subcomplex) : SSet) := by
    have h := (finite_iSup_iff (fun _ : Empty => (⊥ : X.Subcomplex))).mpr (by intro i; cases i)
    simpa using h
  let p : FinitePieces X := ⟨⊥,hb⟩
  let a : Vertex (index X) := nerveEquiv.symm p
  let j : X ⟶ index X ⊗ X := lift (SSet.const a) (𝟙 X)
  let π := snd (index X) X
  have : (Legs f y).KanComplex := mappingKan _ _
  have : (Legs (π ≫ f) y).KanComplex := mappingKan _ _
  refine isoOfInverse _ (pull j (π ≫ f) y) ?_ ?_
  · erw [pullComp]
    have eq : pull (j ≫ π) f y = 𝟙 _ := by
      apply viewInj
      change view (𝟙 (Legs f y) ≫ pull (j ≫ π) f y) = _
      rw [viewPull]
      rfl
    rw [eq]; exact .refl _
  · erw [pullComp]
    let v (m : SimplexCategoryᵒᵖ) (z : (index X ⊗ Δ[1]).obj m)
        (i : Fin (m.unop.len+1)) :=
      if stdSimplex.asOrderHom z.2 i = 0 then p else z.1.obj i
    have mv (m) (z : (index X ⊗ Δ[1]).obj m) : Monotone (v m z) := by
      intro i j h
      dsimp only [v]
      split_ifs with hi hj hj
      · exact le_rfl
      · exact show (⊥ : X.Subcomplex) ≤ (z.1.obj j).val from bot_le
      · exact (hi (le_antisymm (((stdSimplex.asOrderHom z.2).monotone h).trans hj.le)
          (Fin.zero_le _))).elim
      · exact leOfHom (z.1.map (homOfLE h))
    let H : index X ⊗ Δ[1] ⟶ index X := {
      app := fun m => ↾fun z => (mv m z).functor
      naturality := by intro m n g; ext z i; rfl }
    let L := Legs (π ≫ f) y
    let B := index X ⊗ X
    let M : B ⊗ (L ⊗ Δ[1]) ⟶ B ⊗ L :=
      lift (lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _) ≫ H)
        (fst _ _ ≫ π)) (snd _ _ ≫ fst _ _)
    obtain ⟨d,hd⟩ := packView (f := π ≫ f) (y := y) (M ≫ view (𝟙 L))
      (by rw [Category.assoc,srcView]; rfl) (by rw [Category.assoc,tgtView,comp_const])
    apply Relation.EqvGen.rel
    refine ⟨d,viewInj ?_,viewInj ?_⟩
    · rw [viewPre,hd,← Category.assoc]
      change _ = view (𝟙 L ≫ pull (π ≫ j) (π ≫ f) y)
      rw [viewPull]
      rfl
    · rw [viewPre,hd,← Category.assoc]
      change 𝟙 _ ≫ view (𝟙 L) = _
      rw [Category.id_comp]


/-- Pullback to incident pairs factors through the full product.
The first map has a homotopy inverse and the second is a trivial fibration. -/
theorem cofinal [C.Quasicategory] (f : X ⟶ C) (y : Vertex C) :
    Mot.WeakEquivalence (pull (π X) f y) := by
  have : (Legs f y).KanComplex := mappingKan _ _
  have : (Legs (snd (index X) X ≫ f) y).KanComplex := mappingKan _ _
  have : (Legs (π X ≫ f) y).KanComplex := mappingKan _ _
  apply (MotKan.weakIso _).mpr
  unfold π
  rw [← pullComp]
  exact ((MotKan.weakIso _).mp (productPull f y)).comp
    (MotKan.trivialIso _ (restriction f y))
end Cover

namespace Assembly
open Cover
open CategoryTheory.Limits
variable {Y T : SSet.{u}}

/-- A contractible ambient simplicial set in which maps can be
extended arbitrarily away from their prescribed domain. -/
def ambient (Y : SSet.{u}) : SSet.{u} where
  obj m := ∀ n : SimplexCategoryᵒᵖ, (m ⟶ n) → Option (Y.obj n)
  map f := ↾fun a n g => a n (f ≫ g)
  map_id := by intro m; apply ConcreteCategory.hom_ext; intro z; funext n f; exact congrArg (z n) (Category.id_comp f)
  map_comp := by intro m n k f g; apply ConcreteCategory.hom_ext; intro z; funext l p; exact congrArg (z l) (Category.assoc _ _ _)

def embed (Y : SSet.{u}) : Y ⟶ ambient Y where
  app m := ↾fun z n g => some (Y.map g z)
  naturality := by
    intro m n g
    apply ConcreteCategory.hom_ext; intro z; funext l p
    exact congrArg some (ConcreteCategory.congr_hom (Y.map_comp g p).symm z)

lemma embInj {m} : Function.Injective ((embed Y).app m) := by
  intro x y h
  have e : some (Y.map (𝟙 m) x) = some (Y.map (𝟙 m) y) :=
    congrArg (fun z : (ambient Y).obj m => z m (𝟙 m)) h
  simpa using e

lemma extendAmbient (S : T.Subcomplex) (a : (S : SSet) ⟶ ambient Y) :
    ∃ b : T ⟶ ambient Y, S.ι ≫ b = a := by
  classical
  let k (m) (x : T.obj m) :=
    if h : x ∈ S.obj m then (a.app m ⟨x,h⟩) m (𝟙 m) else none
  let b : T ⟶ ambient Y := {
    app := fun m => ↾fun z n g => k n (T.map g z)
    naturality := by
      intro m n g
      apply ConcreteCategory.hom_ext; intro z; funext l p
      exact congrArg (k l) (ConcreteCategory.congr_hom (T.map_comp g p).symm z) }
  refine ⟨b,?_⟩
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; funext n g
  change k n (T.map g z.val) = a.app _ z n g
  have hz : T.map g z.val ∈ S.obj n := S.map g z.property
  rw [show k n (T.map g z.val) = a.app n ((S : SSet).map g z) n (𝟙 n) from dite_eq_left hz,
    NatTrans.naturality_apply]
  exact congrArg (a.app m z n) (Category.comp_id g)

lemma decode (a : T ⟶ ambient Y) (h : ∀ m z, ∃ x, (embed Y).app m x = a.app m z) :
    ∃ b : T ⟶ Y, b ≫ embed Y = a := by
  choose v hv using h
  let b : T ⟶ Y := {
    app := fun m => ↾(v m)
    naturality := by
      intro m n g
      apply ConcreteCategory.hom_ext; intro z
      change v n (T.map g z) = Y.map g (v m z)
      apply embInj
      rw [hv,NatTrans.naturality_apply,NatTrans.naturality_apply,hv] }
  refine ⟨b,?_⟩
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; exact hv m

lemma pointCells (R : ∀ m, T.obj m → Y.obj m → Prop)
    (h : ∀ (n : ℕ) (x : T.nonDegenerate n) (a : (∂Δ[n] : SSet) ⟶ Y),
      (∀ m z, R m ((SSet.yonedaEquiv.symm x.val).app m z.val) (a.app m z)) →
      ∃ b : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ b = a ∧
        ∀ m z, R m ((SSet.yonedaEquiv.symm x.val).app m z) (b.app m z)) :
    ∃ b : T ⟶ Y, ∀ m z, R m z (b.app m z) := by
  let S : Test pt T Y := fun m z y => R m z.2 y
  suffices ∃ e, Valid S (𝟙 T) e by
    obtain ⟨e,he⟩ := this
    exact ⟨(λ_ T).inv ≫ e,fun m z => he m (PUnit.unit,z)⟩
  apply assembleCells
  intro n x a ha
  obtain ⟨b,k,l⟩ := h n x ((λ_ _).inv ≫ a) (fun m z => ha m (PUnit.unit,z))
  refine ⟨snd _ _ ≫ b,fun m z => l m z.2,?_⟩
  change snd _ _ ≫ ∂Δ[n].ι ≫ b = a
  rw [k]
  change (λ_ _).hom ≫ (λ_ _).inv ≫ a = _
  rw [Iso.hom_inv_id_assoc]

def OK (R : ∀ m, T.obj m → C.obj m → (K.obj m → Y.obj m) → Prop) {B : SSet.{u}}
    (u : B ⟶ T) (v : B ⟶ C) (w : K ⊗ B ⟶ Y) : Prop :=
  ∀ m z, R m (u.app m z) (v.app m z) (fun k => w.app m (k,z))

lemma pairCells (R : ∀ m, T.obj m → C.obj m → (K.obj m → Y.obj m) → Prop)
    (h : ∀ n (x : T.nonDegenerate n) (v : (∂Δ[n] : SSet) ⟶ C) (w : K ⊗ (∂Δ[n] : SSet) ⟶ Y),
      OK R (∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x.val) v w →
      ∃ (b : Δ[n] ⟶ C) (e : K ⊗ Δ[n] ⟶ Y), ∂Δ[n].ι ≫ b = v ∧ (K ◁ ∂Δ[n].ι) ≫ e = w ∧
        OK R (SSet.yonedaEquiv.symm x.val) b e) :
    ∃ (b : T ⟶ C) (e : K ⊗ T ⟶ Y), OK R (𝟙 T) b e := by
  let S (m) (x : T.obj m) (v : (C ⊗ Mapping K Y).obj m) :=
    R m x v.1 (fun k => ((ihom.ev K).app Y).app m (k,v.2))
  have eq {B : SSet.{u}} (u : B ⟶ T) (v : B ⟶ C) (w : B ⟶ Mapping K Y) :
      OK R u v (uncurry w) ↔ ∀ m z, S m (u.app m z) ((lift v w).app m z) := by
    rw [uncurry_eq]; rfl
  suffices ∃ p : T ⟶ C ⊗ Mapping K Y, ∀ m z, S m z (p.app m z) by
    obtain ⟨p,hp⟩ := this
    exact ⟨_,_,(eq (𝟙 T) (p ≫ fst _ _) (p ≫ snd _ _)).mpr hp⟩
  apply pointCells
  intro n x a ha
  obtain ⟨b,e,k,l,r⟩ := h n x (a ≫ fst _ _) (uncurry (a ≫ snd _ _)) ((eq _ _ _).mpr ha)
  refine ⟨lift b (curry e),?_,(eq _ b (curry e)).mp (by rw [uncurry_curry]; exact r)⟩
  apply CartesianMonoidalCategory.hom_ext
  · exact k
  · change ∂Δ[n].ι ≫ curry e = a ≫ snd _ _
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,l]

abbrev tip (g : J ⟶ C) : cocones g ⟶ C := base (fixedDiagram g) (diagonal J C)
abbrev arm (g : J ⟶ C) : J ⊗ cocones g ⟶ ambient (Arr C) :=
  evaluateLeg g ≫ embed (Arr C)

lemma monoEmbed (Y : SSet.{u}) : Mono (embed Y) := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun m => (mono_iff_injective _).mpr embInj

lemma coneExt {g : J ⟶ C} {v w : T ⟶ cocones g}
    (e : v ≫ tip g = w ≫ tip g)
    (a : (J ◁ v) ≫ arm g = (J ◁ w) ≫ arm g) : v = w := by
  have := monoEmbed (Arr C)
  apply over_ext e
  apply swapInj
  apply (cancel_mono (embed (Arr C))).mp
  have aux (z : T ⟶ cocones g) : Border.swap (z ≫ leg (fixedDiagram g) (diagonal J C)) ≫ embed (Arr C) = (J ◁ z) ≫ arm g := by
    exact (congrArg (· ≫ embed (Arr C)) (swapLeft (leg (fixedDiagram g) (diagonal J C)) z)).trans (Category.assoc ..)
  exact (aux v).trans (a.trans (aux w).symm)

lemma makeCone (g : J ⟶ C) (b : T ⟶ C) (e : J ⊗ T ⟶ Arr C)
    (s : e ≫ src C = fst _ _ ≫ g) (t : e ≫ tgt C = snd _ _ ≫ b) :
    ∃ c : T ⟶ cocones g, c ≫ tip g = b ∧ (J ◁ c) ≫ evaluateLeg g = e := by
  obtain ⟨w,rfl⟩ := swapSurj e
  have l : w ≫ src _ = b ≫ fixedDiagram g := by
    apply uncurry_injective
    rw [src,← swapEnd]
    unfold fixedDiagram Mot.name
    rw [uncurry_natural_left,uncurry_natural_left,uncurry_curry]
    exact s
  have r : w ≫ tgt _ = b ≫ diagonal J C := by
    apply uncurry_injective
    rw [tgt,← swapEnd,diagonal,uncurry_natural_left,uncurry_curry]
    exact t
  refine ⟨pack b w l r,rfl,?_⟩
  exact (swapLeft (leg (fixedDiagram g) (diagonal J C)) (pack b w l r)).symm

def ValidPair (f : K ⟶ C) (p : T ⟶ index K) (b : T ⟶ C)
    (e : K ⊗ T ⟶ ambient (Arr C)) : Prop :=
  ∀ m (x : T.obj m) (k : K.obj m), k ∈ ((p.app _ x).obj 0).val.obj m →
    ∃ a : (Arr C).obj m, (embed _).app _ a = e.app _ (k,x) ∧
      (src C).app _ a = f.app _ k ∧ (tgt C).app _ a = b.app _ x

lemma restrictPair {f : K ⟶ C} {p : T ⟶ index K} {b : T ⟶ C}
    {e : K ⊗ T ⟶ ambient (Arr C)} (h : ValidPair f p b e) (i : FinitePieces K)
    (l : ∀ m (x : T.obj m), i ≤ (p.app _ x).obj 0) :
    ∃ c : T ⟶ cocones (i.val.ι ≫ f), c ≫ tip _ = b ∧
      ((i.val : SSet) ◁ c) ≫ arm _ = (i.val.ι ▷ T) ≫ e := by
  let j := i.val.ι ▷ T
  have u (m) (z : ((i.val : SSet) ⊗ T).obj m) :=
    h m z.2 z.1.val ((show i.val ≤ _ from l m z.2) m z.1.property)
  obtain ⟨a,ha⟩ := decode (j ≫ e) (fun m z => (u m z).imp fun _ r => r.1)
  have sides (m) (z : ((i.val : SSet) ⊗ T).obj m) :
      (src C).app _ (a.app _ z) = f.app _ z.1.val ∧ (tgt C).app _ (a.app _ z) = b.app _ z.2 := by
    obtain ⟨v,hv,w⟩ := u m z
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app ha m) z
    have eq : a.app _ z = v := embInj (k.trans hv.symm)
    rw [eq]; exact w
  obtain ⟨c,r,s⟩ := makeCone (i.val.ι ≫ f) b a
    (by apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; exact (sides m z).1)
    (by apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; exact (sides m z).2)
  exact ⟨c,r,by rw [arm,← Category.assoc,s,ha]⟩

/-- On a new simplex it suffices to fill a boundary of cocones on
its first piece. Every face whose first piece grows lies in the boundary. -/
lemma fillPair [C.Quasicategory] (f : K ⟶ C) {n : ℕ} (p : Δ[n+1] ⟶ index K)
    (b : (∂Δ[n+1] : SSet) ⟶ C) (e : K ⊗ (∂Δ[n+1] : SSet) ⟶ ambient (Arr C))
    (h : ValidPair f (∂Δ[n+1].ι ≫ p) b e)
    (initial : let i := (p.app _ (point 0 (n := n)).val).obj 0
      ∀ c : (∂Δ[n+1] : SSet) ⟶ cocones (i.val.ι ≫ f), c ≫ tip _ = b →
        ((i.val : SSet) ◁ c) ≫ arm _ = (i.val.ι ▷ _) ≫ e →
        IsColimit _ (c.app _ (point 0))) :
    ∃ (v : Δ[n+1] ⟶ C) (w : K ⊗ Δ[n+1] ⟶ ambient (Arr C)),
      ∂Δ[n+1].ι ≫ v = b ∧ (K ◁ ∂Δ[n+1].ι) ≫ w = e ∧ ValidPair f p v w := by
  let S := ∂Δ[n+1]
  let i := (p.app _ (point 0 (n := n)).val).obj 0
  let x := SSet.yonedaEquiv p
  have px : p = SSet.yonedaEquiv.symm x := (SSet.yonedaEquiv.symm_apply_apply p).symm
  have ix : i = x.obj 0 := by unfold i; rw [px]; rfl
  have small (m) (z : (Δ[n+1] : SSet).obj m) : i ≤ (p.app _ z).obj 0 := by
    rw [ix,px]
    exact leOfHom (x.map (homOfLE (Fin.zero_le (stdSimplex.asOrderHom z 0))))
  obtain ⟨c,hb,he⟩ := restrictPair h i (fun m z => small m z.val)
  have : (cocones (i.val.ι ≫ f)).Quasicategory := pathsQuasi _ _
  obtain ⟨d,hd⟩ := System.fill c (initial c hb he)
  let j := (i.val : SSet) ◁ d
  let q := Subcomplex.unionProd.isPushout i.val S
  have comm : (i.val.ι ▷ (S : SSet)) ≫ e =
      ((i.val : SSet) ◁ S.ι) ≫ j ≫ arm (i.val.ι ≫ f) := by
    unfold j S
    rw [← Category.assoc,← MonoidalCategory.whiskerLeft_comp,hd,he]
  let a := q.desc _ _ comm
  have l : Subcomplex.unionProd.ι₁ i.val S ≫ a = e := q.inl_desc _ _ _
  have r : Subcomplex.unionProd.ι₂ i.val S ≫ a = j ≫ arm _ := q.inr_desc _ _ _
  obtain ⟨w,hw⟩ := extendAmbient (i.val.unionProd S) a
  have we : (K ◁ S.ι) ≫ w = e := by
    rw [← Subcomplex.unionProd.ι₁_ι i.val S,Category.assoc,hw,l]
  have wa : (i.val.ι ▷ Δ[n+1]) ≫ w = j ≫ arm (i.val.ι ≫ f) := by
    rw [← Subcomplex.unionProd.ι₂_ι i.val S,Category.assoc,hw,r]
  refine ⟨d ≫ tip _,w,by rw [← Category.assoc,hd,hb],we,?_⟩
  intro m z k hk
  by_cases hz : z ∈ S.obj m
  · let u : (S : SSet).obj m := ⟨z,hz⟩
    obtain ⟨v,hv,vs,vt⟩ := h m u k hk
    have a₁ := ConcreteCategory.congr_hom (NatTrans.congr_app we m)
      (show (K ⊗ (S : SSet)).obj m from (k,u))
    have eq : S.ι ≫ d ≫ tip _ = b := by unfold S; rw [← Category.assoc,hd,hb]
    have a₂ := ConcreteCategory.congr_hom (NatTrans.congr_app eq m) u
    exact ⟨v,hv.trans a₁.symm,vs,vt.trans a₂.symm⟩
  · have sur : Function.Surjective (stdSimplex.asOrderHom z) := not_not.mp hz
    obtain ⟨j',hj⟩ := sur 0
    have eq : (p.app _ z).obj 0 = i := by
      rw [ix,px]
      exact congrArg x.obj (le_antisymm (((stdSimplex.asOrderHom z).monotone
        (Fin.zero_le j')).trans hj.le) (Fin.zero_le _))
    rw [eq] at hk
    let u : ((i.val : SSet) ⊗ Δ[n+1]).obj m := (⟨k,hk⟩,z)
    have a₁ := ConcreteCategory.congr_hom (NatTrans.congr_app wa m) u
    have a₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (evaluateLeg_src (i.val.ι ≫ f)) m)
      (j.app _ u)
    have a₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (evaluateLeg_tgt (i.val.ι ≫ f)) m)
      (j.app _ u)
    exact ⟨(evaluateLeg (i.val.ι ≫ f)).app _ (j.app _ u),a₁.symm,a₂,a₃⟩

lemma extendPair [C.Quasicategory] (f : K ⟶ C) (p : T ⟶ index K)
    (S : T.Subcomplex) (all : ∀ z : Vertex T, z ∈ S.obj _)
    (b : (S : SSet) ⟶ C) (e : K ⊗ (S : SSet) ⟶ ambient (Arr C))
    (h : ValidPair f (S.ι ≫ p) b e)
    (init : ∀ (n : ℕ) (x : T _⦋n+1⦌), x ∉ S.obj _ →
      let z : Vertex (S : SSet) :=
        ⟨(SSet.yonedaEquiv.symm x).app _ (point (n := n) 0).val,all _⟩
      let i := (p.app _ z.val).obj 0
      ∀ c : pt ⟶ cocones (i.val.ι ≫ f), c ≫ tip _ = SSet.const z ≫ b →
        ((i.val : SSet) ◁ c) ≫ arm _ =
          (i.val.ι ⊗ₘ SSet.const z) ≫ e → IsColimit _ (c.app _ PUnit.unit)) :
    ∃ (v : T ⟶ C) (w : K ⊗ T ⟶ ambient (Arr C)), S.ι ≫ v = b ∧
      (K ◁ S.ι) ≫ w = e ∧ ValidPair f p v w := by
  let R (m) (x : T.obj m) (y : C.obj m) (u : K.obj m → (ambient (Arr C)).obj m) :=
    (∀ k : K.obj m, k ∈ ((p.app _ x).obj 0).val.obj m →
      ∃ a : (Arr C).obj m, (embed _).app _ a = u k ∧
        (src C).app _ a = f.app _ k ∧ (tgt C).app _ a = y) ∧
    (∀ l : x ∈ S.obj m, y = b.app _ ⟨x,l⟩ ∧ ∀ k, u k = e.app _ (k,⟨x,l⟩))
  suffices ∃ (v : T ⟶ C) (w : K ⊗ T ⟶ ambient (Arr C)), OK R (𝟙 T) v w by
    obtain ⟨v,w,t⟩ := this
    refine ⟨v,w,?_,?_,fun m x => (t m x).1⟩
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
      exact ((t m z.val).2 z.property).1
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
      exact ((t m z.2.val).2 z.2.property).2 z.1
  apply pairCells
  intro n x v w u
  let g := SSet.yonedaEquiv.symm x.val
  by_cases hx : x.val ∈ S.obj _
  · have r : Subcomplex.range g ≤ S := by
      rw [Subcomplex.range_eq_ofSimplex,Subcomplex.ofSimplex_le_iff]
      exact (SSet.yonedaEquiv.apply_symm_apply x.val).symm ▸ hx
    let j := Subcomplex.lift _ r
    refine ⟨j ≫ b,(K ◁ j) ≫ e,?_,?_,fun m z => ⟨h m (j.app _ z),fun _ => ⟨rfl,fun _ => rfl⟩⟩⟩
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
      exact ((u m z).2 (j.app _ z.val).property).1.symm
    · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
      exact (((u m z.2).2 (j.app _ z.2.val).property).2 z.1).symm
  cases n with
  | zero => exact (hx (all _)).elim
  | succ n =>
    have miss {m} (z : (Δ[n+1] : SSet).obj m) (hz : g.app _ z ∈ S.obj m) :
        z ∈ (∂Δ[n+1]).obj m := by
      obtain ⟨l,rfl⟩ := stdSimplex.objEquiv.symm.surjective z
      intro hs
      have : Epi l := SimplexCategory.epi_iff_surjective.mpr hs
      exact hx ((Subcomplex.ofSimplex_le_iff x.val S).mp (by
        rw [← Subcomplex.ofSimplex_map_of_epi l x.val]
        exact (Subcomplex.ofSimplex_le_iff _ S).mpr hz))
    have start := init n x.val hx
    let a : pt ⟶ (∂Δ[n+1] : SSet) := SSet.const (point 0)
    let z : Vertex (S : SSet) := ⟨g.app _ (point 0).val,all _⟩
    let i := (p.app _ z.val).obj 0
    have az : a ≫ ∂Δ[n+1].ι ≫ g = SSet.const z ≫ S.ι := by
      unfold a; rw [const_comp,const_comp]; rfl
    have av : a ≫ v = SSet.const z ≫ b := by
      apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro y
      have l : g.app _ (a.app _ y).val = ((SSet.const (X := pt) z).app m y).val := by
        have e' := ConcreteCategory.congr_hom (NatTrans.congr_app az m) y
        exact e'
      exact (((u m (a.app m y)).2 (by change g.app m (a.app m y).val ∈ S.obj m; rw [l]; exact Subtype.property _)).1).trans
        (congrArg (b.app m) (Subtype.ext l))
    have aw : (i.val.ι ⊗ₘ a) ≫ w = (i.val.ι ⊗ₘ SSet.const (X := pt) z) ≫ e := by
      apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro y
      have l : g.app _ (a.app _ y.2).val = ((SSet.const (X := pt) z).app m y.2).val := by
        have e' := ConcreteCategory.congr_hom (NatTrans.congr_app az m) y.2
        exact e'
      have hv := ((u m (a.app m y.2)).2 (by change g.app m (a.app m y.2).val ∈ S.obj m; rw [l]; exact Subtype.property _)).2 y.1.val
      exact hv.trans (congrArg (fun t : (S : SSet).obj m => e.app _ (y.1.val,t)) (Subtype.ext l))
    have H : ValidPair f (∂Δ[n+1].ι ≫ g ≫ p) v w := fun m y => (u m y).1
    obtain ⟨d,t,k,r,l⟩ := fillPair f (g ≫ p) v w H (by
      intro _ c hc he
      have col := start (a ≫ c) (by erw [Category.assoc,hc,av]) (by
        erw [MonoidalCategory.whiskerLeft_comp,Category.assoc,he,← aw]; rfl)
      change Mot.IsColimit _ (c.app _ (a.app _ PUnit.unit)) at col
      unfold a at col
      rw [constVertex] at col
      exact col)
    refine ⟨d,t,k,r,fun m y => ⟨l m y,?_⟩⟩
    intro hy
    let y' : (∂Δ[n+1] : SSet).obj m := ⟨y,miss y hy⟩
    have v₀ := ConcreteCategory.congr_hom (NatTrans.congr_app k m) y'
    refine ⟨v₀.trans (((u m y').2 hy).1),fun j => ?_⟩
    have w₀ := ConcreteCategory.congr_hom (NatTrans.congr_app r m)
      (show (K ⊗ (∂Δ[n+1] : SSet)).obj m from (j,y'))
    exact w₀.trans (((u m y').2 hy).2 j)

abbrev W (K : SSet.{u}) := (rel K : SSet)
abbrev ρ (K : SSet.{u}) : W K ⟶ index K := (rel K).ι ≫ fst _ _
abbrev G (K C : SSet.{u}) := (pre (ρ K)).app C
abbrev start (f : K ⟶ C) : Mapping (index K) C ⟶ Mapping (W K) C :=
  SSet.const (Named (π K ≫ f))
abbrev Left (f : K ⟶ C) := paths (start f) (G K C)

variable {f : K ⟶ C}

def value (a : T ⟶ Left f) := uncurry (a ≫ base _ _)
def arrows (a : T ⟶ Left f) := Border.swap (a ≫ leg _ _)

lemma valPre (a : T ⟶ Left f) (i : J ⟶ T) :
    value (i ≫ a) = (index K ◁ i) ≫ value a := by
  rw [value,Category.assoc,uncurry_natural_left]; rfl
lemma arrPre (a : T ⟶ Left f) (i : J ⟶ T) :
    arrows (i ≫ a) = ((W K) ◁ i) ≫ arrows a := by
  rw [arrows,Category.assoc,swapLeft]; rfl

lemma leftExt {a b : T ⟶ Left f} (u : value a = value b) (v : arrows a = arrows b) : a = b :=
  over_ext (uncurry_injective u) (swapInj v)

lemma arrSrc (a : T ⟶ Left f) :
    arrows a ≫ src _ = fst _ _ ≫ π K ≫ f := by
  rw [arrows,src,swapEnd]
  change uncurry ((a ≫ leg _ _) ≫ src _) = _
  rw [(endsOf a).1,comp_const,constName,Mot.name,uncurry_natural_left,uncurry_curry]
  rfl

lemma arrTgt (a : T ⟶ Left f) : arrows a ≫ tgt _ = (ρ K ▷ T) ≫ value a := by
  rw [arrows,tgt,swapEnd]
  change uncurry ((a ≫ leg _ _) ≫ tgt _) = _
  rw [(endsOf a).2,uncurry_pre_app]; rfl

lemma makeLeft (v : index K ⊗ T ⟶ C) (w : W K ⊗ T ⟶ Arr C)
    (s : w ≫ src _ = fst _ _ ≫ π K ≫ f) (t : w ≫ tgt _ = (ρ K ▷ T) ≫ v) :
    ∃ a : T ⟶ Left f, value a = v ∧ arrows a = w := by
  obtain ⟨e,rfl⟩ := swapSurj w
  have l : e ≫ src _ = curry v ≫ start f := by
    apply uncurry_injective
    rw [src,← swapEnd,start,comp_const,constName,Mot.name,uncurry_natural_left,uncurry_curry]
    exact s
  have r : e ≫ tgt _ = curry v ≫ G K C := by
    apply uncurry_injective
    rw [tgt,← swapEnd,G,uncurry_pre_app,uncurry_curry]
    exact t
  exact ⟨pack (curry v) e l r,uncurry_curry _,rfl⟩

def rotate (K T : SSet.{u}) : W K ⊗ T ⟶ K ⊗ (index K ⊗ T) :=
  lift (fst _ _ ≫ π K) (ρ K ▷ T)

instance (K T : SSet.{u}) : Mono (rotate K T) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  intro x y h
  exact Prod.ext (Subtype.ext (Prod.ext (congrArg (fun z => z.2.1) h)
    (congrArg Prod.fst h))) (congrArg (fun z => z.2.2) h)

lemma arbitraryExtend {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (a : A ⟶ ambient Y) :
    ∃ e : B ⟶ ambient Y, i ≫ e = a := by
  let j := asIso (Subcomplex.toRange i)
  obtain ⟨b,h⟩ := extendAmbient (Subcomplex.range i) (j.inv ≫ a)
  exact ⟨b,by change (j.hom ≫ (Subcomplex.range i).ι) ≫ _ = _
              rw [Category.assoc,h,j.hom_inv_id_assoc]⟩

lemma encodeLeft (a : T ⟶ Left f) :
    ∃ e : K ⊗ (index K ⊗ T) ⟶ ambient (Arr C),
      rotate K T ≫ e = arrows a ≫ embed _ ∧ ValidPair f (fst _ _) (value a) e := by
  obtain ⟨e,h⟩ := arbitraryExtend (rotate K T) (arrows a ≫ embed _)
  refine ⟨e,h,?_⟩
  intro m z k l
  let u : (W K ⊗ T).obj m := (⟨(z.1,k),Or.inr l⟩,z.2)
  have r := ConcreteCategory.congr_hom (NatTrans.congr_app h m) u
  have s := ConcreteCategory.congr_hom (NatTrans.congr_app (arrSrc a) m) u
  have t := ConcreteCategory.congr_hom (NatTrans.congr_app (arrTgt a) m) u
  exact ⟨(arrows a).app _ u,r.symm,s,t⟩

lemma fromPair (v : index K ⊗ T ⟶ C) (e : K ⊗ (index K ⊗ T) ⟶ ambient (Arr C))
    (h : ValidPair f (fst _ _) v e) :
    ∃ a : T ⟶ Left f, value a = v ∧ rotate K T ≫ e = arrows a ≫ embed _ := by
  have u (m) (z : (W K ⊗ T).obj m) := h m (z.1.val.1,z.2) z.1.val.2
    (z.1.property.elim (fun a => False.elim a) id)
  obtain ⟨w,hw⟩ := decode (rotate K T ≫ e) (fun m z => (u m z).imp fun _ k => k.1)
  have sides (m) (z : (W K ⊗ T).obj m) :
      (src C).app _ (w.app _ z) = f.app _ z.1.val.2 ∧
      (tgt C).app _ (w.app _ z) = v.app _ (z.1.val.1,z.2) := by
    obtain ⟨x,hx,k⟩ := u m z
    have l := ConcreteCategory.congr_hom (NatTrans.congr_app hw m) z
    have eq : w.app _ z = x := embInj (l.trans hx.symm)
    rw [eq]; exact k
  obtain ⟨a,l,r⟩ := makeLeft (f := f) v w
    (by apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; exact (sides m z).1)
    (by apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; exact (sides m z).2)
  exact ⟨a,l,by rw [r,hw]⟩

def spot (z : Vertex (index K)) :
    ((z.obj 0).val : SSet) ⟶ W K where
  app m := ↾fun k => ⟨((SSet.const (X := ((z.obj 0).val : SSet)) z).app _ k,k.val),
    Or.inr k.property⟩
  naturality := by
    intro m n g
    apply ConcreteCategory.hom_ext; intro k
    apply Subtype.ext; apply Prod.ext
    · exact NatTrans.naturality_apply (SSet.const z) g k
    · rfl

def At (a : pt ⟶ Left f) (z : Vertex (index K))
    (c : pt ⟶ cocones ((z.obj 0).val.ι ≫ f)) :=
  c ≫ tip _ = lift (SSet.const z) (𝟙 pt) ≫ value a ∧
    (((z.obj 0).val : SSet) ◁ c) ≫ arm _ =
      (spot z ▷ pt) ≫ arrows a ≫ embed _

def Optimal (a : Vertex (Left f)) :=
  ∀ (z : Vertex (index K)) (c : pt ⟶ cocones ((z.obj 0).val.ι ≫ f)),
    At (SSet.const a) z c → IsColimit _ (c.app _ PUnit.unit)

lemma atPair {a : T ⟶ Left f} {e : K ⊗ (index K ⊗ T) ⟶ ambient (Arr C)}
    (h : rotate K T ≫ e = arrows a ≫ embed _)
    (z : Vertex (index K ⊗ T)) (c : pt ⟶ cocones ((z.1.obj 0).val.ι ≫ f))
    (l : c ≫ tip _ = SSet.const z ≫ value a)
    (r : (((z.1.obj 0).val : SSet) ◁ c) ≫ arm _ =
      ((z.1.obj 0).val.ι ⊗ₘ SSet.const z) ≫ e) :
    At (SSet.const (a.app _ z.2)) z.1 c := by
  rw [← const_comp]
  unfold At
  rw [valPre,arrPre,Category.assoc _ (arrows a),← h,l,r]
  constructor
  · rfl
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro k
    rfl

def overS (K : SSet.{u}) (S : T.Subcomplex) :=
  S.preimage (snd (index K) T)

def enter (K : SSet.{u}) (S : T.Subcomplex) : index K ⊗ (S : SSet) ⟶ (overS K S : SSet) :=
  Subcomplex.lift (index K ◁ S.ι) (by
    intro m y hy
    obtain ⟨z,rfl⟩ := hy
    exact z.2.property)

def leave (K : SSet.{u}) (S : T.Subcomplex) : (overS K S : SSet) ⟶ index K ⊗ (S : SSet) where
  app _m := ↾fun z => (z.val.1,⟨z.val.2,z.property⟩)
  naturality _ _ _ := rfl

lemma extendLeft [C.Quasicategory] (S : T.Subcomplex) (all : ∀ z : Vertex T, z ∈ S.obj _)
    (a : (S : SSet) ⟶ Left f)
    (init : ∀ (n : ℕ) (x : T _⦋n+1⦌), x ∉ S.obj _ →
      Optimal (a.app _ ⟨(SSet.yonedaEquiv.symm x).app _ (point (n := n) 0).val,all _⟩)) :
    ∃ d : T ⟶ Left f, S.ι ≫ d = a := by
  obtain ⟨e,he,h⟩ := encodeLeft a
  let L := overS K S
  let j := leave K S
  have all' : ∀ z : Vertex (index K ⊗ T), z ∈ L.obj _ := fun z => all z.2
  have b : ValidPair f (L.ι ≫ fst _ _) (j ≫ value a) ((K ◁ j) ≫ e) :=
    fun m z => h m (j.app _ z)
  obtain ⟨v,w,hv,hw,u⟩ := extendPair f (fst _ _) L all' _ _ b (by
    intro n x hx z i c l r
    let y := j.app _ z
    have ho : Optimal (a.app _ y.2) := init n x.2 hx
    exact ho y.1 c (atPair he y c
      (by erw [l,← Category.assoc,const_comp])
      (by erw [r,← Category.assoc])))
  obtain ⟨d,l,r⟩ := fromPair v w u
  refine ⟨d,leftExt ?_ ?_⟩
  · rw [valPre,l]
    change enter K S ≫ L.ι ≫ v = _
    rw [hv]; rfl
  · have := monoEmbed (Arr C)
    apply (cancel_mono (embed (Arr C))).mp
    rw [arrPre,Category.assoc,← r,← he]
    change rotate K (S : SSet) ≫ (K ◁ enter K S) ≫ (K ◁ L.ι) ≫ w = _
    rw [hw]; rfl

/-- The section with initial values is initial. To extend a sphere
of arrows out of it, fill a prism relative to both ends and its sides. -/
lemma leftInitial [C.Quasicategory] {x : Vertex (Left f)} (h : Optimal x) :
    ∀ y, Contractible (mappingSpace x y) := by
  intro y n a
  let S := ∂Δ[n]
  let U := (∂Δ[1]).unionProd S
  let q := Subcomplex.unionProd.isPushout ∂Δ[1] S
  let v := a ≫ forgetEndpoints _ _
  let b := SSet.const (X := Δ[n]) x
  let c := SSet.const (X := Δ[n]) y
  have l : (∂Δ[1].ι ▷ (S : SSet)) ≫ uncurry v =
      bd ◁ S.ι ≫ uncurry (pairEnds b c) := by
    rw [← uncurry_pre_app,← uncurry_natural_left,pairPre]
    exact congrArg uncurry ((pairIff _ _ v).mpr (by
      unfold b c; rw [comp_const,comp_const]; exact mem a))
  let d := q.desc _ _ l
  have u : Subcomplex.unionProd.ι₁ ∂Δ[1] S ≫ d = uncurry v := q.inl_desc _ _ _
  have r : Subcomplex.unionProd.ι₂ ∂Δ[1] S ≫ d = uncurry (pairEnds b c) := q.inr_desc _ _ _
  have all (z : Vertex (Δ[1] ⊗ Δ[n])) : z ∈ U.obj _ :=
    Or.inr ⟨by rw [boundary_obj_eq_univ 0 1]; trivial,Set.mem_univ _⟩
  have vl (z : Vertex Δ[n]) :
      d.app _ ⟨(stdSimplex.obj₀Equiv.symm 0,z),all _⟩ = x := by
    rw [pairEnds,uncurry_curry] at r
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app r (Opposite.op ⦋0⦌))
      ((((MotKan.ins Δ[n] 0).app _ z).2,z) : Vertex (bd ⊗ Δ[n]))
    exact eq.trans (constVertex x z)
  obtain ⟨g,hg⟩ := extendLeft U all d (by
    intro m z hz
    have sur : Function.Surjective (stdSimplex.asOrderHom z.1) :=
      Classical.byContradiction fun hh => hz (.inr ⟨hh,Set.mem_univ _⟩)
    obtain ⟨j,hj⟩ := sur 0
    have first : stdSimplex.asOrderHom z.1 0 = 0 :=
      le_antisymm (((stdSimplex.asOrderHom z.1).monotone (Fin.zero_le j)).trans_eq hj) (Fin.zero_le _)
    let w := (SSet.yonedaEquiv.symm z).app _ (point (n := m) 0).val
    have eq : w = (stdSimplex.obj₀Equiv.symm 0,w.2) := by
      apply Prod.ext
      · apply stdSimplex.ext; intro k
        have : k = 0 := by omega
        subst k; exact first
      · rfl
    have dw : d.app _ ⟨w,all w⟩ = x :=
      (congrArg (d.app _ ·) (Subtype.ext eq)).trans (vl w.2)
    rw [dw]; exact h)
  have g₀ : (Δ[1] ◁ S.ι) ≫ g = uncurry v := by
    rw [← Subcomplex.unionProd.ι₁_ι,Category.assoc,hg,u]
  have g₁ : (∂Δ[1].ι ▷ Δ[n]) ≫ g = uncurry (pairEnds b c) := by
    rw [← Subcomplex.unionProd.ι₂_ι,Category.assoc,hg,r]
  have en := (pairIff b c (curry g)).mp (uncurry_injective (by rw [uncurry_pre_app,uncurry_curry,g₁]))
  refine ⟨restrictTo (curry g) en.1 en.2,mapExt ?_⟩
  change S.ι ≫ curry g = v
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry,g₀]

abbrev subs (K : SSet.{u}) (i : FinitePieces K) := i.val
lemma monoSubs (K : SSet.{u}) : Monotone (subs K) := fun _ _ h => h

def turn (K : SSet.{u}) : W K ⟶ (incidence (subs K) (monoSubs K) : SSet) where
  app _m := ↾fun z => ⟨(z.val.2,z.val.1),z.property.elim (fun k => False.elim k) id⟩
  naturality _ _ _ := rfl

lemma constPt {Y : SSet.{u}} (a : pt ⟶ Y) : SSet.const (X := pt) (a.app _ PUnit.unit) = a := by
  rw [← const_comp,show SSet.const (X := pt) PUnit.unit = 𝟙 _ from
    SemiCartesianMonoidalCategory.toUnit_unique _ _,Category.id_comp]

lemma optimal [C.Quasicategory] (f : K ⟶ C)
    (d : ∀ i : FinitePieces K, Vertex (cocones (i.val.ι ≫ f))) (hd : ∀ i, IsColimit _ (d i)) :
    ∃ (r : index K ⟶ C) (x : Vertex (Left f)), Optimal x ∧ x.val.1 = Named r ∧
      ∀ z : Vertex (index K), r.app _ z = apex _ (d (nerveEquiv z)) := by
  let D := pieces (subs K) f (monoSubs K)
  have : ∀ i, (D.F i).Quasicategory := fun i => pathsQuasi _ _
  obtain ⟨s,hs⟩ := D.coherent d hd
  let r := s ≫ tips (subs K) (monoSubs K) f d
  let w := turn K ≫ incidenceLeg (subs K) (monoSubs K) f d s hs
  have srcw : w ≫ src C = π K ≫ f := by
    unfold w
    rw [Category.assoc,incidence_src]; rfl
  have tgtw : w ≫ tgt C = ρ K ≫ r := by
    unfold w
    rw [Category.assoc,incidence_tgt]; rfl
  obtain ⟨a,v,b⟩ := makeLeft (f := f) ((ρ_ _).hom ≫ r) ((ρ_ _).hom ≫ w)
    (by rw [Category.assoc,srcw]; rfl) (by rw [Category.assoc,tgtw]; rfl)
  have named : a ≫ base (start f) (G K C) = Mot.name r := by
    apply uncurry_injective
    rw [Mot.name,uncurry_curry]; exact v
  have tipsEq (z : Vertex (index K)) : r.app _ z = apex _ (d (nerveEquiv z)) := by
    have eq := System.here_vert (s.app _ z)
    exact (congrArg (apex ((subs K ((s.app _ z).x.obj 0)).ι ≫ f)) eq).trans
      (congrArg (fun t : Vertex (index K) => apex _ (d (nerveEquiv t))) (starts _ _ _ _ _ hs z))
  refine ⟨r,a.app _ PUnit.unit,?_,?_,tipsEq⟩
  · intro z c h
    rw [constPt] at h
    let i := z.obj 0
    have va : legAt (subs K) (monoSubs K) f d s hs z i le_rfl = d i := by
      have e := starts _ _ _ _ _ hs z
      suffices ∀ j (l : j = (s.app _ z).x.obj 0) (k : j ≤ (s.app _ z).x.obj 0),
          System.here (s.app _ z) j k = d j from this i (congrArg (fun t : Vertex (index K) => t.obj 0) e.symm) _
      rintro _ rfl k; exact System.here_vert _
    have eq : c = SSet.const (d i) := by
      apply coneExt
      · rw [h.1,v,const_comp]
        change SSet.const z ≫ r = _
        rw [const_comp,tipsEq]; rfl
      · rw [h.2,b]
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro t
        let g := (SimplexCategory.const m.unop ⦋0⦌ 0).op
        have hv := legNat (subs K) (monoSubs K) f d s hs z g i le_rfl
        rw [va] at hv
        exact congrArg (fun u : (D.F i).obj m =>
          (embed (Arr C)).app _ ((evaluateLeg (i.val.ι ≫ f)).app m (t.1,u))) hv.symm
    rw [eq,constVertex]
    exact hd _
  · have k := ConcreteCategory.congr_hom (NatTrans.congr_app named (Opposite.op ⦋0⦌)) PUnit.unit
    exact k

end Assembly
namespace Compose
open MotMappingCopowers MotKan
variable {A B T : SSet.{u}}

lemma paste [B.Quasicategory] (a b d : T ⟶ Tri B)
    (s : a ≫ edgeRestriction B 0 = b ≫ edgeRestriction B 0)
    (k : a ≫ edgeRestriction B 2 = d ≫ edgeRestriction B 0)
    (l : b ≫ edgeRestriction B 2 = d ≫ edgeRestriction B 1) :
    ∃ z : T ⟶ Tri B, z ≫ edgeRestriction B 0 = a ≫ edgeRestriction B 1 ∧
      z ≫ edgeRestriction B 1 = b ≫ edgeRestriction B 1 ∧
      z ≫ edgeRestriction B 2 = d ≫ edgeRestriction B 2 := by
  let X := Mapping T B
  have : InnerFibration (toUnit X) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  let e := (Pointwise.flip T B 2).symm
  obtain ⟨v,h₀,h₁,h₃,_⟩ := lift32 (toUnit X) PUnit.unit (e a) (e b) (e d)
    (by unfold e; rw [face_flip,face_flip,s])
    (by unfold e; rw [face_flip,face_flip,k])
    (by unfold e; rw [face_flip,face_flip,l]) rfl rfl rfl
  refine ⟨Pointwise.flip T B 2 (X.δ 2 v),?_,?_,?_⟩
  all_goals
    apply (Pointwise.flip T B 1).symm.injective
    rw [← face_flip,← face_flip,Equiv.symm_apply_apply]
  · exact (δ_comp_δ_apply (i := 0) (j := 1) (by decide) v).trans (congrArg (X.δ 1) h₀)
  · exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) v).trans (congrArg (X.δ 1) h₁)
  · exact (δ_comp_δ_apply (i := 2) (j := 2) (by decide) v).symm.trans (congrArg (X.δ 2) h₃)

lemma facePost (a : T ⟶ Tri A) (g : A ⟶ B) (i : Fin 3) :
    (a ≫ (ihom Δ[2]).map g) ≫ edgeRestriction B i =
      (a ≫ edgeRestriction A i) ≫ act g := by
  rw [Category.assoc,Category.assoc,edgeRestriction,edgeRestriction,act]
  exact congrArg (a ≫ ·) ((MonoidalClosed.pre (stdSimplex.map (SimplexCategory.δ i))).naturality g)

lemma weakCancel [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (p : A ⟶ B) (q : B ⟶ C) (h : Mot.WeakEquivalence q)
    (k : Mot.WeakEquivalence (p ≫ q)) : Mot.WeakEquivalence p := by
  have v := (weakIso q).mp h
  have u := (weakIso _).mp k
  apply (weakIso p).mpr
  constructor
  · have a := u.1
    rw [compZero] at a
    exact ⟨Function.Injective.of_comp a.1, fun y => by
      obtain ⟨x,hx⟩ := a.2 (mapπ₀ q y)
      exact ⟨x,v.1.1 hx⟩⟩
  intro n x
  have a := u.2 n x
  rw [groupComp] at a
  exact ⟨Function.Injective.of_comp a.1,fun y => by
    obtain ⟨z,hz⟩ := a.2 (onGroup q (n+1) (p.app _ x) y)
    exact ⟨z,(v.2 n _).1 hz⟩⟩

lemma sameDiagonal [B.Quasicategory] {x y : Vertex B} {u v : T ⟶ mappingSpace x y}
    (a b : T ⟶ Tri B)
    (l : a ≫ edgeRestriction B 2 = b ≫ edgeRestriction B 2)
    (r : a ≫ edgeRestriction B 0 = b ≫ edgeRestriction B 0)
    (p : a ≫ edgeRestriction B 1 = u ≫ forgetEndpoints _ _)
    (q : b ≫ edgeRestriction B 1 = v ≫ forgetEndpoints _ _) :
    MotMappingCopowers.Rel u v := by
  refine compareTriangles a b p q r (fst _ _ ≫ a ≫ edgeRestriction B 2) ?_ ?_ ?_ ?_
  · rw [ι₀_fst_assoc]
  · rw [ι₁_fst_assoc,l]
  · rw [Category.assoc,← (faceEnds a).1,p,(mem u).1,comp_const]
  · rw [Category.assoc,← Category.assoc a,(faceEnds a).2.2,Category.assoc]

def Rep (g : A ⟶ B) (x : Vertex B) (z : Vertex A) (b : Vertex (Arr B)) :=
  ∀ y : Vertex A,
    ∃ (e : mappingSpace z y ⟶ mappingSpace x (g.app _ y))
      (v : mappingSpace z y ⟶ Tri B),
      Mot.WeakEquivalence e ∧ v ≫ edgeRestriction B 2 = SSet.const b ∧
      v ≫ edgeRestriction B 0 = forgetEndpoints _ _ ≫ act g ∧
      v ≫ edgeRestriction B 1 = e ≫ forgetEndpoints _ _

lemma initialRep [A.Quasicategory] [B.Quasicategory] (g : A ⟶ B) (x : Vertex B)
    (d : Vertex (paths (SSet.const x) g)) (hd : ∀ y, Contractible (mappingSpace d y)) :
    Rep g x (foot d) (bar d) := by
  intro y
  have e := col x g y d hd
  unfold Mot.MappingUniversal.inc fiberAt at e
  rw [constVertex] at e
  exact e

lemma factor [A.Quasicategory] [B.Quasicategory] (g : A ⟶ B) (x : Vertex B)
    (d : Vertex (paths (SSet.const x) g)) (hd : ∀ y, Contractible (mappingSpace d y))
    (z : Vertex A) (b : Vertex (Arr B))
    (s : SSet.const (X := pt) b ≫ src _ = SSet.const x)
    (t : SSet.const (X := pt) b ≫ tgt _ = SSet.const (g.app _ z)) :
    ∃ (u : Vertex (Arr A)) (v : pt ⟶ Tri B),
      SSet.const (X := pt) u ≫ src A = SSet.const (foot d) ∧
      SSet.const (X := pt) u ≫ tgt A = SSet.const z ∧
      v ≫ edgeRestriction B 2 = SSet.const (bar d) ∧
      v ≫ edgeRestriction B 0 = SSet.const u ≫ act g ∧
      v ≫ edgeRestriction B 1 = SSet.const b := by
  let j := (⊥ : pt.Subcomplex).ι
  let a : pt ⟶ fiberAt (SSet.const x) g z :=
    restrictTo (SSet.const b) (by rw [constVertex]; exact s) t
  obtain ⟨e,v,_,_,l,k,m⟩ := triangleCol j x g d hd z
    (Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.to _)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _) a
    (Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨_,v,by rw [Assembly.constPt]; exact (mem e).1,by rw [Assembly.constPt]; exact (mem e).2,
    l,by rw [Assembly.constPt]; exact k,m⟩

lemma constAny {u : Vertex A} {v : Vertex B} (p : A ⟶ B)
    (h : SSet.const (X := pt) u ≫ p = SSet.const v) (T : SSet.{u}) :
    SSet.const (X := T) u ≫ p = SSet.const v := by
  have w := congrArg (toUnit T ≫ ·) h
  rwa [← Category.assoc,comp_const,comp_const] at w

/-- Factor the given universal arrow through d. Pasting the triangles
compares the resulting map on mapping spaces with the given equivalence. -/
lemma composeRep [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (g : A ⟶ B) (x : Vertex B) (d : Vertex (paths (SSet.const x) g))
    (hd : ∀ y, Contractible (mappingSpace d y)) (l : C ⟶ A) (z : Vertex C)
    (b : Vertex (Arr B))
    (s : SSet.const (X := pt) b ≫ src _ = SSet.const x)
    (t : SSet.const (X := pt) b ≫ tgt _ = SSet.const ((l ≫ g).app _ z))
    (hb : Rep (l ≫ g) x z b) :
    ∃ u : Vertex (Arr A),
      SSet.const (X := pt) u ≫ src A = SSet.const (foot d) ∧
      SSet.const (X := pt) u ≫ tgt A = SSet.const (l.app _ z) ∧
      Rep l (foot d) z u := by
  obtain ⟨u,v,us,ut,v₂,v₀,v₁⟩ := factor g x d hd (l.app _ z) b s t
  refine ⟨u,us,ut,?_⟩
  intro y
  let T := mappingSpace z y
  let a := forgetEndpoints z y
  have asrc : a ≫ src _ = SSet.const z := by
    simpa only [Category.id_comp] using (mem (𝟙 T)).1
  have atgt : a ≫ tgt _ = SSet.const y := by
    simpa only [Category.id_comp] using (mem (𝟙 T)).2
  obtain ⟨w,w₂,w₀⟩ := Comparison.compose (SSet.const (X := T) u) (a ≫ act l)
    (by rw [constAny _ ut,src,ev]; change _ = (a ≫ src C) ≫ l; rw [asrc,const_comp])
  let p : T ⟶ mappingSpace (foot d) (l.app _ y) := restrictTo (w ≫ edgeRestriction A 1)
    (by rw [(faceEnds w).1,w₂,constAny _ us])
    (by rw [(faceEnds w).2.1,w₀,tgt,ev]; change (a ≫ tgt C) ≫ l = _; rw [atgt,const_comp])
  refine ⟨p,w,?_,w₂,w₀,rfl⟩
  obtain ⟨q,h,hq,h₂,h₀,h₁⟩ := initialRep g x d hd (l.app _ y)
  obtain ⟨e,k,he,k₂,k₀,k₁⟩ := hb y
  have : T.KanComplex := mappingKan _ _
  have : (mappingSpace (foot d) (l.app _ y)).KanComplex := mappingKan _ _
  have : (mappingSpace x (g.app _ (l.app _ y))).KanComplex := mappingKan _ _
  apply weakCancel p q hq
  obtain ⟨r,r₀,r₁,r₂⟩ := paste (w ≫ (ihom Δ[2]).map g) k (toUnit T ≫ v)
    (by rw [facePost,w₀,k₀,actComp])
    (by rw [facePost,w₂,Category.assoc (toUnit _),v₀,← Category.assoc (toUnit _),comp_const])
    (by rw [k₂,Category.assoc,v₁,comp_const])
  have rel : MotMappingCopowers.Rel (p ≫ q) e := sameDiagonal (p ≫ h) r
    (by rw [Category.assoc,h₂,comp_const,r₂,Category.assoc,v₂,comp_const])
    (by rw [Category.assoc,h₀,r₀,facePost]; rfl)
    (by rw [Category.assoc,h₁,Category.assoc])
    (r₁.trans k₁)
  exact (weakIso _).mpr ((moveIso rel).mpr ((weakIso _).mp he))

open Cover Assembly
lemma preDiag (j : J ⟶ K) (C : SSet.{u}) :
    diagonal K C ≫ (pre j).app C = diagonal J C := by
  rw [diagonal,diagonal,curry_pre_app]; rfl

lemma pulledRep [C.Quasicategory] (f : K ⟶ C) (c : Vertex (cocones f))
    (hc : IsColimit f c) :
    Rep (diagonal (index K) C ≫ G K C) (Named (π K ≫ f)) (apex f c)
      ((act ((pre (π K)).app C)).app _ c.val.2) := by
  unfold G
  rw [preDiag]
  intro y
  obtain ⟨e,v,he,l,k,m⟩ := (MotMapping.universalMaps f y).1 c hc
  let q := pull (π K) f y
  let p := (pre (π K)).app C
  have : (mappingSpace (apex f c) y).KanComplex := mappingKan _ _
  have : (mappingSpace (Named f) ((diagonal K C).app _ y)).KanComplex := mappingKan _ _
  have : (mappingSpace (Named (π K ≫ f)) ((diagonal (W K) C).app _ y)).KanComplex := mappingKan _ _
  refine ⟨e ≫ q,v ≫ (ihom Δ[2]).map p,?_,?_,?_,?_⟩
  · exact (weakIso _).mpr (((weakIso _).mp he).comp ((weakIso _).mp (cofinal f y)))
  · rw [facePost,l,const_comp]
  · rw [facePost,k,actComp]
    unfold p
    rw [preDiag]
  · rw [facePost,m]; rfl

lemma finish [C.Quasicategory] (r : J ⟶ C) (z : Vertex C) (u : Vertex (Arr (Mapping J C)))
    (l : SSet.const (X := pt) u ≫ src _ = SSet.const (Named r))
    (k : SSet.const (X := pt) u ≫ tgt _ = SSet.const ((diagonal J C).app _ z))
    (h : Rep (diagonal J C) (Named r) z u) :
    ∃ t, IsColimit r t ∧ apex r t = z := by
  have s : SSet.const (X := pt) u ≫ src _ = SSet.const z ≫ fixedDiagram r := by
    rw [l,show fixedDiagram r = SSet.const (Named r) from (constName C r).symm,comp_const]
  let a : pt ⟶ cocones r := pack (SSet.const z) (SSet.const u) s (by rw [k,const_comp])
  let t : Vertex (cocones r) := a.app _ PUnit.unit
  have eq : apex r t = z := constVertex (A := pt) z (PUnit.unit : Vertex pt)
  refine ⟨t,(MotMappingExistence.isColimit_iff r t).mpr ?_,eq⟩
  unfold MotMappingExistence.RepresentsCocones
  rw [eq,show t.val.2 = u from constVertex (A := pt) u (PUnit.unit : Vertex pt)]
  exact h

lemma assembled [C.Quasicategory] (f : K ⟶ C) (c : Vertex (cocones f))
    (hc : IsColimit f c) (r : index K ⟶ C) (d : Vertex (Left f))
    (hd : Optimal d) (hr : d.val.1 = Named r) :
    ∃ t, IsColimit r t ∧ apex r t = apex f c := by
  let p := (pre (π K)).app C
  let b := (act p).app _ c.val.2
  have h := barEnds c pt
  have s : SSet.const (X := pt) b ≫ src _ = SSet.const (Named (π K ≫ f)) := by
    unfold b
    rw [← const_comp,src,ev]
    change (SSet.const (bar c) ≫ src _) ≫ p = _
    rw [h.1]
    change (SSet.const (apex f c) ≫ fixedDiagram f) ≫ (pre (π K)).app C = _
    rw [show fixedDiagram f = SSet.const (Named f) from (constName C f).symm,
      comp_const,const_comp,preNamed]
  have t : SSet.const (X := pt) b ≫ tgt _ =
      SSet.const ((diagonal (index K) C ≫ G K C).app _ (apex f c)) := by
    unfold b G
    rw [← const_comp,tgt,ev,preDiag]
    change (SSet.const (bar c) ≫ tgt _) ≫ p = _
    rw [h.2,Category.assoc]
    unfold p
    rw [preDiag,const_comp]; rfl
  obtain ⟨u,l,k,v⟩ := composeRep (G K C) (Named (π K ≫ f)) d (leftInitial hd)
    (diagonal (index K) C) (apex f c) b s t (pulledRep f c hc)
  change foot d = Named r at hr
  rw [hr] at l v
  exact finish r _ u l k v

end Compose

theorem assemble : Mot.CompactAssembly.Expected.assemble.{u} := by
  intro B _ C K _ f c hc P d hd
  have : Spaces.{u}.Quasicategory := MotMapping.spaces.1
  have : C.Quasicategory := MotMapping.exponentials.2 _ _
  obtain ⟨r,x,hx,hr,k⟩ := Assembly.optimal f d hd
  exact ⟨r,k,Compose.assembled f c hc r x hx hr⟩

end GeoVolumeTwo.MotCompactAssembly
