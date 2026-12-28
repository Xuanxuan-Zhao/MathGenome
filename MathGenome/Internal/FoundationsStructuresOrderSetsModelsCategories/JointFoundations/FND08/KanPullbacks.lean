import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.EdgeCategory
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanProduct
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanPullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

open CategoryTheory Limits SSet Specs.JointFoundations.FND08 HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08
universe u
namespace KanProof
variable {P A V W : SSet.{u}} {q : V ⟶ W}

lemma fill (hq : IsKanFibration q) {n : ℕ} (i : Fin (n+2))
    (b : W _⦋n+1⦌) (s : Fin (n+2) → V _⦋n⦌)
    (hc : horn.IsCompatible (i := i) (fun j _ => yonedaEquiv.symm (s j)))
    (he : ∀ j, j ≠ i → q.app _ (s j) = W.δ j b) :
    ∃ t : V _⦋n+1⦌, (∀ j, j ≠ i → V.δ j t = s j) ∧ q.app _ t = b := by
  have := (kanFibration_iff_fibration q).mp hq
  obtain ⟨φ, h, e⟩ := hc.exists_lift q (yonedaEquiv.symm b) (by
    intro j hj
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← he j hj, yonedaEquiv_symm_comp])
  refine ⟨yonedaEquiv φ, ?_, ?_⟩
  · intro j hj
    rw [← stdSimplex.yonedaEquiv_δ_comp, h j hj, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, e, Equiv.apply_symm_apply]

lemma liftEnd (hq : IsKanFibration q) {a : W _⦋0⦌} {v : V _⦋0⦌}
    (e : Edge a (q.app _ v)) :
    ∃ (u : V _⦋0⦌) (d : Edge u v), q.app _ d.edge = e.edge := by
  obtain ⟨t,h,k⟩ := fill hq 1 e.edge (fun _ => v) (by simp) (by
    intro j hj
    fin_cases j
    · exact e.tgt_eq.symm
    · contradiction)
  exact ⟨_, Edge.mk t rfl (h 0 (by decide)), k⟩

/-- The edge-category triangle criterion gives one inner horn to lift. -/
lemma adjust [KanComplex W] (hq : IsKanFibration q) {u v : V _⦋0⦌}
    (d : Edge u v) (e : Edge (q.app _ u) (q.app _ v))
    (he : edgeClass (d.map q) = edgeClass e) :
    ∃ d' : Edge u v, q.app _ d'.edge = e.edge := by
  obtain ⟨c⟩ := (EdgeProof.triangle (.id _) (d.map q) e).mpr (by
    rw [edgeTheory.unit, Category.id_comp, he])
  let s : Fin 3 → V _⦋1⦌ := fun j => if j = 0 then d.edge else (Edge.id u).edge
  obtain ⟨t,h,k⟩ := fill hq 1 c.simplex s (by
    rw [horn.isCompatible_iff]
    intro j l hj hl h
    fin_cases j <;> fin_cases l <;> try (exfalso; revert h hl hj; decide)
    change stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm d.edge =
      stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm (Edge.id u).edge
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
      Edge.src_eq, Edge.tgt_eq]) (by
    intro j hj
    fin_cases j
    · exact c.d₀.symm
    · contradiction
    · exact (congrArg Edge.edge (Edge.map_id u q)).trans c.d₂.symm)
  have h₀ : V.δ 0 t = d.edge := h 0 (by decide)
  have h₂ : V.δ 2 t = (Edge.id u).edge := h 2 (by decide)
  refine ⟨Edge.mk (V.δ 1 t) ?_ ?_, ?_⟩
  · have a : V.δ 1 (V.δ 2 t) = V.δ 1 (V.δ 1 t) :=
      ConcreteCategory.congr_hom (V.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl) t
    rw [← a, h₂, Edge.src_eq]
  · have a : V.δ 0 (V.δ 1 t) = V.δ 0 (V.δ 0 t) :=
      ConcreteCategory.congr_hom (V.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl) t
    rw [a, h₀, Edge.tgt_eq]
  · change q.app _ (V.δ 1 t) = _
    rw [δ_naturality_apply, k, c.d₁]

variable [KanComplex W] [KanComplex A] [KanComplex V]
    {l : P ⟶ A} {r : P ⟶ V} {f : A ⟶ W}

lemma commute {a b c d : W _⦋0⦌} (i : Edge a b) (j : Edge c d)
    (h : a = c) (k : b = d) (e : i.edge = j.edge) :
    edgeClass i ≫ eqToHom (congrArg vertex k) =
      eqToHom (congrArg vertex h) ≫ edgeClass j := by
  subst c d
  rw [Edge.ext e]
  simp

omit [KanComplex V] in
lemma strictify (hq : IsKanFibration q) {a b : W _⦋0⦌} {c d : V _⦋0⦌}
    (i : Edge a b) (j : Edge c d)
    (h : a = q.app _ c) (k : b = q.app _ d)
    (e : edgeClass i ≫ eqToHom (congrArg vertex k) =
      eqToHom (congrArg vertex h) ≫ edgeClass (j.map q)) :
    ∃ j' : Edge c d, q.app _ j'.edge = i.edge := by
  subst a b
  simp at e
  exact adjust hq j i e.symm

lemma backward (T : EdgeTheory.{u}) (h : IsPullback l r f q) (hq : IsKanFibration q)
    (x y : P _⦋0⦌) (e : KanTriple.related T (pointTriple h x) (pointTriple h y)) :
    π₀.mk x = π₀.mk y := by
  obtain ⟨i,j,e⟩ := e
  obtain ⟨i,rfl⟩ := EdgeProof.surj i
  obtain ⟨j,rfl⟩ := EdgeProof.surj j
  rw [T.push_class, T.push_class] at e
  obtain ⟨j',ej⟩ := strictify hq (i.map f) j
    (ConcreteCategory.congr_hom (NatTrans.congr_app h.w _) x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h.w _) y) e
  obtain ⟨z,hz,kz⟩ := Types.exists_of_isPullback
    (h.map ((evaluation _ (Type u)).obj (Opposite.op ⦋1⦌))) i.edge j'.edge ej.symm
  change l.app _ z = i.edge at hz
  change r.app _ z = j'.edge at kz
  apply π₀.sound
  refine Edge.mk z ?_ ?_
  · apply Types.ext_of_isPullback (h.map ((evaluation _ (Type u)).obj (Opposite.op ⦋0⦌)))
    · exact (δ_naturality_apply l 1 z).trans ((congrArg (A.δ 1) hz).trans i.src_eq)
    · exact (δ_naturality_apply r 1 z).trans ((congrArg (V.δ 1) kz).trans j'.src_eq)
  · apply Types.ext_of_isPullback (h.map ((evaluation _ (Type u)).obj (Opposite.op ⦋0⦌)))
    · exact (δ_naturality_apply l 0 z).trans ((congrArg (A.δ 0) hz).trans i.tgt_eq)
    · exact (δ_naturality_apply r 0 z).trans ((congrArg (V.δ 0) kz).trans j'.tgt_eq)

section
variable (T : EdgeTheory.{u})

lemma trans {x y z : KanTriple f q} (a : KanTriple.related T x y)
    (b : KanTriple.related T y z) : KanTriple.related T x z := by
  obtain ⟨i,j,e⟩ := a
  obtain ⟨i',j',e'⟩ := b
  refine ⟨i ≫ i', j ≫ j', ?_⟩
  rw [T.push_comp, T.push_comp, Category.assoc, e', ← Category.assoc, e, Category.assoc]

lemma symm {x y : KanTriple f q} (a : KanTriple.related T x y) :
    KanTriple.related T y x := by
  obtain ⟨i,j,e⟩ := a
  have := T.groupoid i
  have := T.groupoid j
  refine ⟨inv i, inv j, ?_⟩
  have c : T.push f (inv i) ≫ T.push f i = 𝟙 _ := by
    rw [← T.push_comp, IsIso.inv_hom_id, T.push_id]
  have d : T.push q j ≫ T.push q (inv j) = 𝟙 _ := by
    rw [← T.push_comp, IsIso.hom_inv_id, T.push_id]
  rw [← Category.id_comp y.arrow, ← c, Category.assoc _ _ y.arrow, e,
    Category.assoc, Category.assoc, d, Category.comp_id]

end

lemma forward (T : EdgeTheory.{u}) (h : IsPullback l r f q)
    (x y : P _⦋0⦌) (e : π₀.mk x = π₀.mk y) :
    KanTriple.related T (pointTriple h x) (pointTriple h y) := by
  rw [π₀.mk_eq_mk_iff] at e
  induction e with
  | rel x y d =>
    obtain ⟨d⟩ := d
    refine ⟨edgeClass (d.map l), edgeClass (d.map r), ?_⟩
    dsimp only [pointTriple]
    rw [T.push_class, T.push_class]
    exact commute ((d.map l).map f) ((d.map r).map q) (ConcreteCategory.congr_hom (NatTrans.congr_app h.w _) x)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h.w _) y)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h.w _) d.edge)
  | refl x =>
    refine ⟨𝟙 _, 𝟙 _, ?_⟩
    rw [T.push_id, T.push_id, Category.id_comp, Category.comp_id]
  | trans _ _ _ _ _ a b => exact trans T a b
  | symm _ _ _ a => exact symm T a

lemma coverAux (T : EdgeTheory.{u}) (a : A _⦋0⦌) (v : V _⦋0⦌)
    (e : Edge (f.app _ a) (q.app _ v)) (b : A _⦋0⦌) (u : V _⦋0⦌)
    (k : f.app _ b = q.app _ u) (d : Edge u v) (hb : b = a)
    (hd : q.app _ d.edge = e.edge) :
    KanTriple.related T (f := f) (q := q)
      ⟨b,u,eqToHom (congrArg vertex k)⟩ ⟨a,v,edgeClass e⟩ := by
  subst b
  refine ⟨𝟙 _, edgeClass d, ?_⟩
  dsimp
  rw [T.push_id, Category.id_comp, T.push_class]
  simpa using commute e (d.map q) k rfl hd.symm

end KanProof
open KanProof
theorem kanPullbackComponents : Specs.JointFoundations.FND08.kanPullbackComponents.{u} := by
  intro T P A V W _ _ _ l r f q h hq
  refine ⟨?_, fun x y => ⟨forward T h x y, backward T h hq x y⟩⟩
  rintro ⟨a,v,e⟩
  obtain ⟨e,rfl⟩ := EdgeProof.surj e
  obtain ⟨u,d,hd⟩ := liftEnd hq e
  have k : f.app _ a = q.app _ u := by
    rw [← e.src_eq, ← hd, ← δ_naturality_apply, d.src_eq]
  obtain ⟨x,hx,kx⟩ := Types.exists_of_isPullback
    (h.map ((evaluation _ (Type u)).obj (Opposite.op ⦋0⦌))) a u k
  change r.app _ x = u at kx
  change l.app _ x = a at hx
  subst u
  exact ⟨x, coverAux T a v e (l.app _ x) (r.app _ x) (ConcreteCategory.congr_hom (NatTrans.congr_app h.w _) x)
    d hx hd⟩
namespace KanProof
variable {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] {f g : X ⟶ Y}

def vert (H : SimplicialObject.Homotopy f g) (x : X _⦋0⦌) :
    Edge (f.app _ x) (g.app _ x) :=
  Edge.mk (H.h (n := 0) 0 x)
    (ConcreteCategory.congr_hom (H.h_last_comp_δ_last 0) x)
    (ConcreteCategory.congr_hom (H.h_zero_comp_δ_zero 0) x)

omit [KanComplex X] in
lemma prism (H : SimplicialObject.Homotopy f g) {x y : X _⦋0⦌} (d : Edge x y) :
    edgeClass (d.map f) ≫ edgeClass (vert H y) =
      edgeClass (vert H x) ≫ edgeClass (d.map g) := by
  have a : Y.δ 2 (H.h (n := 1) 1 d.edge) = (d.map f).edge :=
    ConcreteCategory.congr_hom (H.h_last_comp_δ_last 1) d.edge
  have b : Y.δ 0 (H.h (n := 1) 1 d.edge) = (vert H y).edge := by
    change _ = H.h (n := 0) 0 y
    conv_rhs => rw [← d.tgt_eq]
    exact ConcreteCategory.congr_hom (H.h_succ_comp_δ_castSucc_of_lt
      (n := 0) 0 0 le_rfl) d.edge
  have c : Y.δ 2 (H.h (n := 1) 0 d.edge) = (vert H x).edge := by
    change _ = H.h (n := 0) 0 x
    conv_rhs => rw [← d.src_eq]
    exact ConcreteCategory.congr_hom (H.h_castSucc_comp_δ_succ_of_lt
      (n := 0) 1 0 (by decide)) d.edge
  have k : Y.δ 0 (H.h (n := 1) 0 d.edge) = (d.map g).edge :=
    ConcreteCategory.congr_hom (H.h_zero_comp_δ_zero 1) d.edge
  have m : Y.δ 1 (H.h (n := 1) 1 d.edge) = Y.δ 1 (H.h (n := 1) 0 d.edge) :=
    ConcreteCategory.congr_hom (H.h_succ_comp_δ_castSucc_succ (n := 0) 0) d.edge
  let t := H.h (n := 1) 1 d.edge
  have s : Y.δ 1 (Y.δ 1 t) = f.app _ x := by
    have e : Y.δ 1 (Y.δ 2 t) = Y.δ 1 (Y.δ 1 t) :=
      ConcreteCategory.congr_hom (Y.δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl) t
    rw [← e, show Y.δ 2 t = _ from a, Edge.src_eq]
  have r : Y.δ 0 (Y.δ 1 t) = g.app _ y := by
    have e : Y.δ 0 (Y.δ 1 t) = Y.δ 0 (Y.δ 0 t) :=
      ConcreteCategory.congr_hom (Y.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl) t
    rw [e, show Y.δ 0 t = _ from b, Edge.tgt_eq]
  let z := Edge.mk (Y.δ 1 t) s r
  exact ((EdgeProof.triangle _ _ z).mp ⟨Edge.CompStruct.mk t a b rfl⟩).trans
    ((EdgeProof.triangle _ _ z).mp ⟨Edge.CompStruct.mk _ c k m.symm⟩).symm

lemma homIso (T : EdgeTheory.{u}) (h : SimpliciallyHomotopic f g) :
    Nonempty (T.map f ≅ T.map g) := by
  induction h with
  | refl => exact ⟨Iso.refl _⟩
  | symm _ _ _ h => exact ⟨h.some.symm⟩
  | trans _ _ _ _ _ h k => exact ⟨h.some ≪≫ k.some⟩
  | rel f g h =>
    let H := h.some.toSimplicialObjectHomotopy
    refine ⟨NatIso.ofComponents (fun x => @asIso _ _ _ _ _ (T.groupoid (edgeClass (vert H x.pt)))) ?_⟩
    rintro ⟨x⟩ ⟨y⟩ i
    obtain ⟨d,rfl⟩ := EdgeProof.surj (x := x) (y := y) i
    change T.push f (edgeClass d) ≫ edgeClass (vert H y) =
      edgeClass (vert H x) ≫ T.push g (edgeClass d)
    rw [T.push_class, T.push_class, prism]

lemma equiv (T : EdgeTheory.{u}) (hf : SimplicialHomotopyEquivalence f) :
    (T.map f).IsEquivalence := by
  obtain ⟨g,h,k⟩ := hf
  have c {U D : SSet.{u}} [KanComplex U] [KanComplex D] (a : U ⟶ D) (b : D ⟶ U)
      (e : SimpliciallyHomotopic (a ≫ b) (𝟙 U)) : Nonempty (T.map a ⋙ T.map b ≅ 𝟭 _) := by
    have w : T.map (a ≫ b) = T.map a ⋙ T.map b :=
      CategoryTheory.Functor.ext (fun _ => rfl) (by
        intro x y i
        change _ = 𝟙 _ ≫ (T.map a ⋙ T.map b).map i ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
        exact T.composite a b (x := x.pt) (y := y.pt) i)
    have j : T.map (𝟙 U) = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun _ => rfl) (by
        intro x y i
        change _ = 𝟙 _ ≫ i ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
        exact T.identity (x := x.pt) (y := y.pt) i)
    rw [← w, ← j]
    exact homIso T e
  obtain ⟨s,t,u⟩ := (hasQuasiInverse_iff _).mp
    (show HasQuasiInverse (T.map f) from ⟨⟨T.map g,(c f g h).some.symm,(c g f k).some⟩⟩)
  exact ⟨t,s,u⟩
end KanProof
namespace KanProof
variable {A V W A' V' W' P P' : SSet.{u}} [KanComplex A] [KanComplex V] [KanComplex W]
  [KanComplex A'] [KanComplex V'] [KanComplex W']
  {f : A ⟶ W} {q : V ⟶ W} {f' : A' ⟶ W'} {q' : V' ⟶ W'}
  (T : EdgeTheory.{u})

lemma full {a : A ⟶ A'} (ha : (T.map a).IsEquivalence) {x y : A _⦋0⦌}
    (i : vertex (a.app _ x) ⟶ vertex (a.app _ y)) :
    ∃ j : vertex x ⟶ vertex y, T.push a j = i :=
  ⟨(T.map a).preimage (X := vertex x) (Y := vertex y) i,
    (T.map a).map_preimage (X := vertex x) (Y := vertex y) i⟩
variable {l : P ⟶ A} {r : P ⟶ V}

def point (e : l ≫ f = r ≫ q) (x : P _⦋0⦌) : KanTriple f q :=
  ⟨l.app _ x, r.app _ x, eqToHom (congrArg (vertex (X := W))
    (ConcreteCategory.congr_hom (NatTrans.congr_app e _) x))⟩

/-- Keep only the two conditions needed to transfer the classification through a diagram map. -/
def classifies (l : P ⟶ A) (r : P ⟶ V) (f : A ⟶ W) (q : V ⟶ W) : Prop :=
  ∃ e : l ≫ f = r ≫ q,
    (∀ t : KanTriple f q, ∃ x, KanTriple.related T (point e x) t) ∧
    (∀ x y, KanTriple.related T (point e x) (point e y) → π₀.mk x = π₀.mk y)

lemma pushEq (w : W ⟶ W') {x y : W _⦋0⦌} (h : x = y) :
    T.push w (eqToHom (congrArg vertex h)) =
    eqToHom (congrArg vertex (congrArg (w.app _) h)) := by
  subst y
  exact T.push_id w x

/-- Fullness lifts the middle arrow and faithfulness reflects the compatibility square. -/
lemma post (h : classifies T l r f q) (w : W ⟶ W') (hw : (T.map w).IsEquivalence) :
    classifies T l r (f ≫ w) (q ≫ w) := by
  obtain ⟨e,s,k⟩ := h
  have e' : l ≫ f ≫ w = r ≫ q ≫ w := by rw [← Category.assoc,e,Category.assoc]
  have eq (x : P _⦋0⦌) : T.push w (point e x).arrow = (point e' x).arrow :=
    pushEq T w (x := f.app _ (l.app _ x)) (y := q.app _ (r.app _ x)) (ConcreteCategory.congr_hom (NatTrans.congr_app e _) x)
  refine ⟨e',?_,?_⟩
  · rintro ⟨a,v,b⟩
    obtain ⟨b',hb⟩ := full T hw (x := f.app _ a) (y := q.app _ v) b
    obtain ⟨x,i,j,hij⟩ := s ⟨a,v,b'⟩
    refine ⟨x,i,j,?_⟩
    have z := congrArg (T.push w) hij
    rw [T.push_comp, T.push_comp, eq] at z
    dsimp only [point] at z ⊢
    erw [T.composite,T.composite,← hb]
    exact z
  · rintro x y ⟨i,j,hij⟩
    refine k x y ⟨i,j,?_⟩
    apply (T.map w).map_injective
    change T.push w _ = T.push w _
    rw [T.push_comp,T.push_comp,eq,eq]
    rw [T.composite,T.composite] at hij
    exact hij

/-- Transport the arrow along chosen isomorphisms of both endpoints. -/
lemma ends (a : A ⟶ A') (v : V ⟶ V') (ha : (T.map a).IsEquivalence)
    (hv : (T.map v).IsEquivalence) (h : classifies T l r (a ≫ f') (v ≫ q')) :
    classifies T (l ≫ a) (r ≫ v) f' q' := by
  obtain ⟨e,s,k⟩ := h
  have e' : (l ≫ a) ≫ f' = (r ≫ v) ≫ q' := by rw [Category.assoc,Category.assoc,e]
  refine ⟨e',?_,?_⟩
  · intro t
    let b := (T.map a).objPreimage (vertex t.a)
    let c := (T.map v).objPreimage (vertex t.v)
    let i : vertex (a.app _ b.pt) ⟶ vertex t.a := ((T.map a).objObjPreimageIso _).hom
    let j : vertex (v.app _ c.pt) ⟶ vertex t.v := ((T.map v).objObjPreimageIso _).hom
    have := T.groupoid (T.push q' j)
    let d := T.push f' i ≫ t.arrow ≫ inv (T.push q' j)
    obtain ⟨x,m,n,hm⟩ := s ⟨b.pt,c.pt,d⟩
    rw [T.composite,T.composite] at hm
    refine ⟨x, trans T (y := ⟨a.app _ b.pt,v.app _ c.pt,d⟩)
      ⟨T.push a m,T.push v n,hm⟩ ⟨i,j,?_⟩⟩
    simp [d]
  · rintro x y ⟨i,j,hij⟩
    obtain ⟨m,hm⟩ := full T ha (x := l.app _ x) (y := l.app _ y) i
    obtain ⟨n,hn⟩ := full T hv (x := r.app _ x) (y := r.app _ y) j
    refine k x y ⟨m,n,?_⟩
    dsimp only [point]
    rw [T.composite,T.composite,hm,hn]
    exact hij

lemma comparison {l' : P' ⟶ A'} {r' : P' ⟶ V'}
    (h : IsPullback l r f q) (h' : IsPullback l' r' f' q')
    (hq : IsKanFibration q) (hq' : IsKanFibration q')
    (a : A ⟶ A') (v : V ⟶ V') (w : W ⟶ W') (p : P ⟶ P')
    (ef : f ≫ w = a ≫ f') (eq : q ≫ w = v ≫ q') (el : p ≫ l' = l ≫ a)
    (er : p ≫ r' = r ≫ v)
    (ha : SimplicialHomotopyEquivalence a) (hv : SimplicialHomotopyEquivalence v)
    (hw : SimplicialHomotopyEquivalence w) :
    (∀ y, ∃ x, π₀.mk (p.app _ x) = π₀.mk y) ∧
    (∀ x y, π₀.mk (p.app _ x) = π₀.mk (p.app _ y) → π₀.mk x = π₀.mk y) := by
  let U := edgeTheory.{u}
  have c : classifies U l r f q :=
    ⟨h.w,(kanPullbackComponents U h hq).1,backward U h hq⟩
  have b := post U c w (equiv U hw)
  rw [ef,eq] at b
  have d := ends U a v (equiv U ha) (equiv U hv) b
  rw [← el,← er] at d
  obtain ⟨e,s,k⟩ := d
  constructor
  · intro y
    obtain ⟨x,hx⟩ := s (pointTriple h' y)
    exact ⟨x,backward U h' hq' _ _ hx⟩
  · intro x y he
    exact k x y (forward U h' _ _ he)
end KanProof

namespace KanProof
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
variable {X Y Z : SSet.{u}} {f g : X ⟶ Y}

def makeHom (H : X ⊗ Δ[1] ⟶ Y) (a : ι₀ ≫ H = f) (b : ι₁ ≫ H = g) :
    SSet.Homotopy f g where
  h := H
  h₀ := a
  h₁ := b
  rel := by
    ext n x
    exact False.elim x.1.property

lemma powerHom (Z : SSet.{u}) (h : SimpliciallyHomotopic f g) :
    SimpliciallyHomotopic ((ihom Z).map f) ((ihom Z).map g) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k
  | rel f g h =>
    obtain ⟨H⟩ := h
    let D := (ihom Z).obj X
    let ev : Z ⊗ D ⟶ X := uncurry (𝟙 D)
    refine .rel _ _ ⟨makeHom (curry ((α_ Z D Δ[1]).inv ≫ ev ▷ Δ[1] ≫ H.h)) ?_ ?_⟩
    · apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry]
      have e : (ihom Z).map f = 𝟙 D ≫ (ihom Z).map f := (Category.id_comp _).symm
      rw [e,uncurry_natural_right]
      conv_rhs => rw [← H.h₀]
      rfl
    · apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry]
      have e : (ihom Z).map g = 𝟙 D ≫ (ihom Z).map g := (Category.id_comp _).symm
      rw [e,uncurry_natural_right]
      conv_rhs => rw [← H.h₁]
      rfl

lemma powerEquiv (Z : SSet.{u}) (h : SimplicialHomotopyEquivalence f) :
    SimplicialHomotopyEquivalence ((ihom Z).map f) := by
  obtain ⟨k,h,j⟩ := h
  refine ⟨(ihom Z).map k,?_,?_⟩
  · simpa only [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using powerHom Z h
  · simpa only [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using powerHom Z j

def encode (f : X ⟶ Y) : ((ihom X).obj Y) _⦋0⦌ :=
  yonedaEquiv (curry (fst X Δ[0] ≫ f))

def sectionZero (X : SSet.{u}) : X ⟶ X ⊗ Δ[0] :=
  lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)

def decode (x : ((ihom X).obj Y) _⦋0⦌) : X ⟶ Y :=
  sectionZero X ≫ uncurry (yonedaEquiv.symm x)

lemma decode_encode (f : X ⟶ Y) : decode (encode f) = f := by
  unfold decode encode
  rw [Equiv.symm_apply_apply, uncurry_curry]
  rfl

lemma encode_decode (x : ((ihom X).obj Y) _⦋0⦌) : encode (decode x) = x := by
  have e : fst X Δ[0] ≫ sectionZero X = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · exact stdSimplex.ext₀
  unfold encode decode
  rw [← Category.assoc,e,Category.id_comp,curry_uncurry,Equiv.apply_symm_apply]

lemma encode_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    encode (f ≫ g) = ((ihom X).map g).app _ (encode f) := by
  apply yonedaEquiv.symm.injective
  unfold encode
  rw [← yonedaEquiv_symm_comp,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_natural_right,uncurry_curry,uncurry_curry,Category.assoc]

lemma decodeHom (x y : ((ihom X).obj Y) _⦋0⦌) (h : π₀.mk x = π₀.mk y) :
    SimpliciallyHomotopic (decode x) (decode y) := by
  rw [π₀.mk_eq_mk_iff] at h
  induction h with
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h k => exact .trans _ _ _ h k
  | rel x y h =>
    obtain ⟨e⟩ := h
    refine .rel _ _ ⟨makeHom (uncurry (yonedaEquiv.symm e.edge)) ?_ ?_⟩
    · unfold decode
      conv_rhs => rw [← e.src_eq, ← stdSimplex.δ_comp_yonedaEquiv_symm,uncurry_natural_left]
      rw [← Category.assoc]
      have h₀ : sectionZero X ≫ X ◁ stdSimplex.δ (1 : Fin 2) = ι₀ := by
        ext n x
        all_goals rfl
      rw [h₀]
    · unfold decode
      conv_rhs => rw [← e.tgt_eq, ← stdSimplex.δ_comp_yonedaEquiv_symm,uncurry_natural_left]
      rw [← Category.assoc]
      have h₁ : sectionZero X ≫ X ◁ stdSimplex.δ (0 : Fin 2) = ι₁ := by
        ext n x
        all_goals rfl
      rw [h₁]

lemma encode_pre (f : X ⟶ Y) (g : Y ⟶ Z) :
    encode (f ≫ g) = ((pre f).app Z).app _ (encode g) := by
  apply yonedaEquiv.symm.injective
  unfold encode
  rw [← yonedaEquiv_symm_comp,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_pre_app,uncurry_curry,uncurry_curry]
  rfl

/-- Test on the target to obtain a right inverse, then use injectivity on the source. -/
lemma detect (p : X ⟶ Y)
    (h : ∀ (D : SSet.{u}),
    (∀ y, ∃ x, π₀.mk (((ihom D).map p).app _ x) = π₀.mk y) ∧
    (∀ x y, π₀.mk (((ihom D).map p).app _ x) = π₀.mk (((ihom D).map p).app _ y) →
      π₀.mk x = π₀.mk y)) : SimplicialHomotopyEquivalence p := by
  obtain ⟨z,hz⟩ := (h Y).1 (encode (𝟙 Y))
  let g := decode z
  have r : π₀.mk (encode (g ≫ p)) = π₀.mk (encode (𝟙 Y)) := by
    unfold g
    rw [encode_comp, encode_decode]
    exact hz
  refine ⟨g,?_,by simpa only [decode_encode] using decodeHom _ _ r⟩
  have e := congrArg (mapπ₀ ((pre p).app Y)) r
  rw [mapπ₀_mk,mapπ₀_mk,← encode_pre,← encode_pre,← Category.assoc,Category.comp_id] at e
  have s := (h X).2 (encode (p ≫ g)) (encode (𝟙 X)) (by
    rw [← encode_comp,← encode_comp,Category.id_comp]
    exact e)
  simpa only [decode_encode] using decodeHom _ _ s
end KanProof

open MonoidalClosed
theorem kanPullbackEquivalence : Specs.JointFoundations.FND08.kanPullbackEquivalence.{u} := by
  intro P A V W P' A' V' W' _ _ _ _ _ _ l r f q l' r' f' q'
    h h' hq hq' a v w p ef eq el er ha hv hw
  have := (kanFibration_iff_fibration q).mp hq
  have := (kanFibration_iff_fibration q').mp hq'
  apply detect p
  intro D
  refine comparison (h.map (ihom D)) (h'.map (ihom D))
    ((kanFibration_iff_fibration _).mpr inferInstance)
    ((kanFibration_iff_fibration _).mpr inferInstance)
    ((ihom D).map a) ((ihom D).map v) ((ihom D).map w) ((ihom D).map p)
    ?_ ?_ ?_ ?_ (powerEquiv D ha) (powerEquiv D hv) (powerEquiv D hw)
  · rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,ef]
  · rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,eq]
  · rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,el]
  · rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,er]

end JointFoundations.FND08
