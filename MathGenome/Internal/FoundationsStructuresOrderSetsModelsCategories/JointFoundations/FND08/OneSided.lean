import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.AssAlgebras
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.OneSided

noncomputable section
open CategoryTheory MonoidalCategory
open Specs.JointFoundations.FND08.OneSided Specs.JointFoundations.FND08.AssAlg
open Specs.JointFoundations.FND08.D04
namespace JointFoundations.FND08.OneSided
open ModuleColor AssAlg
universe w u v
variable {I J K L : Type w} {b : Bool} {x : K → ModuleColor}

def algebra (b : Bool) (o : O I) : Ord b (fun _ : I => a) a :=
  algebraOrder b (fun _ => rfl) o.lt o.irrefl o.trans o.tri

/-- The outer algebra block precedes the inner block on the left and follows it on the right. -/
def plus (b : Bool) (o : O I) (p : O J) : O (I ⊕ J) :=
  if b then pull (Equiv.sumComm _ _) (append p o) else append o p

def marked (b : Bool) (o : O I) : Ord b (profile I) m :=
  let q := plus b o single
  moduleOrder b ⟨.inr .unit, rfl, by rintro (i|i) h; contradiction; rfl⟩
    q.lt q.irrefl q.trans q.tri (by
      rintro (i|i) (j|j) hi hj <;> try contradiction
      cases b <;> exact Sum.Lex.sep _ _)

lemma readMarked (o : O I) :
    readOrder (marked b o) (std I).idx (std I).inj = o := by
  symm
  apply Ordered.Operation.ext
  intro i j l
  cases b
  · exact Sum.Lex.inl l
  · exact Sum.Lex.inr l

lemma frameExists [Finite K] (o : Ord b x m) :
    ∃ I : Type w, ∃ _ : Finite I, Nonempty (Frame x I) := by
  obtain ⟨p,hp,hu⟩ := (moduleProfile o).1
  refine ⟨{i // x i = a}, inferInstance, ⟨⟨Subtype.val,p,Subtype.property,hp,?_,?_⟩⟩⟩
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · change i.val = p at h
      exact (ModuleColor.noConfusion ((i.property.symm.trans (congrArg x h)).trans hp))
    · change p = j.val at h
      exact (ModuleColor.noConfusion ((j.property.symm.trans (congrArg x h.symm)).trans hp))
    · rfl
  · intro k
    cases hk : x k with
    | a => exact ⟨.inl ⟨k,hk⟩,rfl⟩
    | m => exact ⟨.inr .unit,(hu k hk).symm⟩

lemma indexOf (r : Frame x I) {k : K} (h : x k = a) : ∃ i, r.idx i = k := by
  obtain ⟨i,rfl⟩ := r.bij.2 k
  cases i with
  | inl i => exact ⟨i,rfl⟩
  | inr => exact ModuleColor.noConfusion (r.mod.symm.trans h)

lemma compare (e : L ≃ K) (r : Frame x I) (s : Frame (x ∘ e) J) :
    ∃ d : J ≃ I, ∀ j, e (s.idx j) = r.idx (d j) := by
  choose f hf using fun j => indexOf r (k := e (s.idx j)) (s.alg j)
  have h : Function.Bijective f := by
    constructor
    · intro i j h
      exact s.inj (e.injective (by rw [← hf, ← hf,h]))
    · intro i
      obtain ⟨j,hj⟩ := indexOf s (k := e.symm (r.idx i)) (by simp [r.alg])
      exact ⟨j,r.inj (by rw [hf,hj,e.apply_symm_apply])⟩
  exact ⟨Equiv.ofBijective f h, fun j => (hf j).symm⟩

variable {D : K → Type w} {y : K → ModuleColor} {z : ∀ k, D k → ModuleColor}
/-- Under substitution only the distinguished block can contribute a module input. -/
def flat (r : Frame y I) (s : Frame (z r.pt) J) (h : ∀ i k, z (r.idx i) k = a) :
    Frame (fun p : Sigma D => z p.1 p.2) ((Σ i, D (r.idx i)) ⊕ J) where
  idx := Sum.elim (fun p => ⟨r.idx p.1,p.2⟩) (fun j => ⟨r.pt,s.idx j⟩)
  pt := ⟨r.pt,s.pt⟩
  alg := by rintro (i|j); exact h _ _; exact s.alg j
  mod := s.mod
  bij := by
    let e := Equiv.ofBijective _ r.bij
    let d := Equiv.ofBijective _ s.bij
    let u := (Equiv.sumAssoc (Σ i, D (r.idx i)) J U).trans
      ((Equiv.sumCongr (Equiv.refl _) (d.trans (drop (D r.pt)).symm)).trans
      ((Equiv.sumSigmaDistrib (fun i => D (e i))).symm.trans
      (Equiv.sigmaCongr e (fun _ => Equiv.refl _))))
    convert u.bijective using 1
    funext i
    rcases i with ((i|j)|k) <;> rfl

def subord (r : Frame y I) [Finite K] [∀ k, Finite (D k)] (f : ∀ k, Ord b (z k) (y k))
    (i : I) : O (D (r.idx i)) :=
  readOrder (f (r.idx i)) id Function.injective_id

lemma algInputs (r : Frame y I) [∀ k, Finite (D k)] (f : ∀ k, Ord b (z k) (y k))
    (i : I) (k : D (r.idx i)) : z (r.idx i) k = a :=
  algebraProfile (r.alg i ▸ f (r.idx i) : Ord b (z (r.idx i)) a) k

lemma readFlat [Finite K] [∀ k, Finite (D k)] (r : Frame y I) (s : Frame (z r.pt) J)
    (o : Ord b y m) (f : ∀ k, Ord b (z k) (y k)) :
    let t := flat r s (algInputs r f)
    readOrder (Ordered.concat o f) t.idx t.inj =
    plus b (catOrd (readOrder o r.idx r.inj) (D := fun i => D (r.idx i)) (subord r f))
      (readOrder (f r.pt) s.idx s.inj) := by
  dsimp only
  symm
  apply Ordered.Operation.ext
  have hp i := (moduleProfile o).2 _ _ (r.alg i) r.mod
  cases b
  · intro i j l
    cases l with
    | inl l =>
      cases l with
      | left _ _ h => exact Sigma.Lex.left _ _ h
      | right _ _ h => exact Sigma.Lex.right _ _ h
    | sep i _ => exact Sigma.Lex.left _ _ (hp i.1)
    | inr l => exact Sigma.Lex.right _ _ l
  · rintro (i|i) (j|j) l
    · cases Sum.lex_inr_inr.mp l with
      | left _ _ h => exact Sigma.Lex.left _ _ h
      | right _ _ h => exact Sigma.Lex.right _ _ h
    · cases (show Sum.Lex _ _ (.inr i) (.inl j) from l)
    · exact Sigma.Lex.left _ _ (hp j.1)
    · have h := Sum.lex_inl_inl.mp l
      exact Sigma.Lex.right _ _ h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : Tensors.{w,u,v} C} {H : Cuts T} (S : Mixed T H b) {B B' : ModuleColor → C}
  [Finite K] [Finite I] [Finite J] [Finite L]
lemma tc {X Y Z V W N : C} (f : X ⟶ Y) (g : V ⟶ W) (i : Y ⟶ Z) (j : W ⟶ N) :
    times b f g ≫ times b i j = times b (f ≫ i) (g ≫ j) := by
  cases b <;> exact tensorHom_comp_tensorHom _ _ _ _

attribute [reassoc] tc

lemma ti (X Y : C) : times b (𝟙 X) (𝟙 Y) = 𝟙 _ := by
  cases b <;> simp [times,pair]

instance timesIso {X Y V W : C} (f : X ⟶ Y) (g : V ⟶ W) [IsIso f] [IsIso g] :
    IsIso (times b f g) := by
  exact ⟨⟨times b (inv f) (inv g), by rw [tc,IsIso.hom_inv_id,IsIso.hom_inv_id,ti], by rw [tc,IsIso.inv_hom_id,IsIso.inv_hom_id,ti]⟩⟩

lemma an {X Y Z V W N : C} (f : X ⟶ Y) (g : V ⟶ W) (i : Z ⟶ N) :
    (assoc b X V Z).hom ≫ times b f (times b g i) =
    times b (times b f g) i ≫ (assoc b Y W N).hom := by
  cases b
  · exact (associator_naturality _ _ _).symm
  · exact (associator_inv_naturality _ _ _).symm

attribute [reassoc] an

def restrict (R : Model T b B) : Act T (B a) where
  map := fun {_} _ {_ _} o => R.map (x := fun _ => a) (z := a) (algebra b o)
  map_unit _ := R.map_unit a
  map_reindex := by
    intro I J _ _ e x z o
    exact R.map_reindex e (x := fun _ => a) (z := a) (algebra b o)
  map_subst := by
    intro J _ I _ y z x g f
    exact R.map_subst (I := I) (x := fun _ _ => a) (y := fun _ => a) (z := a)
      (algebra b g) (fun j => algebra b (f j))

abbrev Raw (T : Tensors.{w,u,v} C) (b : Bool) (B : ModuleColor → C) :=
  ∀ {K : Type w} [Finite K] {x : K → ModuleColor} {c}, Ord b x c → Arrow T B x c
def raw (R : Model T b B) : Raw T b B :=
  fun {_} _ {x c} o => R.map (x := x) (z := c) o
abbrev Values (T : Tensors.{w,u,v} C) (b : Bool) (B : ModuleColor → C) :=
  ∀ {I : Type w} [Finite I], O I → (pair b (pow T (B a) I) (B m) ⟶ B m)

/-- Evaluate on the standard profile, transporting the domain to the binary tensor. -/
def norm (R : Model T b B) : Values T b B :=
  fun {I} _ o => (S.split B (std I)).inv ≫ raw R (marked b o)

structure Fits (R : Raw T b B) (A : Act T (B a)) (V : Values T b B) : Prop where
  alg : ∀ {I : Type w} [Finite I] (o : Ord b (fun _ : I => a) a),
    R o = value T A (readOrder o id Function.injective_id)
  mod : ∀ {K I : Type w} [Finite K] [Finite I] {x : K → ModuleColor}
    (r : Frame x I) (o : Ord b x m),
    R o = (S.split B r).hom ≫ V (readOrder o r.idx r.inj)

omit [Finite I] in
lemma same (o p : Ord b x m) (r : Frame x I)
    (h : readOrder o r.idx r.inj = readOrder p r.idx r.inj) : o = p := by
  apply Ordered.Operation.ext
  intro i j l
  cases hi : x i <;> cases hj : x j
  · obtain ⟨i,rfl⟩ := indexOf r hi
    obtain ⟨j,rfl⟩ := indexOf r hj
    change (readOrder o r.idx r.inj).lt i j at l
    rw [h] at l
    exact l
  · cases b
    · exact (moduleProfile p).2 i j hi hj
    · exact (o.extreme l hj).elim
  · cases b
    · exact (o.extreme l hi).elim
    · exact (moduleProfile p).2 j i hj hi
  · exact (o.extreme l (by cases b <;> assumption)).elim

lemma fitted (co : Coherent T) (R : Model T b B) : Fits S (raw R) (restrict R) (norm S R) := by
  constructor
  · intro I _ o
    rfl
  intro K I _ _ x r o
  let e := Equiv.ofBijective _ r.bij
  have h : x ∘ e = profile I := by
    funext i
    cases i with
    | inl i => exact r.alg i
    | inr => exact r.mod
  have aux : ∀ (y : I ⊕ U.{w} → ModuleColor) (s : Frame y I)
      (p : Ord b y m), y = profile I → (∀ i, s.idx i = .inl i) →
      raw R p = (S.split B s).hom ≫ norm S R (readOrder p s.idx s.inj) := by
    rintro _ s p rfl hs
    have es : s = std I := by
      have hp : s.pt = Sum.inr PUnit.unit := by
        have h := s.mod
        cases he : s.pt
        · rw [he] at h; contradiction
        · rfl
      cases s
      congr
      · exact funext hs
    subst s
    unfold norm
    rw [Iso.hom_inv_id_assoc]
    congr 1
    exact same p _ (std I) (readMarked _).symm
  let s : Frame (x ∘ e) I := ⟨Sum.inl, .inr .unit, r.alg, r.mod, (std I).bij⟩
  have hs : ∀ i, s.idx i = .inl i := fun _ => rfl
  have eq := aux _ s (Ordered.pull e o) h hs
  have ord : readOrder (Ordered.pull e o) s.idx s.inj = readOrder o r.idx r.inj := by
    apply Ordered.Operation.ext
    intro i j l
    change o.lt (e (s.idx i)) (e (s.idx j)) at l
    rw [hs,hs] at l
    exact l
  rw [ord] at eq
  apply (cancel_epi (T.perm e (B ∘ x)).hom).mp
  rw [← Category.assoc _ (S.split B r).hom, S.permute B e r s (.refl _) (by intro i; rw [hs]; rfl)]
  have re : raw R (Ordered.pull e o) = (T.perm e (B ∘ x)).hom ≫ raw R o :=
    R.map_reindex e (x := x) (z := m) o
  rw [← re,eq]
  unfold perm
  erw [co.refl,ti,Category.comp_id]

variable {R : Raw T b B} {A : Act T (B a)} {V : Values T b B}
lemma algHE (fit : Fits S R A V) {c} (o : Ord b x c) (h : c = a) :
    HEq (R o) (value T A (readOrder o id Function.injective_id)) := by
  subst c
  have e : x = fun _ => a := funext (algebraProfile o)
  subst x
  exact heq_of_eq (fit.alg o)

lemma modHE (fit : Fits S R A V) {c} (o : Ord b x c) (h : c = m) (r : Frame x I) :
    HEq (R o) ((S.split B r).hom ≫ V (readOrder o r.idx r.inj)) := by
  subst c
  exact heq_of_eq (fit.mod r o)

def SubEq (R : Raw T b B) [∀ k, Finite (D k)] {c} (o : Ord b y c)
    (f : ∀ k, Ord b (z k) (y k)) :=
  R (Ordered.concat o f) =
    group T (B := B) (D := D) (y := y) (x := z) (fun k => R (f k)) ≫ R o

lemma subEq (M : Model T b B) [∀ k, Finite (D k)] {c} (o : Ord b y c)
    (f : ∀ k, Ord b (z k) (y k)) : SubEq (raw M) o f := by
  unfold SubEq group
  rw [Category.assoc]
  exact M.map_subst (I := D) (y := y) (x := z) (z := c) o f

def Law (H : Cuts T) (A : Act T (B a)) (V : Values T b B)
    {D : I → Type w} [∀ i, Finite (D i)] (o : O I) (f : ∀ i, O (D i)) (p : O J) :=
  V (plus b (catOrd o f) p) =
    times b (cut T H b (B a) (Sigma D) J).hom (𝟙 (B m)) ≫
      (assoc b _ _ _).hom ≫ times b (blocks T (D := D) (fun i => value T A (f i))) (V p) ≫ V o

/-- Substitution at a module output in coordinates given by two arbitrary frames. -/
lemma test (fit : Fits S R A V) [∀ k, Finite (D k)] (r : Frame y I) (s : Frame (z r.pt) J)
    (o : Ord b y m) (f : ∀ k, Ord b (z k) (y k)) :
    SubEq R o f ↔ Law H A V (D := fun i => D (r.idx i))
      (readOrder o r.idx r.inj) (subord r f) (readOrder (f r.pt) s.idx s.inj) := by
  let t := flat r s (algInputs r f)
  have h := S.distribute B (D := D) (x := z) r s t (fun _ _ => rfl) (fun _ => rfl)
    (fun k => R (f k)) (fun i => value T A (subord r f i)) (V (readOrder (f r.pt) s.idx s.inj))
    (algInputs r f) (fun i => algHE S fit _ (r.alg i)) (modHE S fit _ r.mod s)
  unfold SubEq Law
  dsimp only
  rw [fit.mod t,fit.mod r o,← Category.assoc,h]
  unfold t
  rw [readFlat]
  simp only [Category.assoc,cancel_epi]

variable (co : Coherent T) (M : Model T b B)
include co
lemma special (o : O I) (p : O J) :
    Law H (restrict M) (norm S M) (D := fun _ => I) single (fun _ => o) p := by
  let D : U.{w} ⊕ U.{w} → Type w := Sum.elim (fun _ => I) (fun _ => J ⊕ U)
  let _ : ∀ k, Finite (D k) := by rintro (_|_) <;> dsimp [D] <;> infer_instance
  let z : ∀ k, D k → ModuleColor := Sum.rec (fun _ _ => a) (fun _ => profile J)
  let f : ∀ k, Ord b (z k) (profile U k) :=
    Sum.rec (fun _ => algebra b o) (fun _ => marked b p)
  have h := (test S (fitted S co M) (D := D) (z := z) (std U) (std J)
    (marked b single) f).mp (subEq M (D := D) (z := z) (marked b single) f)
  change Law H (restrict M) (norm S M) (D := fun _ => I)
    (readOrder (marked b single) (std U).idx (std U).inj) (fun _ => o)
    (readOrder (marked b p) (std J).idx (std J).inj) at h
  rw [readMarked, readMarked] at h
  exact h

def lonely : Frame (fun _ : U.{w} => m) E.{w} where
  idx := PEmpty.elim
  pt := .unit
  alg i := nomatch i
  mod := rfl
  bij := by
    constructor
    · rintro (i|i) (j|j) h <;> first | cases i; done | cases j; done | rfl
    · exact fun _ => ⟨.inr .unit,rfl⟩

lemma normZero : norm S M zero =
    times b (empty T (B a)).hom (𝟙 (B m)) ≫ (unitor b (B m)).hom := by
  apply (cancel_epi (S.split B lonely).hom).mp
  have h := (fitted S co M).mod lonely (Ordered.one _ b m)
  erw [S.unary,← h]
  exact M.map_unit m

lemma normPull (e : I ≃ J) (p : O J) : norm S M (pull e p) =
    times b (perm T (B a) e).hom (𝟙 (B m)) ≫ norm S M p := by
  let d := Equiv.sumCongr e (Equiv.refl U.{w})
  let s : Frame (profile J ∘ d) I := ⟨Sum.inl,.inr .unit,fun _ => rfl,rfl,(std I).bij⟩
  have h := (fitted S co M).mod s (Ordered.pull d (marked b p))
  have re : raw M (Ordered.pull d (marked b p)) =
      (T.perm d (B ∘ profile J)).hom ≫ raw M (marked b p) :=
    M.map_reindex d (x := profile J) (z := m) (marked b p)
  have eq : readOrder (Ordered.pull d (marked b p)) s.idx s.inj = pull e p := by
    conv => rhs; rw [← readMarked (b := b) p]
    rfl
  rw [eq,re,(fitted S co M).mod (std J),readMarked,← Category.assoc,
    S.permute B d (std J) s e (fun _ => rfl),Category.assoc,cancel_epi] at h
  exact h.symm

omit co in
lemma plusZero (o : O I) : plus b o zero = pull (Equiv.sumEmpty I E) o := by
  cases b
  · exact append_zero o
  · change pull _ (append zero o) = _
    rw [zero_append]
    apply Ordered.Operation.ext
    rintro (i|i) (j|j) l <;> exact l

def other (b : Bool) (X : C) : pair b X (𝟙_ C) ⟶ X := by cases b; exact (ρ_ X).hom; exact (λ_ X).hom

lemma cutZero (H : Cuts T) (b : Bool) (X : C) (I : Type w) [Finite I] :
    (cut T H b X I E).hom ≫ times b (𝟙 _) (empty T X).hom ≫
      other b (pow T X I) =
    (perm T X (Equiv.sumEmpty I E)).hom := by
  cases b
  · exact H.right X I
  · change ((perm T X (Equiv.sumComm I E)).hom ≫ (H.cut X E I).hom) ≫
      ((empty T X).hom ⊗ₘ 𝟙 _) ≫ (λ_ _).hom = _
    rw [Category.assoc,H.left]
    unfold perm
    erw [co.trans (Equiv.emptySum E I) (Equiv.sumComm I E) (fun _ => X)]
    congr 2
    ext i
    cases i <;> rfl

omit co in
@[reassoc] lemma triangleSide (X Y : C) :
    (assoc b X (𝟙_ C) Y).hom ≫ times b (𝟙 X) (unitor b Y).hom =
      times b (other b X) (𝟙 Y) := by
  cases b
  · simpa only [times,unitor,assoc,other,← id_tensorHom,← tensorHom_id,Iso.symm_hom] using! triangle X Y
  · simpa only [times,unitor,assoc,other,← id_tensorHom,← tensorHom_id,Iso.symm_hom] using! triangle_assoc_comp_right Y X

def get (M : Model T b B) : pair b (B a) (B m) ⟶ B m :=
  times b (T.one (B a)).inv (𝟙 (B m)) ≫ norm S M single

/-- Substitute an arbitrary algebra operation and the module identity into the action. -/
lemma formula (o : O I) : norm S M o =
    times b (value T (restrict M) o) (𝟙 (B m)) ≫ get S M := by
  have h := special S co M o zero
  unfold Law at h
  dsimp only at h
  rw [plusZero,cat_single,normPull S co,normPull S co,normZero S co] at h
  let g := blocks T (D := fun _ : U => I) (fun _ => value T (restrict M) o)
  have hg : g = (perm T (B a) (drop I)).hom ≫ value T (restrict M) o ≫ (T.one (B a)).inv := by
    apply (cancel_mono (T.one (B a)).hom).mp
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact blocks_single co _
  have aux {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ 𝟙_ C) :
      (assoc b X Z W).hom ≫ times b f (times b g (𝟙 W) ≫ (unitor b W).hom) =
      times b (times b (𝟙 X) g ≫ other b X ≫ f) (𝟙 W) := by
    have eq : times b f (times b g (𝟙 W) ≫ (unitor b W).hom) =
        times b (𝟙 X) (times b g (𝟙 W)) ≫ times b (𝟙 X) (unitor b W).hom ≫ times b f (𝟙 W) := by
      simp only [tc,Category.id_comp,Category.comp_id]
    rw [eq,an_assoc,triangleSide_assoc,tc,tc,Category.id_comp,Category.id_comp]
  rw [← Category.assoc (assoc _ _ _ _).hom,aux] at h
  conv at h =>
    rhs
    rw [tc_assoc,← Category.assoc _ (times b (𝟙 _) _),← Category.assoc _ (other b _),
      Category.assoc (cut _ _ _ _ _ _).hom,cutZero co,Category.id_comp]
  unfold g at hg
  erw [hg] at h
  apply (cancel_epi (times b (perm T (B a) (drop I)).hom (𝟙 (B m)))).mp
  apply (cancel_epi (times b (perm T (B a) (Equiv.sumEmpty (Σ _ : U, I) E)).hom (𝟙 (B m)))).mp
  rw [h]
  unfold get
  simp only [tc_assoc,Category.id_comp]

variable [SymmetricCategory C]
include H in
lemma valPlus (A : Act T (B a)) (o : O I) (p : O J) :
    value T A (plus b o p) = (cut T H b (B a) I J).hom ≫
      times b (value T A o) (value T A p) ≫ (twice b (B a)).hom ≫ mul H A := by
  cases b
  · erw [show (twice false (B a)).hom = 𝟙 _ from rfl,Category.id_comp]
    exact val_add H co A o p
  · change value T A (pull _ (append p o)) = ((perm T _ _).hom ≫ (H.cut _ _ _).hom) ≫
      (value T A p ⊗ₘ value T A o) ≫ 𝟙 _ ≫ _
    rw [val_re,val_add H co,Category.id_comp,Category.assoc]
    rfl

def evalV (b : Bool) (A : Act T (B a)) (l : pair b (B a) (B m) ⟶ B m) : Values T b B :=
  fun {_} _ o => times b (value T A o) (𝟙 (B m)) ≫ l

/-- After ordered multiplication, substitution amounts to the action law precomposed
with the two ordered products and the identity on the module. -/
lemma lawIff (H : Cuts T) (A : Act T (B a)) (l : pair b (B a) (B m) ⟶ B m)
    {D : I → Type w} [∀ i, Finite (D i)] (o : O I) (f : ∀ i, O (D i)) (p : O J) :
    Law H A (evalV (B := B) b A l) o f p ↔
    let q := times b (times b (value T A (catOrd o f)) (value T A p)) (𝟙 (B m))
    q ≫ times b ((twice b (B a)).hom ≫ mul H A) (𝟙 (B m)) ≫ l =
    q ≫ (assoc b _ _ _).hom ≫ times b (𝟙 (B a)) l ≫ l := by
  have aux {X Y Z W : C} (u : X ⟶ Y) (v : Y ⟶ Z) (g : W ⟶ B a) :
      times b u (times b g (𝟙 (B m)) ≫ l) ≫ times b v (𝟙 (B m)) =
      times b (u ≫ v) (times b g (𝟙 (B m))) ≫ times b (𝟙 Z) l := by
    simp only [tc,Category.comp_id]
  unfold Law evalV
  dsimp only
  rw [valPlus (B := B) (b := b) co (H := H),← Category.assoc (times b (blocks _ _) _),aux,
    ← val_cat,Category.assoc,an_assoc]
  conv => rhs; rw [← cancel_epi (times b (cut T H b (B a) (Sigma D) J).hom (𝟙 (B m)))]
  simp only [tc_assoc,Category.id_comp]

omit [SymmetricCategory C] in
lemma normEq : @Eq (Values T b B) (norm S M) (evalV (B := B) b (restrict M) (get S M)) := by
  funext I _ o
  exact formula S co M o

def recover (co : Coherent T) (M : Model T b B) : Data b B where
  mon := extract H co (restrict M)
  act := get S M
  unit := by
    have h := formula S co M zero
    rw [normZero S co,val_zero] at h
    unfold unitOp at h
    apply (cancel_epi (times b (empty T (B a)).hom (𝟙 (B m)))).mp
    rw [tc_assoc,Category.id_comp]
    exact h.symm
  mult := by
    have h := special S co M single single
    rw [normEq S co,lawIff co] at h
    dsimp only at h
    rw [cat_single,val_re,val_single] at h
    unfold re wire at h
    exact (cancel_epi _).mp h

omit co [SymmetricCategory C] in
lemma evalPerm (A : Act T (B a)) (l : pair b (B a) (B m) ⟶ B m)
    (e : I ≃ J) (o : O J) :
    evalV (B := B) b A l (pull e o) =
      times b (perm T (B a) e).hom (𝟙 (B m)) ≫ evalV (B := B) b A l o := by
  unfold evalV
  rw [val_re,tc_assoc,Category.id_comp]
  rfl

omit co [SymmetricCategory C] in
lemma compatible (A : Act T (B a)) (l : pair b (B a) (B m) ⟶ B m)
    (r : Frame x I) (s : Frame x J) (o : Ord b x m) (h : Coherent T) :
    (S.split B r).hom ≫ evalV (B := B) b A l (readOrder o r.idx r.inj) =
    (S.split B s).hom ≫ evalV (B := B) b A l (readOrder o s.idx s.inj) := by
  obtain ⟨d,hd⟩ := compare (Equiv.refl K) r s
  have eq : readOrder o s.idx s.inj = pull d (readOrder o r.idx r.inj) := by
    apply Ordered.Operation.ext
    intro i j t
    change o.lt (r.idx (d i)) (r.idx (d j))
    rw [← hd,← hd]
    exact t
  have u := S.permute B (.refl K) r s d hd
  erw [h.refl,Category.id_comp] at u
  erw [eq,evalPerm,u,Category.assoc]
  rfl

omit [SymmetricCategory C] in
lemma realize (A : Act T (B a)) (l : pair b (B a) (B m) ⟶ B m) :
    ∃ R : Raw T b B, Fits S R A (evalV (B := B) b A l) := by
  let V : Values T b B := evalV (B := B) b A l
  have ex {K : Type w} [Finite K] {x : K → ModuleColor} {c} (o : Ord b x c) :
      ∃ g : Arrow T B x c,
        (c = a → HEq g (value T A (readOrder o id Function.injective_id))) ∧
        (c = m → ∀ {I : Type w} [Finite I] (r : Frame x I),
          HEq g ((S.split B r).hom ≫ V (readOrder o r.idx r.inj))) := by
    cases c
    · have e : x = fun _ => a := funext (algebraProfile o)
      subst x
      exact ⟨_,fun _ => HEq.rfl,fun h => nomatch h⟩
    · obtain ⟨I,_,⟨r⟩⟩ := frameExists o
      exact ⟨(S.split B r).hom ≫ V (readOrder o r.idx r.inj),(fun h => nomatch h),
        fun _ _ _ s => heq_of_eq (compatible S A l r s o co)⟩
  exact ⟨fun {_} _ {_ _} o => (ex o).choose,
    fun {_} _ o => eq_of_heq ((ex o).choose_spec.1 rfl),
    fun {_ _} _ _ {_} r o => eq_of_heq ((ex o).choose_spec.2 rfl r)⟩

omit co [SymmetricCategory C] in
lemma relabelOp (l : pair b (B a) (B m) ⟶ B m)
    (fit : Fits S R A (evalV (B := B) b A l)) (e : L ≃ K) {c} (o : Ord b x c) :
    R (Ordered.pull e o) = (T.perm e (B ∘ x)).hom ≫ R o := by
  cases c
  · have h : x = fun _ => a := funext (algebraProfile o)
    subst x
    erw [fit.alg,fit.alg o]
    exact val_re A e (readOrder o id Function.injective_id)
  · obtain ⟨I,_,⟨r⟩⟩ := frameExists o
    obtain ⟨J,_,⟨s⟩⟩ := frameExists (Ordered.pull e o)
    obtain ⟨d,hd⟩ := compare e r s
    have eq : readOrder (Ordered.pull e o) s.idx s.inj = pull d (readOrder o r.idx r.inj) := by
      apply Ordered.Operation.ext
      intro i j t
      change o.lt (e (s.idx i)) (e (s.idx j)) at t
      rw [hd,hd] at t
      exact t
    rw [fit.mod s,fit.mod r,eq,evalPerm,← Category.assoc _ (S.split B r).hom,
      S.permute B e r s d hd,Category.assoc]

omit co [SymmetricCategory C] in
lemma algSub (fit : Fits S R A V) [∀ k, Finite (D k)] (o : Ord b y a)
    (f : ∀ k, Ord b (z k) (y k)) : SubEq R o f := by
  have hy : y = fun _ => a := funext (algebraProfile o)
  subst y
  have hz : z = fun _ _ => a := funext fun k => funext (algebraProfile (f k))
  subst z
  unfold SubEq
  dsimp only
  simp only [fit.alg]
  exact val_cat A (D := D) (readOrder o id Function.injective_id)
    (fun k => readOrder (f k) id Function.injective_id)

/-- The operation maps defined by the ordered products satisfy all operadic axioms. -/
lemma build (N : Data b B) (A : Act T (B a)) (ha : extract H co A = N.mon)
    (R : Raw T b B) (fit : Fits S R A (evalV (B := B) b A N.act)) :
    ∃ M : Model T b B, Fits S (raw M) A (evalV (B := B) b A N.act) := by
  refine ⟨{ map := fun {_} _ {_ _} o => R o
            map_reindex := fun {_ _} _ _ e {_ _} o => relabelOp S N.act fit e o
            map_unit := ?_
            map_subst := ?_ },fit⟩
  · intro c
    change ModuleColor at c
    cases c
    · change R (Ordered.one _ b a) = (T.one (B a)).hom
      rw [fit.alg]
      exact val_single A
    · change R (Ordered.one _ b m) = (T.one (B m)).hom
      rw [fit.mod lonely,← S.unary B lonely]
      change _ ≫ evalV (B := B) b A N.act zero = _
      have he : eta A = N.mon.one := congrArg (fun N : MonObj (B a) => N.one) ha
      unfold evalV
      rw [val_zero,← N.unit,tc_assoc,Category.id_comp,← he]
      rfl
  · intro K _ D _ y c z o f
    change ModuleColor at c
    change K → ModuleColor at y
    change ∀ k, D k → ModuleColor at z
    change Ord b y c at o
    change ∀ k, Ord b (z k) (y k) at f
    suffices h : SubEq R o f by
      unfold SubEq group at h
      rw [Category.assoc] at h
      exact h
    cases c
    · exact algSub S fit o f
    · obtain ⟨I,_,⟨r⟩⟩ := frameExists o
      obtain ⟨J,_,⟨s⟩⟩ := frameExists (r.mod ▸ f r.pt : Ord b (z r.pt) m)
      apply (test S fit r s o f).mpr
      apply (lawIff co _ _ _ _ _ _).mpr
      have he : mul H A = N.mon.mul := congrArg (fun N : MonObj (B a) => N.mul) ha
      dsimp only
      rw [he,N.mult]

omit co [SymmetricCategory C] in
lemma modelExt {M N : Model T b B} (h : ∀ {I : Type w} [Finite I] {x : I → ModuleColor}
    {c} (o : Ord b x c), raw M o = raw N o) : M = N := by
  cases M with | mk f _ _ _ =>
    cases N with | mk g _ _ _ =>
      have e : @f = @g := by
        funext I i x c o
        exact h o
      cases e
      rfl

lemma injective : Function.Injective (recover S co (B := B)) := by
  intro M N h
  have ha : restrict M = restrict N :=
    (AssAlg.equiv H co (B a)).injective (congrArg Data.mon h)
  have hl : get S M = get S N := congrArg Data.act h
  apply modelExt
  intro I _ x c o
  cases c
  · have e : x = fun _ => a := funext (algebraProfile o)
    subst x
    rw [(fitted S co M).alg,(fitted S co N).alg,ha]
  · obtain ⟨J,_,⟨r⟩⟩ := frameExists o
    rw [(fitted S co M).mod r,(fitted S co N).mod r,formula S co,formula S co,ha,hl]

lemma surjective : Function.Surjective (recover S co (B := B)) := by
  intro N
  obtain ⟨A,hA⟩ := (AssAlg.equiv H co (B a)).surjective N.mon
  obtain ⟨R,hR⟩ := realize S co A N.act
  obtain ⟨M,hM⟩ := build S co N A hA R hR
  have hr : restrict M = A := by
    apply AssAlg.ext
    intro I _ o
    exact hM.alg (algebra b o)
  have hg : get S M = N.act := by
    unfold get norm
    rw [hM.mod (std U),readMarked,Iso.inv_hom_id_assoc]
    unfold evalV
    rw [val_single,tc_assoc,Category.id_comp]
    unfold wire
    erw [Iso.inv_hom_id,ti,Category.id_comp]
  refine ⟨M,?_⟩
  have hm : extract H co (restrict M) = N.mon := by rw [hr]; exact hA
  cases N
  unfold recover
  congr

def equivalence (co : Coherent T) (B : ModuleColor → C) : Model T b B ≃ Data b B :=
  Equiv.ofBijective (recover S co) ⟨injective S co,surjective S co⟩

variable (N : Model T b B') (f : ∀ z, B z ⟶ B' z)

omit [SymmetricCategory C] in
lemma mapTest (r : Frame x I) (o : Ord b x m)
    (ha : Preserves T (restrict M) (restrict N) (f a)) :
    (raw M o ≫ f m = bundle T f x ≫ raw N o) ↔
    let g := times b (value T (restrict M) (readOrder o r.idx r.inj)) (𝟙 (B m))
    g ≫ get S M ≫ f m = g ≫ times b (f a) (f m) ≫ get S N := by
  dsimp only
  rw [(fitted S co M).mod r,(fitted S co N).mod r,formula S co,formula S co,
    ← Category.assoc (bundle _ _ _),S.natural]
  simp only [Category.assoc,cancel_epi,tc_assoc,Category.id_comp,Category.comp_id]
  rw [ha (readOrder o r.idx r.inj)]

omit co in
theorem classification : Specs.JointFoundations.FND08.OneSided.Classification := by
  intro C _ _ _ T co H b S
  refine ⟨equivalence S co,?_,?_⟩
  · intro B M
    refine ⟨restrict M,rfl,rfl,(fitted S co M).alg,?_⟩
    intro K I _ _ x r o
    exact ((fitted S co M).mod r o).trans (by rw [formula S co]; rfl)
  · intro B B' M N f
    constructor
    · intro h
      have ha : Preserves T (restrict M) (restrict N) (f a) := by
        intro I _ o
        exact h (algebra b o)
      obtain ⟨hu,hm⟩ := (AssAlg.morphism H co (restrict M) (restrict N) (f a)).mp ha
      refine ⟨hu,hm,?_⟩
      have v := (mapTest S co M N f (std U) (marked b single) ha).mp (h _)
      dsimp only at v
      rw [readMarked,val_single] at v
      unfold wire at v
      exact (cancel_epi _).mp v
    · rintro ⟨hu,hm,hl⟩ K _ x c o
      have ha : Preserves T (restrict M) (restrict N) (f a) := (AssAlg.morphism H co (restrict M) (restrict N) (f a)).mpr ⟨hu,hm⟩
      cases c
      · have e : x = fun _ => a := funext (algebraProfile o)
        subst x
        exact ha (readOrder o id Function.injective_id)
      · obtain ⟨I,_,⟨r⟩⟩ := frameExists o
        apply (mapTest S co M N f r o ha).mpr
        exact congrArg (fun k => times b (value T (restrict M) (readOrder o r.idx r.inj))
          (𝟙 (B m)) ≫ k) hl

end JointFoundations.FND08.OneSided

namespace JointFoundations.FND08.OneSided
open ModuleColor AssAlg
universe w u v
namespace Comparison
open AssAlg.Model Specs.JointFoundations.FND08.FiniteTensor
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {I J K L : Type w} {b : Bool} {x : K → ModuleColor}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {A D F G : C} {X : L → C} {Z Y : K → C}

def joinM (b : Bool) (a : Mark X A) (d : Mark X D) : Mark X (pair b A D) := by
  cases b
  · exact prod a d
  · exact prod d a

lemma combine {a : Mark X A} {d : Mark X D} {f : Mark X F} {g : Mark X G}
    {p : A ⟶ F} {q : D ⟶ G} (h : Str a f p) (k : Str d g q) :
    Str (joinM b a d) (joinM b f g) (times b p q) := by
  cases b
  · exact h.tensor k
  · exact k.tensor h

def tag (Z : K → C) (i : K) {A : C} (h : Z i = A) : Mark Z A := ⟨.leaf i,h⟩

lemma uniquePt (r : Frame x I) {k : K} (h : x k = m) : k = r.pt := by
  obtain ⟨i,rfl⟩ := r.bij.2 k
  cases i with
  | inl i => exact ModuleColor.noConfusion ((r.alg i).symm.trans h)
  | inr => rfl

variable [Finite I] [Finite K] [Finite J] [Finite L]
variable {V : I → C} {W : I → C}
lemma complete (b : Bool) (r : Frame x I) (h : ∀ i, Z (r.idx i) = V i) (k : Z r.pt = A) :
    (joinM b (pack (Z := V) (fun i => tag Z _ (h i))) (tag Z _ k)).tree.Full := by
  have he : r.pt ∉ (shape I).inputs.map r.idx := by
    intro u
    obtain ⟨i,_,hi⟩ := List.mem_map.mp u
    exact ModuleColor.noConfusion ((r.alg i).symm.trans ((congrArg x hi).trans r.mod))
  have hn := (full I).1.map r.inj
  have hall (j : K) : j ∈ (shape I).inputs.map r.idx ∨ j = r.pt := by
    obtain ⟨i,rfl⟩ := r.bij.2 j
    cases i with
    | inl i => exact .inl (List.mem_map.mpr ⟨i,(full I).2 i,rfl⟩)
    | inr => exact .inr rfl
  cases b <;> simp only [joinM,AssAlg.Model.prod,Tree.Full,Tree.inputs,pack,fold_tree,tag]
  all_goals
    rw [show (fun i => Tree.leaf (r.idx i)) = Tree.leaf ∘ r.idx from rfl,renameList]
    simp [hn,List.nodup_append,or_comm,he] at hall ⊢
    first | exact hall | exact ⟨by simpa using he,hall⟩

/-- Separate the distinguished leaf, retaining the chosen order of tensor factors. -/
def isolate (b : Bool) (r : Frame x I) (h : ∀ i, Z (r.idx i) = V i) (k : Z r.pt = A) :
    (tensors C).obj Z ≅ pair b ((tensors C).obj V) A :=
  cmp _ _ (allFull Z) (complete b r h k)

lemma markEq {a d : Mark X A} (h : a.tree = d.tree) : a = d := by
  cases a; cases d; congr

lemma taggedLift (d : ∀ i, Mark X (Z i)) (i : K) (h : Z i = A) :
    (liftMark d (tag Z i h)).tree = (d i).tree := by
  subst A; rfl

lemma structural (b : Bool) (r : Frame x I) (h : ∀ i, Z (r.idx i) = V i) (k : Z r.pt = A)
    (d : ∀ i, Mark X (Z i)) (e : ∀ i, Mark X (V i)) (p : Mark X A)
    (he : ∀ i, (d (r.idx i)).tree = (e i).tree) (hp : (d r.pt).tree = p.tree) :
    Str (pack d) (joinM b (pack e) p) (isolate b r h k).hom := by
  have u := (cmp_str _ _ (allFull Z) (complete b r h k)).lift d
  have l : (fun i => liftMark d (tag Z _ (h i))) = e :=
    funext fun i => markEq ((taggedLift _ _ _).trans (he i))
  have m : liftMark d (tag Z _ k) = p := markEq ((taggedLift _ _ _).trans hp)
  have lj {P Q : C} (a : Mark Z P) (c : Mark Z Q) :
      liftMark d (joinM b a c) = joinM b (liftMark d a) (liftMark d c) := by
    cases b
    · exact lift_prod d a c
    · exact lift_prod d c a
  simp only [lj,pack,lift_fold,l,m] at u
  exact u

lemma taggedSq (f : ∀ i, Z i ⟶ Y i) (i : K) (h : Z i = A) (k : Y i = D)
    (g : A ⟶ D) (e : HEq (f i) g) : Sq f (tag Z i h) (tag Y i k) g := by
  subst A D
  rw [← eq_of_heq e]
  exact pts f i

lemma naturalIso (b : Bool) (r : Frame x I) (h : ∀ i, Z (r.idx i) = V i) (k : Z r.pt = A)
    (h' : ∀ i, Y (r.idx i) = W i) (k' : Y r.pt = D)
    (f : ∀ i, Z i ⟶ Y i) (g : ∀ i, V i ⟶ W i) (l : A ⟶ D)
    (eg : ∀ i, HEq (f (r.idx i)) (g i)) (el : HEq (f r.pt) l) :
    (tensors C).map f ≫ (isolate b r h' k').hom =
      (isolate b r h k).hom ≫ times b ((tensors C).map g) l := by
  have p := Sq.map (Z := V) (W := W) (g := g)
    (a := fun i => tag Z _ (h i)) (b := fun i => tag Y _ (h' i))
    (fun i => taggedSq f _ _ _ _ (eg i)) (shape I)
  have q := taggedSq f _ k k' l el
  refine square (Sq.map (pts f) (shape _)) ?_ (allFull Z)
    (cmp_str _ _ (allFull Z) (complete b r h k))
    (cmp_str _ _ (allFull Y) (complete b r h' k'))
  cases b
  · exact p.tensor q
  · exact q.tensor p

abbrev sep (b : Bool) (B : ModuleColor → C) (r : Frame x I) :=
  isolate (Z := B ∘ x) (V := const (B a) I) b r
    (fun i => congrArg B (r.alg i)) (congrArg B r.mod)

lemma reindex (b : Bool) (B : ModuleColor → C) (e : L ≃ K)
    (r : Frame x I) (s : Frame (x ∘ e) J) (d : J ≃ I)
    (h : ∀ j, e (s.idx j) = r.idx (d j)) :
    ((tensors C).perm e (B ∘ x)).hom ≫ (sep b B r).hom =
      (sep b B s).hom ≫ times b (perm (tensors C) (B a) d).hom (𝟙 (B m)) := by
  let X := B ∘ x
  let u := fun i => tag X (r.idx i) (congrArg B (r.alg i))
  let p := tag X r.pt (congrArg B r.mod)
  have t := structural (Z := B ∘ (x ∘ e)) (V := const (B a) J) b s
    (fun i => congrArg B (s.alg i)) (congrArg B s.mod)
    (fun i => point X (e i)) (fun j => u (d j)) p
    (fun j => congrArg Tree.leaf (h j)) (congrArg Tree.leaf (uniquePt r (k := e s.pt) s.mod))
  exact uniq (perFull e X)
    ((per (point X) e).seq (cmp_str _ _ (allFull X)
      (complete (Z := X) (V := const (B a) I) b r (fun i => congrArg B (r.alg i)) (congrArg B r.mod))))
    (t.seq (combine (per (Z := const (B a) I) u d) (Str.id p)))

lemma unary (b : Bool) (B : ModuleColor → C) (r : Frame (fun _ : U.{w} => m) E.{w}) :
    (sep b B r).hom ≫ times b (empty (tensors C) (B a)).hom (𝟙 (B m)) ≫ (unitor b (B m)).hom =
      ((tensors C).one (B m)).hom := by
  let X := const (B m) U.{w}
  let u := fun i => tag X (r.idx i) (congrArg B (r.alg i))
  let p := point X PUnit.unit
  have t := structural (Z := X) (V := const (B a) E) b r
    (fun i => congrArg B (r.alg i)) (congrArg B r.mod) (point X) u p
    (fun _ => rfl) rfl
  have q := combine (b := b) (emptyStr (Z := const (B a) E) u) (Str.id p)
  refine uniq (allFull X) (t.seq (q.seq ?_)) (cmp_str _ _ (allFull X) (oneFull X))
  cases b
  · exact leftStr p
  · exact rightStr p

lemma associativity (b : Bool) (u : Mark X A) (v : Mark X D) (p : Mark X F) :
    Str (joinM b (joinM b u v) p) (joinM b u (joinM b v p)) (assoc b A D F).hom := by
  cases b
  · exact assocStr u v p
  · obtain ⟨q,h⟩ := assocStr p v u
    refine ⟨q.rev,?_⟩
    change eqToHom (AssAlg.Model.prod p (AssAlg.Model.prod v u)).eq ≫ (α_ F D A).inv =
      (q.iso X).inv ≫ eqToHom (AssAlg.Model.prod (AssAlg.Model.prod p v) u).eq
    rw [Iso.comp_inv_eq,Category.assoc,h,Iso.inv_hom_id_assoc]

lemma cutting (b : Bool) (A : C) (u : I → Mark X A) (v : J → Mark X A) :
    Str (pack (Z := const A (I ⊕ J)) (Sum.elim u v))
      (joinM b (pack (Z := const A I) u) (pack (Z := const A J) v))
      (cut (tensors C) cuts b A I J).hom := by
  cases b
  · exact cutStr (V := const A (I ⊕ J)) (Sum.elim u v)
  · let d := Sum.elim v u
    have e : Sum.elim u v = fun i => d (Equiv.sumComm I J i) := by
      funext i; cases i <;> rfl
    rw [e]
    exact (per (Z := const A (J ⊕ I)) d (Equiv.sumComm I J)).seq
      (cutStr (V := const A (J ⊕ I)) d)

/-- Both orientations use the same tree presentation as the associative algebra theorem. -/
def mixed (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    (b : Bool) : Mixed (tensors.{w} C) cuts b where
  split B := sep b B
  permute B := reindex b B
  unary := unary b
  natural := by
    intro B B' f K I _ _ x r
    have hf (i j : ModuleColor) (e : i = j) : HEq (f i) (f j) := by subst j; rfl
    exact naturalIso (Z := B ∘ x) (Y := B' ∘ x) (V := const (B a) I) (W := const (B' a) I)
      b r (fun i => congrArg B (r.alg i)) (congrArg B r.mod)
      (fun i => congrArg B' (r.alg i)) (congrArg B' r.mod)
      (fun k => f (x k)) (fun _ => f a) (f m)
      (fun i => hf _ _ (r.alg i)) (hf _ _ r.mod)
  distribute := by
    intro B K I J _ _ _ D _ y x r s t ht hs f g l ha hg hl
    let T := tensors.{w} C
    let R := fun i => D (r.idx i)
    let z := fun p : Sigma D => x p.1 p.2
    let X := B ∘ z
    let Z := fun k => T.obj (B ∘ x k)
    let V := fun i => pow T (B a) (R i)
    have eqV (i : I) : Z (r.idx i) = V i :=
      congrArg (fun F : D (r.idx i) → C => T.obj F) (funext fun j => congrArg B (ha i j))
    have nat := naturalIso (Z := Z) (Y := B ∘ y) (V := V) (W := const (B a) I)
      b r eqV rfl (fun i => congrArg B (r.alg i)) (congrArg B r.mod)
      f g ((sep b B s).hom ≫ l) hg hl
    let u := fun i (j : R i) => tag X ⟨r.idx i,j⟩ (congrArg B (ha i j))
    let v := fun j => tag X ⟨r.pt,s.idx j⟩ (congrArg B (s.alg j))
    let p := tag X ⟨r.pt,s.pt⟩ (congrArg B s.mod)
    let d := fun k (j : D k) => point X ⟨k,j⟩
    let w := fun k => pack (Z := B ∘ x k) (d k)
    let e := fun i => pack (Z := const (B a) (R i)) (u i)
    let U := fun q : Sigma R => u q.1 q.2
    have he (i : I) : (w (r.idx i)).tree = (e i).tree := by
      unfold w e pack
      rw [fold_tree,fold_tree]
      rfl
    have outer := structural (Z := Z) (V := V) b r eqV rfl w e (w r.pt) he rfl
    have inner := structural (Z := B ∘ x r.pt) (V := const (B a) J) b s
      (fun j => congrArg B (s.alg j)) (congrArg B s.mod) (d r.pt) v p (fun _ => rfl) rfl
    have flatStr := structural (Z := X) (V := const (B a) (Sigma R ⊕ J)) b t
      (fun j => congrArg B (t.alg j)) (congrArg B t.mod) (point X) (Sum.elim U v) p
      (by
        rintro (⟨i,j⟩|j)
        · exact congrArg Tree.leaf (ht i j)
        · exact congrArg Tree.leaf (hs j))
      (congrArg Tree.leaf (uniquePt t (k := ⟨r.pt,s.pt⟩) s.mod).symm)
    -- Compare paths on the flattened labels before applying the arbitrary block maps.
    have lhs := (AssAlg.Model.split (D := D) (V := fun k => B ∘ x k) d).seq outer
    have left := lhs.seq (combine (b := b) (Str.id (pack (Z := V) e)) inner)
    have rhs := flatStr.seq ((combine (b := b) (cutting b (B a) U v) (Str.id p)).seq
      ((associativity b _ _ _).seq (combine (b := b)
        (AssAlg.Model.split (D := R) (V := fun i => const (B a) (R i)) u) (Str.id _))))
    have eq := uniq (allFull X) left rhs
    unfold Specs.JointFoundations.FND08.OneSided.group blocks
    rw [Category.assoc]
    erw [nat]
    have fac := tc (b := b) (𝟙 (T.obj V)) (sep b B s).hom (T.map (X := V) (Y := const (B a) I) g) l
    rw [Category.id_comp] at fac
    erw [← fac,← Category.assoc,← Category.assoc,eq]
    have reass := fun {P Q : C} (i : P ⟶ Q) (j : Q ⟶ pair b (T.obj V) (pair b (pow T (B a) J) (B m))) =>
      Category.assoc i j (times b (T.map (X := V) (Y := const (B a) I) g) l)
    erw [reass,reass,reass,tc,Category.id_comp]
    rfl
end Comparison

theorem specialization : Specs.JointFoundations.FND08.OneSided.Specialization := by
  intro C _ _ _
  refine ⟨AssAlg.Model.tensors C, AssAlg.Model.coh, AssAlg.Model.cuts, fun b => ?_⟩
  exact ⟨Comparison.mixed C b, classification C _ AssAlg.Model.coh AssAlg.Model.cuts b _⟩

end JointFoundations.FND08.OneSided
