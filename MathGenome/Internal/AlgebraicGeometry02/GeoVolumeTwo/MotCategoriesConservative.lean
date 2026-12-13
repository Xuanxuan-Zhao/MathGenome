import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCategoriesConservative
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCopowers
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotKan

/-!
# Conservativity of the complete Segal nerve

For a functor f, the vertices of P f are triples (y, x, f x → y).
We restrict to vertices whose displayed arrow is invertible. The projection
to y on this full subcomplex is a trivial fibration.

* The level-one test gives the object test by retraction along identity arrows.
  For either test the mapping path projection on cores is trivial by the
  relative homotopy test of MotKan.
* To lift arrows with fixed endpoints, first apply the level-one projection.
  This can move the endpoints. Use the object projection to connect each new
  endpoint to its prescribed value relative to the parameter boundary.
  Two relative triangle fillers transport the arrow along these paths.
* Border.relativeLift promotes these fixed-endpoint lifts to lifts of diagrams.
  A section gives an inverse, with one comparison read off from the displayed
  arrow and the other from a vertical homotopy to the identity-arrow lift.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotCategoriesConservative
open Mot MotMappingCore Pointwise SSet.HomotopyCategory
variable {C A B D T U : SSet.{u}}
def invertible {C : SSet.{u}} (a : C _⦋1⦌) : Prop :=
  IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' a))

def core (C : SSet.{u}) : C.Subcomplex where
  obj n := { x | ∀ a : ⦋1⦌ ⟶ n.unop,
    invertible (C.map a.op x) }
  map := by
    intro n m f x hx a
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact hx (a ≫ f.unop)
lemma coreEdge (x : (core C).toSSet _⦋1⦌) : Good x.val := by
  have h := x.property (𝟙 ⦋1⦌)
  change Good (C.map (𝟙 _) x.val) at h
  simpa using h

def toCore (f : A ⟶ C) (h : ∀ a : A _⦋1⦌, Good (f.app _ a)) : A ⟶ (core C).toSSet where
  app n := ↾fun x => ⟨f.app n x, by
    intro a
    change Good (C.map a.op (f.app n x))
    rw [← NatTrans.naturality_apply]
    exact h _⟩
  naturality := by
    intro n m a
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply f a x

lemma goodComposite (t : C _⦋2⦌) (h : Good (C.δ 2 t)) (k : Good (C.δ 0 t)) :
    Good (C.δ 1 t) := by
  let a := Edge.mk' (C.δ 2 t)
  let b := Edge.mk (C.δ 0 t) (x₀ := C.δ 0 (C.δ 2 t)) (x₁ := C.δ 0 (C.δ 0 t))
    (δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).symm rfl
  let c := Edge.mk (C.δ 1 t) (x₀ := C.δ 1 (C.δ 2 t)) (x₁ := C.δ 0 (C.δ 0 t))
    (δ_comp_δ_apply (i := 1) (j := 1) (by decide) t).symm
    (δ_comp_δ_apply (i := 0) (j := 0) (by decide) t)
  have : IsIso (homMk a) := h
  have : IsIso (homMk b) := (good_iff b).mp k
  apply (good_iff c).mpr
  rw [← homMk_comp_homMk (show a.CompStruct b c from .mk t rfl rfl rfl)]
  infer_instance

lemma triangleCore (t : C _⦋2⦌) (h : ∀ i, Good (C.δ i t)) :
    t ∈ (core C).obj (op ⦋2⦌) := by
  intro a
  change Good (C.map a.op t)
  have alt : (∃ i : Fin 3, a = SimplexCategory.δ i) ∨
      ∃ b : ⦋0⦌ ⟶ ⦋2⦌, a = SimplexCategory.σ 0 ≫ b := by
    let i := a.toOrderHom 0
    let j := a.toOrderHom 1
    have le : i ≤ j := a.toOrderHom.monotone (by decide)
    have e : a = stdSimplex.objEquiv (stdSimplex.edge.{0} 2 i j le) := by
      ext x
      fin_cases x <;> rfl
    rw [e]
    clear e
    clear_value i j
    fin_cases i <;> fin_cases j
    · refine Or.inr ⟨SimplexCategory.const _ _ 0, ?_⟩
      ext k; fin_cases k <;> rfl
    · refine Or.inl ⟨2, ?_⟩
      ext k; fin_cases k <;> rfl
    · refine Or.inl ⟨1, ?_⟩
      ext k; fin_cases k <;> rfl
    · exfalso; revert le; decide
    · refine Or.inr ⟨SimplexCategory.const _ _ 1, ?_⟩
      ext k; fin_cases k <;> rfl
    · refine Or.inl ⟨0, ?_⟩
      ext k; fin_cases k <;> rfl
    · exfalso; revert le; decide
    · exfalso; revert le; decide
    · refine Or.inr ⟨SimplexCategory.const _ _ 2, ?_⟩
      ext k; fin_cases k <;> rfl
  rcases alt with ⟨i,rfl⟩ | ⟨b,rfl⟩
  · exact h i
  · rw [op_comp,Functor.map_comp,ConcreteCategory.comp_apply]
    exact goodConstant _ _

lemma coreAllGood [C.Quasicategory] : AllGood (core C).toSSet := by
  apply all_of_split
  intro x
  let e := Edge.mk' x.val
  have : IsIso (homMk e) := coreEdge x
  have inv_good : IsIso (inv (homMk e)) := inferInstance
  obtain ⟨a,ha⟩ := representative (inv (homMk e))
  obtain ⟨s⟩ := triangle e a (.id _) (by erw [ha,IsIso.hom_inv_id,homMk_id])
  refine ⟨⟨s.simplex,triangleCore _ ?_⟩,Subtype.ext s.d₂,Subtype.ext s.d₁⟩
  intro i
  fin_cases i
  · change Good (C.δ 0 s.simplex)
    erw [s.d₀]
    apply (good_iff a).mpr
    rw [ha]
    exact inv_good
  · exact s.d₁.symm ▸ goodConstant C (C.δ 1 x.val)
  · exact s.d₂.symm ▸ coreEdge x

lemma hornGood {n : ℕ} {i : Fin (n+3)} (H : (Λ[n+2,i] : SSet.{u}) ⟶ (core C).toSSet)
    (f : Δ[n+2] ⟶ C) (w : H ≫ (core C).ι = Λ[n+2,i].ι ≫ f)
    (x : (Λ[n+2,i] : SSet.{u}) _⦋1⦌) : Good (f.app _ x.val) := by
  have e : (H.app _ x).val = f.app _ x.val :=
    congrArg (fun p : (Λ[n+2,i] : SSet.{u}) ⟶ C => p.app _ x) w
  rw [← e]
  exact coreEdge _

lemma coreQuasi [C.Quasicategory] : (core C).toSSet.Quasicategory where
  hornFilling' n i H hi hl := by
    obtain ⟨f,w⟩ := Quasicategory.hornFilling hi hl (H ≫ (core C).ι)
    have good : ∀ x : Δ[n+2] _⦋1⦌, Good (f.app _ x) := by
      cases n with
      | zero =>
        have : i = 1 := by revert hi hl; fin_cases i <;> decide
        subst i
        obtain ⟨t,rfl⟩ := SSet.yonedaEquiv.symm.surjective f
        have hg : ∀ j : Fin 3, j ≠ 1 → Good (C.δ j t) := by
          intro j hj
          have e := congrArg (fun p => horn.ι 1 j hj ≫ p) w
          rw [← Category.assoc,← Category.assoc,horn.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm] at e
          have v := congrArg SSet.yonedaEquiv e
          rw [Equiv.apply_symm_apply] at v
          rw [← v,SSet.yonedaEquiv_comp]
          exact coreEdge _
        have ht := triangleCore t (fun j => by
          by_cases h : j = 1
          · subst j; exact goodComposite t (hg 2 (by decide)) (hg 0 (by decide))
          exact hg j h)
        intro x
        exact ht (stdSimplex.objEquiv x)
      | succ n =>
        intro x
        let a := stdSimplex.objEquiv x
        let y := horn.edge₃.{u} (n+3) i (a.toOrderHom 0) (a.toOrderHom 1)
          (a.toOrderHom.monotone (by decide)) (by omega)
        have e : x = y.val := by
          apply stdSimplex.objEquiv.injective
          ext k
          fin_cases k <;> rfl
        rw [e]
        exact hornGood H f w y
    refine ⟨toCore f good,?_⟩
    ext m x
    apply Subtype.ext
    exact congrArg (fun p : (Λ[n+2,i] : SSet.{u}) ⟶ C => p.app m x) w

theorem coreKan [C.Quasicategory] : (core C).toSSet.KanComplex := by
  have := coreQuasi (C := C)
  exact kanOfGood coreAllGood
def mapCore (f : A ⟶ B) : (core A).toSSet ⟶ (core B).toSSet :=
  toCore ((core A).ι ≫ f) (fun x => good_map f (coreEdge x))


open Mot.MappingCore Mot.MappingUniversal MotMappingPointwise MotMappingPointwise.Border Comparison
open Frame
attribute [local instance] coreKan

abbrev Clean (a : T ⟶ C) := ∀ e : T _⦋1⦌, Good (a.app _ e)
abbrev Valid (a : T ⟶ Arr C) := Good ((Pointwise.flip T C 1).symm a)

lemma constantClean (x : Vertex C) : Clean (SSet.const (X := T) x) := by
  intro e
  exact (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => C.map f.op x) (Subsingleton.elim _ (SimplexCategory.σ 0))).symm ▸
    goodConstant C x

lemma validAt (a : T ⟶ Arr C) (h : Valid a) (x : Vertex T) :
    Good (readSimplex (SSet.const x ≫ a)) := by
  have k := good_map (evaluate C x) h
  rw [eval_flip] at k
  rw [const_comp]
  exact k

lemma validOf [C.Quasicategory] (a : T ⟶ Arr C)
    (h : ∀ x : Vertex T, Good (readSimplex (SSet.const x ≫ a))) : Valid a := by
  apply detect
  intro x
  rw [eval_flip]
  have w := h x; rw [const_comp] at w; exact w

lemma cleanArr [C.Quasicategory] (a : T ⟶ Arr C)
    (s : Clean (a ≫ src C)) (t : Clean (a ≫ tgt C)) : Clean a := by
  intro e
  apply detect
  intro x
  obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i
  · exact s e
  · exact t e

/-- A family of equivalences varying through equivalences factors through the core. -/
lemma cleanUn [C.Quasicategory] (a : T ⟶ Arr C) (s : Clean (a ≫ src C))
    (t : Clean (a ≫ tgt C)) (h : Valid a) : Clean (uncurry a) := by
  rintro ⟨x,y⟩
  let z : (Δ[1] ⊗ T) _⦋2⦌ := ((Δ[1] : SSet.{u}).σ 1 x, T.σ 0 y)
  have e : (Δ[1] ⊗ T).δ 1 z = (x,y) :=
    Prod.ext (δ_comp_σ_self_apply 1 x) (δ_comp_σ_succ_apply 0 y)
  rw [← e,δ_naturality_apply]
  apply goodComposite <;> rw [← δ_naturality_apply]
  · let j := T.δ 1 y
    have w : (Δ[1] ⊗ T).δ 2 z =
        (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const j)).app _ x := by
      refine Prod.ext (δ_comp_σ_succ_apply 1 x) ?_
      exact (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) y).trans
        (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => T.map f.op j) (Subsingleton.elim _ _))
    rw [w]
    let d := (ρ_ _).inv ≫ uncurry (SSet.const (X := pt) j ≫ a)
    have hd : Good (SSet.yonedaEquiv d) := validAt a h j
    have eq : d = CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const j) ≫ uncurry a := by
      unfold d; rw [uncurry_natural_left]; rfl
    rw [eq] at hd
    change Good (((CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const j)) ≫ uncurry a).app _ x)
    generalize CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const j) ≫ uncurry a = p at *
    let b := stdSimplex.objEquiv x
    have alt : b = 𝟙 _ ∨ b = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 ∨
        b = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 := by
      have le := b.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
      have c : ∀ i j : Fin 2, i ≤ j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) := by decide
      rcases c _ _ le with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
      · left; ext k : 3; fin_cases k; exact l; exact r
      · right; left; ext k : 3; fin_cases k; exact l; exact r
      · right; right; ext k : 3; fin_cases k; exact l; exact r
    have eq' : p.app _ x = C.map b.op (SSet.yonedaEquiv p) := by
      conv => lhs; rw [← SSet.yonedaEquiv.symm_apply_apply p]
      rfl
    rw [eq']
    rcases alt with u|u|u
    · simpa [u] using hd
    all_goals rw [u,op_comp,Functor.map_comp,ConcreteCategory.comp_apply]; exact goodConstant _ _
  · have w : (Δ[1] ⊗ T).δ 0 z =
        (CartesianMonoidalCategory.lift (SSet.const ((Δ[1] : SSet.{u}).δ 0 x)) (𝟙 T)).app _ y := by
      refine Prod.ext ?_ (δ_comp_σ_self_apply 0 y)
      exact (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) x).trans
        (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => (Δ[1] : SSet.{u}).map f.op ((Δ[1] : SSet.{u}).δ 0 x)) (Subsingleton.elim _ _))
    rw [w]
    exact good_map (evaluate C ((Δ[1] : SSet.{u}).δ 0 x)) (cleanArr a s t y)


abbrev P (f : A ⟶ C) := Frame 1 f
abbrev π (f : A ⟶ C) : P f ⟶ C := proj
abbrev M (f : A ⟶ C) := P (mapCore f)
abbrev down (f : A ⟶ C) : M f ⟶ (core C).toSSet := π _

lemma frameTrivial (f : A ⟶ C) (h : Mot.Kan.HomotopyTest f) : Mot.Kan.Trivial (π f) := by
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a b} w => ?_⟩
  let e := a ≫ line
  have s : e ≫ src C = (a ≫ tip) ≫ f := (Frame.sides a).2
  have t : e ≫ tgt C = ∂Δ[n].ι ≫ b := (Frame.sides a).1.trans w.w
  obtain ⟨d,H,u,v,z,l⟩ := h n (a ≫ tip) b ((β_ _ _).hom ≫ uncurry e)
    (by rw [← Category.assoc]; exact (end_uncurry e 0).trans s)
    (by rw [← Category.assoc]; exact (end_uncurry e 1).trans t)
  let r := curry ((β_ _ _).hom ≫ H)
  have r₀ : r ≫ src C = d ≫ f := by
    rw [src,← end_uncurry]; unfold r; rw [uncurry_curry,← Category.assoc]; exact v
  have r₁ : r ≫ tgt C = b := by
    rw [tgt,← end_uncurry]; unfold r; rw [uncurry_curry,← Category.assoc]; exact z
  obtain ⟨q,hq,hx,he⟩ := Frame.make 1 f b d r r₁ r₀
  refine ⟨⟨q,Frame.ext ?_ ?_ ?_,hq⟩⟩
  · rw [Category.assoc,hq]; exact w.w.symm
  · rw [Category.assoc,hx,u]
  · rw [Category.assoc,he]
    apply uncurry_injective
    rw [uncurry_natural_left]; unfold r; rw [uncurry_curry]
    change (β_ _ _).hom ≫ (∂Δ[n].ι ▷ _) ≫ H = uncurry e
    rw [l,← Category.assoc,SymmetricCategory.symmetry,Category.id_comp]

lemma stillComp (p : A ⟶ C) : diagonal Δ[1] A ≫ act p = p ≫ diagonal Δ[1] C := by
  apply uncurry_injective
  rw [diagonal,diagonal,act,uncurry_natural_right,uncurry_natural_left,uncurry_curry,uncurry_curry]
  rfl

/-- The source retract of the arrow test gives the object test, including its boundary homotopies. -/
lemma sectionHT (f : A ⟶ C) (h : Mot.Kan.HomotopyTest (mapCore (act f))) :
    Mot.Kan.HomotopyTest (mapCore f) := by
  let i := mapCore (diagonal Δ[1] A)
  let j := mapCore (diagonal Δ[1] C)
  let r := mapCore (src A)
  let s := mapCore (src C)
  have u : i ≫ mapCore (act f) = mapCore f ≫ j := congrArg mapCore (stillComp f)
  have v : mapCore (act f) ≫ s = r ≫ mapCore f := by
    have k := ev (𝟙 (Arr A)) f 0
    simp only [Category.id_comp] at k
    exact congrArg mapCore k
  have l (X : SSet.{u}) : diagonal Δ[1] X ≫ src X = 𝟙 _ := by
    rw [src,← end_uncurry,diagonal,uncurry_curry]; rfl
  have ir : i ≫ r = 𝟙 _ := congrArg mapCore (l A)
  have js : j ≫ s = 𝟙 _ := congrArg mapCore (l C)
  intro n a b H h₀ h₁
  obtain ⟨d,K,w,x,y,z⟩ := h n (a ≫ i) (b ≫ j) (H ≫ j)
    (by rw [← Category.assoc,h₀,Category.assoc,Category.assoc,u])
    (by rw [← Category.assoc,h₁,Category.assoc])
  exact ⟨d ≫ r,K ≫ s,by rw [← Category.assoc,w,Category.assoc,ir,Category.comp_id],
    by rw [← Category.assoc,x,Category.assoc,v,Category.assoc],
    by rw [← Category.assoc,y,Category.assoc,js,Category.comp_id],
    by rw [← Category.assoc,z,Category.assoc,js,Category.comp_id]⟩


lemma includeM (f : A ⟶ C) :
    ∃ k : M f ⟶ P f, k ≫ π f = down f ≫ (core C).ι ∧
      k ≫ tip = tip ≫ (core A).ι ∧ k ≫ line = line ≫ act (core C).ι := by
  have s := Frame.sides (𝟙 (M f))
  simp only [Category.id_comp] at s
  refine Frame.make 1 f _ _ _ ?_ ?_
  · change (_ ≫ act _) ≫ tgt _ = _
    rw [tgt,ev]; exact congrArg (· ≫ (core C).ι) s.1
  · change (_ ≫ act _) ≫ src _ = _
    rw [src,ev]; exact congrArg (· ≫ (core C).ι) s.2

def Eligible {f : A ⟶ C} (a : T ⟶ P f) : Prop :=
  Clean (a ≫ π f) ∧ Clean (a ≫ tip) ∧ Valid (a ≫ line)

lemma liftM [C.Quasicategory] {f : A ⟶ C} (k : M f ⟶ P f)
    (kp : k ≫ π f = down f ≫ (core C).ι)
    (kt : k ≫ tip = tip ≫ (core A).ι) (kl : k ≫ line = line ≫ act (core C).ι)
    (a : T ⟶ P f) (h : Eligible a) : ∃ z : T ⟶ M f, z ≫ k = a := by
  let b := toCore _ h.1
  let x := toCore _ h.2.1
  have s : (a ≫ line) ≫ src C = (a ≫ tip) ≫ f := (Frame.sides a).2
  have t : (a ≫ line) ≫ tgt C = a ≫ π f := (Frame.sides a).1
  have hu := cleanUn (a ≫ line) (by rw [s]; exact fun e => good_map f (h.2.1 e))
    (by rw [t]; exact h.1) h.2.2
  let d := curry (toCore _ hu)
  have hd : d ≫ act (core C).ι = a ≫ line := by
    apply uncurry_injective
    rw [act,uncurry_natural_right]; unfold d; rw [uncurry_curry]; rfl
  obtain ⟨z,p,q,r⟩ := Frame.make 1 (mapCore f) b x d
    (by apply (cancel_mono (core C).ι).mp
        rw [show atI 1 _ = evalAt _ 1 1 from rfl,← ev,hd]; exact t)
    (by apply (cancel_mono (core C).ι).mp
        rw [show atI (Fin.rev (1 : Fin 2)) _ = evalAt _ 1 0 from rfl,← ev,hd]; exact s)
  refine ⟨z,Frame.ext ?_ ?_ ?_⟩
  · change (z ≫ k) ≫ π f = _
    rw [Category.assoc,kp,← Category.assoc]; exact congrArg (· ≫ (core C).ι) p
  · rw [Category.assoc,kt,← Category.assoc,q]; rfl
  · rw [Category.assoc,kl,← Category.assoc,r,hd]

lemma dropValid [C.Quasicategory] {f : A ⟶ C} (z : T ⟶ M f) :
    Valid (z ≫ line ≫ act (core C).ι) := by
  rw [← Category.assoc]
  unfold Valid act
  rw [flip_map]
  exact good_map _ (kanGood _ _)

lemma liftFrame [C.Quasicategory] {f : A ⟶ C} (h : Mot.Kan.Trivial (down f))
    (i : U ⟶ T) [Mono i] (a : U ⟶ P f) (b : T ⟶ C)
    (ha : Eligible a) (hb : Clean b) (w : a ≫ π f = i ≫ b) :
    ∃ z : T ⟶ P f, i ≫ z = a ∧ z ≫ π f = b ∧ Eligible z := by
  obtain ⟨k,kp,kt,kl⟩ := includeM f
  obtain ⟨d,rfl⟩ := liftM k kp kt kl a ha
  have sq : CommSq d i (down f) (toCore _ hb) := by
    constructor
    apply (cancel_mono (core C).ι).mp
    rw [Category.assoc,kp] at w
    rw [Category.assoc]; exact w
  have : HasLiftingProperty i (down f) := h _ (show Mono i by infer_instance)
  have r : (sq.lift ≫ k) ≫ π f = b := by
    rw [Category.assoc,kp,← Category.assoc,sq.fac_right]; rfl
  refine ⟨sq.lift ≫ k,by rw [← Category.assoc,sq.fac_left],r,?_,?_,?_⟩
  · rw [r]; exact hb
  · rw [Category.assoc,kt]; exact fun e => coreEdge _
  · rw [Category.assoc,kl]; exact dropValid _


lemma vertical {p : A ⟶ C} (h : Mot.Kan.Trivial p)
    (i : U ⟶ T) [Mono i] (a b : T ⟶ A) (w : a ≫ p = b ≫ p) (e : i ≫ a = i ≫ b) :
    ∃ d : T ⟶ Arr A, d ≫ src A = a ∧ d ≫ tgt A = b ∧
      i ≫ d = still (i ≫ a) ∧ d ≫ act p = still (a ≫ p) := by
  have := MotKan.trivialFib p h
  let t := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i ∂Δ[1].ι
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  have : HasLiftingProperty t.ι p := by
    rw [internalHomAdjunction₂.hasLiftingProperty_iff _ q]
    exact (MotKan.boundary _).mpr ((MotKan.restriction i p q).2 (.inr h)) 1
  obtain ⟨H,h₀,h₁,l,r⟩ := MotKan.relativePath i p t a b (i ≫ a) (fst _ _ ≫ a ≫ p)
    rfl e.symm (by simp) (by simp [w]) (by rfl)
  refine ⟨curry ((β_ _ _).hom ≫ H),?_,?_,?_,?_⟩
  · rw [src,← end_uncurry,uncurry_curry,← Category.assoc]; exact h₀
  · rw [tgt,← end_uncurry,uncurry_curry,← Category.assoc]; exact h₁
  · apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,still,uncurry_curry]
    change (β_ _ _).hom ≫ (i ▷ _) ≫ H = _
    rw [l]; rfl
  · apply uncurry_injective
    rw [act,uncurry_natural_right,uncurry_curry,still,uncurry_curry,Category.assoc,r]; rfl

lemma correct [A.Quasicategory] [C.Quasicategory] {f : A ⟶ C} (h : Mot.Kan.Trivial (down f))
    (i : U ⟶ T) [Mono i] (a b : T ⟶ P f) (ha : Eligible a) (hb : Eligible b)
    (w : a ≫ π f = b ≫ π f) (e : i ≫ a = i ≫ b) :
    ∃ d : T ⟶ Arr (P f), d ≫ src _ = a ∧ d ≫ tgt _ = b ∧
      i ≫ d = still (i ≫ a) ∧ d ≫ act (π f) = still (a ≫ π f) ∧ Valid d := by
  obtain ⟨k,kp,kt,kl⟩ := includeM f
  obtain ⟨x,rfl⟩ := liftM k kp kt kl a ha
  obtain ⟨y,rfl⟩ := liftM k kp kt kl b hb
  have m : Mono k := by
    constructor
    intro Z a b l
    apply Frame.ext
    · apply (cancel_mono (core C).ι).mp
      change (a ≫ down f) ≫ _ = (b ≫ down f) ≫ _
      rw [Category.assoc a,Category.assoc b,← kp,← Category.assoc,l,Category.assoc]
    · apply (cancel_mono (core A).ι).mp
      rw [Category.assoc a,Category.assoc b,← kt,← Category.assoc,l,Category.assoc]
    · apply uncurry_injective
      apply (cancel_mono (core C).ι).mp
      rw [← uncurry_natural_right,← uncurry_natural_right]
      congr 1
      rw [Category.assoc,Category.assoc,← show k ≫ line = line ≫ (ihom Δ[1]).map (core C).ι from kl,
        ← Category.assoc,l,Category.assoc]
  rw [Category.assoc,Category.assoc,kp,← Category.assoc x,← Category.assoc y,cancel_mono] at w
  rw [← Category.assoc,← Category.assoc,cancel_mono] at e
  obtain ⟨d,s,t,l,r⟩ := vertical h i x y w e
  have : ((core C).toSSet ⊗ (core A).toSSet).KanComplex := productKan
  have : (M f).KanComplex := pathsKan _ _
  refine ⟨d ≫ act k,by rw [src,ev,s],by rw [tgt,ev,t],?_,?_,?_⟩
  · rw [← Category.assoc,l,stillPost,Category.assoc]
  · rw [actComp,kp,← actComp,r,stillPost,Category.assoc x,Category.assoc x,kp]
  · unfold Valid act
    rw [flip_map]
    exact good_map _ (kanGood _ _)


abbrev ed (a : T ⟶ Arr C) := (Pointwise.flip T C 1).symm a

lemma edFace (a : T ⟶ Arr C) (j : Fin 2) :
    (Mapping T C).δ j (ed a) = Named (a ≫ evalAt C 1 j.rev) := by
  apply (Pointwise.flip T C 0).injective
  rw [ed,flip_ends,Pointwise.flip_def,yonedaEquiv_symm_zero,constName,
    uncurry_natural_left,name,uncurry_curry,diagonal,← curry_natural_left,← curry_natural_left]
  rfl

lemma edStill (a : T ⟶ C) : ed (still a) = (Mapping T C).σ 0 (Named a) := by
  apply (Pointwise.flip T C 1).injective
  rw [ed,Equiv.apply_symm_apply,Pointwise.flip_def,← stdSimplex.σ_comp_yonedaEquiv_symm,
    yonedaEquiv_symm_zero,constName,uncurry_natural_left,uncurry_natural_left,name,uncurry_curry]
  rfl

lemma edValid (a : T ⟶ Arr C) (h : Valid a) : NaturallyEquivalent (a ≫ src C) (a ≫ tgt C) := by
  let e : Edge (Named (a ≫ src C)) (Named (a ≫ tgt C)) :=
    Edge.mk (ed a) (edFace a 1) (edFace a 0)
  have : IsIso (homMk e) := (good_iff e).mp h
  exact ⟨asIso (homMk e)⟩

/-- Compose on the right, then divide by the equivalence on the left. -/
lemma moveRaw [A.Quasicategory] [C.Quasicategory] (p : A ⟶ C) [InnerFibration p]
    (a l r : A _⦋1⦌) (u : A.δ 1 l = A.δ 1 a) (v : A.δ 1 r = A.δ 0 a) (hl : Good l)
    (s : p.app _ l = C.σ 0 (C.δ 1 (p.app _ a)))
    (t : p.app _ r = C.σ 0 (C.δ 0 (p.app _ a))) :
    ∃ b : A _⦋1⦌, A.δ 1 b = A.δ 0 l ∧ A.δ 0 b = A.δ 0 r ∧ p.app _ b = p.app _ a := by
  obtain ⟨x,h₀,h₂,hx⟩ := lift21 p (C.σ 1 (p.app _ a)) r a v
    (t.trans (δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) _).symm)
    (δ_comp_σ_succ_apply 1 _).symm
  obtain ⟨y,k₂,k₁,hy⟩ := relativeTwo p l (A.δ 1 x) hl
    (by rw [u,← h₂]; exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) x).symm)
    (C.σ 0 (p.app _ a))
    ((δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans s.symm)
    (by rw [δ_naturality_apply,hx]; exact (δ_comp_σ_succ_apply 0 _).trans (δ_comp_σ_self_apply 1 _).symm)
  refine ⟨A.δ 0 y,?_,?_,?_⟩
  · rw [← k₂]; exact (δ_comp_δ_apply (i := 0) (j := 1) (by decide) y).symm
  · rw [← h₀,← show A.δ 0 (A.δ 1 y) = A.δ 0 (A.δ 0 y) from
        δ_comp_δ_apply (i := 0) (j := 0) (by decide) y,k₁]
    exact δ_comp_δ_apply (i := 0) (j := 0) (by decide) x
  · rw [δ_naturality_apply,hy]; exact δ_comp_σ_self_apply 0 _

/-- The pullback of mapping objects records both the boundary and the image under p. -/
lemma move [A.Quasicategory] [C.Quasicategory] (p : A ⟶ C) [InnerFibration p]
    (i : U ⟶ T) [Mono i] (a l r : T ⟶ Arr A)
    (s : l ≫ src A = a ≫ src A) (t : r ≫ src A = a ≫ tgt A) (hl : Valid l)
    (il : i ≫ l = still (i ≫ a ≫ src A)) (ir : i ≫ r = still (i ≫ a ≫ tgt A))
    (pl : l ≫ act p = still ((a ≫ src A) ≫ p))
    (pr : r ≫ act p = still ((a ≫ tgt A) ≫ p)) :
    ∃ b : T ⟶ Arr A, b ≫ src A = l ≫ tgt A ∧ b ≫ tgt A = r ≫ tgt A ∧
      i ≫ b = i ≫ a ∧ b ≫ act p = a ≫ act p := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  let g : Mapping T A ⟶ q.pt := q.π
  have : InnerFibration g := innerFibration_pullbackObjObjπ q
  have : q.pt.Quasicategory := relInner i p q
  have eq (x y : (Mapping T A) _⦋1⦌) :
      g.app _ x = g.app _ y ↔ ((pre i).app A).app _ x = ((pre i).app A).app _ y ∧
        ((ihom T).map p).app _ x = ((ihom T).map p).app _ y := by
    have aux {B : SSet.{u}} (r : Mapping T A ⟶ B) :
        r.app _ x = r.app _ y ↔ SSet.yonedaEquiv.symm x ≫ r = SSet.yonedaEquiv.symm y ≫ r := by
      rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,Equiv.apply_eq_iff_eq]
    rw [aux,aux,aux]
    have e : g ≫ q.fst = (pre i).app A := q.π_fst
    have d : g ≫ q.snd = (ihom T).map p := q.π_snd
    rw [← e,← d]
    erw [← Category.assoc,← Category.assoc,← Category.assoc,← Category.assoc]
    exact ⟨fun h => by rw [h]; exact ⟨rfl,rfl⟩,fun h => q.hom_ext h.1 h.2⟩
  have fixed (x : T ⟶ Arr A) (j : Fin 2)
      (e : i ≫ x = still (i ≫ a ≫ evalAt A 1 j.rev))
      (d : x ≫ act p = still ((a ≫ evalAt A 1 j.rev) ≫ p)) :
      g.app _ (ed x) = q.pt.σ 0 (q.pt.δ j (g.app _ (ed a))) := by
    rw [← δ_naturality_apply,← σ_naturality_apply,eq]
    constructor
    · rw [σ_naturality_apply,δ_naturality_apply,show ((pre i).app A).app _ (ed x) = ed (i ≫ x)
        from pre_flip i x,show ((pre i).app A).app _ (ed a) = ed (i ≫ a) from pre_flip i a,
        e,edStill,edFace,Category.assoc]
    · rw [σ_naturality_apply,δ_naturality_apply,show ((ihom T).map p).app _ (ed x) = ed (x ≫ act p)
        from (flip_map x p).symm,show ((ihom T).map p).app _ (ed a) = ed (a ≫ act p)
        from (flip_map a p).symm,d,edStill,edFace,ev]
  obtain ⟨b,h,k,w⟩ := moveRaw g (ed a) (ed l) (ed r)
    ((endpoint_iff l a 1 1).mpr s) ((endpoint_iff r a 1 0).mpr t) hl
    (fixed l 1 il pl) (fixed r 0 ir pr)
  obtain ⟨b,rfl⟩ := (Pointwise.flip T A 1).symm.surjective b
  obtain ⟨v,z⟩ := (eq _ _).mp w
  refine ⟨b,(endpoint_iff b l 1 0).mp h,(endpoint_iff b r 0 0).mp k,?_,?_⟩
  · exact (Pointwise.flip U A 1).symm.injective ((pre_flip i b).symm.trans (v.trans (pre_flip i a)))
  · exact (Pointwise.flip T C 1).symm.injective ((flip_map b p).trans (z.trans (flip_map a p).symm))


lemma swapSide (a : T ⟶ Arr (Arr C)) (i : Fin 2) :
    a ≫ act (evalAt C 1 i) = atEnd i T ≫ swap a := by
  apply uncurry_injective
  rw [act,uncurry_natural_right,uncurry_natural_left,Border.swap,uncurry_curry,← end_uncurry]
  rfl

lemma validSquare [C.Quasicategory] (a : T ⟶ Arr (Arr C)) :
    Valid a ↔ Valid (a ≫ act (src C)) ∧ Valid (a ≫ act (tgt C)) := by
  constructor
  · intro h
    constructor <;> unfold Valid act <;> rw [flip_map] <;> exact good_map _ h
  · rintro ⟨s,t⟩
    apply validOf
    intro x
    apply detect
    intro j
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    have q (i : Fin 2) (h : Valid (a ≫ act (evalAt C 1 i))) :
        Good ((evalAt C 1 i).app _ (readSimplex (SSet.const x ≫ a))) := by
      rw [← readAct,Category.assoc]
      exact validAt _ h x
    fin_cases i
    · exact q 0 s
    · exact q 1 t

abbrev Marked {f : A ⟶ C} (x : Vertex (P f)) :=
  Good (readSimplex (SSet.const (X := pt) (line.app _ x)))

lemma eligibleConst [C.Quasicategory] {f : A ⟶ C} {x : Vertex (P f)} (h : Marked x) :
    Eligible (SSet.const (X := T) x) := by
  refine ⟨by rw [const_comp]; exact constantClean _,by rw [const_comp]; exact constantClean _,?_⟩
  apply validOf
  intro j
  rw [← Category.assoc,comp_const,const_comp]
  exact h

lemma toLevel {f : A ⟶ C} (a : T ⟶ Arr (P f)) :
    ∃ b : T ⟶ P (act f), b ≫ π _ = a ≫ act (π f) ∧ b ≫ tip = a ≫ act tip ∧
      swap (b ≫ line) = uncurry a ≫ line := by
  obtain ⟨w,hw⟩ := swapSurj (uncurry a ≫ line)
  obtain ⟨b,p,t,l⟩ := Frame.make 1 (act f) (a ≫ act (π f)) (a ≫ act tip) w
    (by apply uncurry_injective
        rw [← swapEnd,hw,Category.assoc]
        change uncurry a ≫ line ≫ tgt C = _
        rw [← Category.assoc]; exact (Frame.sides (uncurry a)).1.trans (uncurry_natural_right _ _).symm)
    (by apply uncurry_injective
        rw [← swapEnd,hw]
        exact (Frame.sides (uncurry a)).2.trans (by rw [act,act,uncurry_natural_right,uncurry_natural_right]))
  exact ⟨b,p,t,by rw [l,hw]⟩

lemma fromLevel {f : A ⟶ C} (b : T ⟶ P (act f)) :
    ∃ a : T ⟶ Arr (P f), b ≫ π _ = a ≫ act (π f) ∧ b ≫ tip = a ≫ act tip ∧
      swap (b ≫ line) = uncurry a ≫ line := by
  obtain ⟨a,p,t,l⟩ := Frame.make 1 f (uncurry (b ≫ π _)) (uncurry (b ≫ tip)) (swap (b ≫ line))
    (by rw [atI,swapEnd]; exact congrArg uncurry (Frame.sides b).1)
    (by rw [atI,swapEnd,← uncurry_natural_right]; exact congrArg uncurry (Frame.sides b).2)
  refine ⟨curry a,?_,?_,by rw [uncurry_curry,l]⟩
  · apply uncurry_injective; rw [ uncurry_natural_right,uncurry_curry]; exact p.symm
  · apply uncurry_injective; rw [ uncurry_natural_right,uncurry_curry]; exact t.symm

lemma levelEnds [A.Quasicategory] [C.Quasicategory] {f : A ⟶ C} (a : T ⟶ Arr (P f)) (b : T ⟶ P (act f))
    (p : b ≫ π _ = a ≫ act (π f)) (t : b ≫ tip = a ≫ act tip)
    (l : swap (b ≫ line) = uncurry a ≫ line) :
    Eligible b ↔ Eligible (a ≫ src _) ∧ Eligible (a ≫ tgt _) := by
  have side (j : Fin 2) :
      (b ≫ line) ≫ act (evalAt C 1 j) = (a ≫ evalAt _ 1 j) ≫ line := by
    rw [swapSide,l,← Category.assoc,end_uncurry]
  have edges {D : SSet.{u}} [D.Quasicategory] (g : P f ⟶ D) :
      Clean (a ≫ act g) ↔ Clean ((a ≫ src _) ≫ g) ∧ Clean ((a ≫ tgt _) ≫ g) := by
    unfold src tgt
    rw [← ev,← ev]
    exact ⟨fun h => ⟨fun e => good_map (src D) (h e),fun e => good_map (tgt D) (h e)⟩,
      fun h => cleanArr _ h.1 h.2⟩
  unfold Eligible
  rw [p,t,validSquare,edges,edges,src,tgt,side,side]
  tauto


/-- Lift an arrow family and then restore its two endpoints over the base. -/
lemma localMarked [A.Quasicategory] [C.Quasicategory] {f : A ⟶ C}
    (h₀ : Mot.Kan.Trivial (down f)) (h₁ : Mot.Kan.Trivial (down (act f)))
    (x y : Vertex (P f)) (hx : Marked x) (hy : Marked y) : Local (π f) x y := by
  intro T U a b s t l r w
  have : InnerFibration (π f) := Frame.inner _ _
  obtain ⟨z,p,q,k⟩ := toLevel a
  have hz : Eligible z := (levelEnds a z p q k).mpr
    ⟨by rw [s]; exact eligibleConst hx,by rw [t]; exact eligibleConst hy⟩
  have hb := cleanArr b (by rw [l]; exact constantClean _) (by rw [r]; exact constantClean _)
  obtain ⟨z',u,v,g⟩ := liftFrame h₁ U.ι z b hz hb (p.trans w)
  obtain ⟨d,p',q',k'⟩ := fromLevel z'
  have hd : d ≫ act (π f) = b := p'.symm.trans v
  have eq : U.ι ≫ d = a := by
    apply uncurry_injective
    apply Frame.ext
    · rw [← uncurry_natural_right,← uncurry_natural_right]
      exact congrArg uncurry (show (U.ι ≫ d) ≫ act (π f) = a ≫ act (π f) by rw [Category.assoc,hd,w])
    · rw [← uncurry_natural_right,← uncurry_natural_right]
      exact congrArg uncurry (show (U.ι ≫ d) ≫ act tip = a ≫ act tip by
        rw [Category.assoc,← q',← Category.assoc,u,q])
    · rw [uncurry_natural_left,Category.assoc,← k',← swapLeft,← Category.assoc,u,k]
  obtain ⟨hs,ht⟩ := (levelEnds d z' p' q' k').mp g
  obtain ⟨L,ls,lt,li,lp,lg⟩ := correct h₀ U.ι _ _ hs (eligibleConst hx)
    (by rw [src,← ev,hd,l,const_comp]) (by rw [← Category.assoc,eq,s,comp_const])
  obtain ⟨R,rs,rt,ri,rp,_⟩ := correct h₀ U.ι _ _ ht (eligibleConst hy)
    (by rw [tgt,← ev,hd,r,const_comp]) (by rw [← Category.assoc,eq,t,comp_const])
  obtain ⟨e,es,et,ei,ep⟩ := move (π f) U.ι d L R ls rs lg li ri lp rp
  exact ⟨e,es.trans lt,et.trans rt,ei.trans eq,ep.trans hd⟩


def fullPart (W : Vertex A → Prop) : A.Subcomplex where
  obj n := { x | ∀ j : ⦋0⦌ ⟶ n.unop, W (A.map j.op x) }
  map := by
    intro n m i x h j
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
    exact h (j ≫ i.unop)

lemma here {W : Vertex A → Prop} (x : Vertex (fullPart W).toSSet) : W x.val := by
  have h := x.property (𝟙 _)
  simpa using h

def toFull (W : Vertex A → Prop) (a : T ⟶ A) (h : ∀ x : Vertex T, W (a.app _ x)) :
    T ⟶ (fullPart W).toSSet where
  app m := ↾fun x => ⟨a.app m x,by
    intro j
    rw [← NatTrans.naturality_apply]
    exact h _⟩
  naturality := by
    intro n m i
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply a i x

/-- Apply relative lifting with the prescribed vertices on S and chosen lifts elsewhere. -/
lemma fullTrivial [A.Quasicategory] [C.Quasicategory] (p : A ⟶ C) [InnerFibration p]
    (W : Vertex A → Prop) (sur : ∀ y : Vertex C, ∃ x : Vertex A, p.app _ x = y ∧ W x)
    (loc : ∀ x y, W x → W y → Local p x y) : Mot.Kan.Trivial ((fullPart W).ι ≫ p) := by
  classical
  apply (MotKan.boundary _).mp
  intro n
  refine ⟨fun {a b} w => ?_⟩
  let S := SSet.boundary.{u} n
  let d := a ≫ (fullPart W).ι
  have h : d ≫ p = S.ι ≫ b := (Category.assoc _ _ _).trans w.w
  let v (x : Vertex Δ[n]) := if hx : x ∈ S.obj _ then d.app _ ⟨x,hx⟩ else
    (sur (b.app _ x)).choose
  have hw (x : Vertex Δ[n]) : W (v x) := by
    unfold v
    split
    · exact here (a.app _ _)
    · exact (sur _).choose_spec.2
  have hv (x : Vertex Δ[n]) : p.app _ (v x) = b.app _ x := by
    unfold v
    split
    next hx => exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) ⟨x,hx⟩
    next => exact (sur _).choose_spec.1
  obtain ⟨z,zp,zi,zv⟩ := relativeLift p b S d h v hv (fun x => by
    unfold v; rw [dite_eq_left x.property]; rfl) (fun _ _ _ => loc _ _ (hw _) (hw _))
  let q := toFull W z (fun x => by rw [zv]; exact hw x)
  refine ⟨⟨q,?_,?_⟩⟩
  · apply (cancel_mono (fullPart W).ι).mp
    rw [Category.assoc]
    exact zi
  · rw [← Category.assoc]; exact zp

lemma trivialSection {p : A ⟶ C} (h : Mot.Kan.Trivial p) : ∃ s : C ⟶ A, s ≫ p = 𝟙 C := by
  let i := (⊥ : C.Subcomplex).ι
  have : HasLiftingProperty i p := h _ (show Mono i by infer_instance)
  have w : CommSq (Subcomplex.isInitialBot.to A) i p (𝟙 C) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨w.lift,w.fac_right⟩

lemma markedSurj [C.Quasicategory] {f : A ⟶ C} (h : Mot.Kan.Trivial (down f))
    (y : Vertex C) : ∃ x : Vertex (P f), (π f).app _ x = y ∧ Marked x := by
  obtain ⟨s,hs⟩ := trivialSection h
  obtain ⟨k,kp,kt,kl⟩ := includeM f
  let y' : Vertex (core C).toSSet := ⟨y,by
    intro j
    have : j = SimplexCategory.σ 0 := Subsingleton.elim _ _
    subst j; exact goodConstant C y⟩
  refine ⟨(s ≫ k).app _ y',?_,?_⟩
  · have e : (s ≫ k) ≫ π f = (core C).ι := by
      rw [Category.assoc,kp,← Category.assoc,hs,Category.id_comp]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e _) y'
  · have v : Valid ((s ≫ k) ≫ line) := by rw [Category.assoc,kl]; exact dropValid _
    have w := validAt _ v y'
    rw [← Category.assoc (SSet.const y') (s ≫ k),const_comp,const_comp] at w
    exact w

lemma good_of_trivial [C.Quasicategory] (p : A ⟶ C) (hp : Mot.Kan.Trivial p)
    (x : A _⦋1⦌) (h : Good (p.app _ x)) : Good x := by
  obtain ⟨t,w,k⟩ := trivialDetects p hp x h
  obtain ⟨d,hd⟩ := splitTriangle (Edge.mk' x) t w k
  let F := mapHomotopyCategory p
  have : IsIso (F.map (homMk (Edge.mk' x))) := by
    rw [show F = mapHomotopyCategory p from rfl,mapHomotopyCategory_map_homMk]
    exact (good_iff _).mp h
  have u : Good (p.app _ d.edge) := by
    apply (good_iff (d.map p)).mpr
    rw [← mapHomotopyCategory_map_homMk]
    have eq : F.map (homMk d) = inv (F.map (homMk (Edge.mk' x))) := by
      rw [← cancel_epi (F.map (homMk (Edge.mk' x))),← F.map_comp,hd,F.map_id,IsIso.hom_inv_id]
    change IsIso (F.map (homMk d))
    rw [eq]
    infer_instance
  obtain ⟨b,l,r⟩ := trivialDetects p hp _ u
  rw [d.src_eq] at r
  obtain ⟨a,ha⟩ := splitTriangle d b l r
  have ea : homMk (Edge.mk' x) = homMk a := by
    rw [← Category.comp_id (homMk (Edge.mk' x)),← ha,← Category.assoc,hd,Category.id_comp]
  exact ⟨homMk d,hd,by rw [ea,ha]⟩

lemma verticalEq [C.Quasicategory] [D.Quasicategory] {p : A ⟶ C} (hp : Mot.Kan.Trivial p)
    (a b : T ⟶ A) (h : a ≫ p = b ≫ p) (g : A ⟶ D) :
    NaturallyEquivalent (a ≫ g) (b ≫ g) := by
  obtain ⟨d,s,t,_,r⟩ := vertical hp (⊥ : T.Subcomplex).ι a b h
    (Subcomplex.isInitialBot.hom_ext _ _)
  have v : Valid (d ≫ act g) := by
    apply validOf
    intro x
    rw [← Category.assoc,readAct]
    apply good_map
    apply good_of_trivial p hp
    rw [← readAct,Category.assoc,r,stillPre,const_comp]
    exact (readIdent _).symm ▸ goodConstant C _
  have w := edValid _ v
  rw [src,tgt,ev,ev,s,t] at w
  exact w

lemma inverse [A.Quasicategory] [C.Quasicategory] (f : A ⟶ C)
    (h : Mot.WeakEquivalence (mapCore (act f))) : CategoricalEquivalence f := by
  have ht := (MotKan.homotopyTest _).mpr h
  have h₀ : Mot.Kan.Trivial (down f) := frameTrivial _ (sectionHT f ht)
  have h₁ : Mot.Kan.Trivial (down (act f)) := frameTrivial _ ht
  have : InnerFibration (π f) := Frame.inner _ _
  let W := Marked (f := f)
  let j := (fullPart W).ι
  have hp : Mot.Kan.Trivial (j ≫ π f) :=
    fullTrivial _ W (markedSurj h₀) (localMarked h₀ h₁)
  obtain ⟨s,hs⟩ := trivialSection hp
  let z := s ≫ j
  have hz : z ≫ π f = 𝟙 C := (Category.assoc _ _ _).trans hs
  have v : Valid (z ≫ line) := by
    apply validOf
    intro x
    rw [const_comp]
    exact here (s.app _ x)
  have e := edValid _ v
  have l : (z ≫ line) ≫ src C = (z ≫ tip) ≫ f := (Frame.sides z).2
  have r : (z ≫ line) ≫ tgt C = 𝟙 C := (Frame.sides z).1.trans hz
  rw [l,r] at e
  refine ⟨z ≫ tip,?_,e⟩
  obtain ⟨a,ap,atip,al⟩ := Frame.make 1 f f (𝟙 A) (still f) (stillEnd f 1)
    ((stillEnd f 0).trans (Category.id_comp f).symm)
  have ha : ∀ x : Vertex A, W (a.app _ x) := by
    have va : Valid (a ≫ line) := by
      rw [al]
      change Good (ed (still f))
      rw [edStill]
      exact goodConstant _ _
    intro x
    have w := validAt _ va x
    rw [← Category.assoc,const_comp,const_comp] at w
    exact w
  let a' := toFull W a ha
  have ha' : a' ≫ j = a := rfl
  have w := verticalEq hp (f ≫ s) a' (by
    rw [Category.assoc,hs,Category.comp_id,← Category.assoc,ha']; exact ap.symm) (j ≫ tip)
  rw [← Category.assoc a',ha',atip,Category.assoc,← Category.assoc s] at w
  exact w

theorem conservative : Mot.CategoriesConservative.Expected.conservative.{u} := by
  intro K hK X Y _ _ f h
  have eq : K = core := by
    funext C
    ext n σ
    exact hK C n σ
  subst K
  obtain ⟨p,hp,w⟩ := h 1
  have he : p = mapCore (act f) := by
    apply (cancel_mono (core (Arr Y)).ι).mp
    exact w
  rw [he] at hp
  exact inverse f hp

end GeoVolumeTwo.MotCategoriesConservative

