import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFormsLayers
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSimplices
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSimpCochain

noncomputable section
open CategoryTheory Limits Opposite SSet SSet.relativeCellComplexOfMono
open scoped Simplicial
namespace JointTopology.Homotopy.Layers
open PL SimpCochain
universe u
set_option backward.isDefEq.respectTransparency false
variable {X Y T : SSet.{u}}

private theorem assemble (i : X ⟶ Y)
    (z : ∀ m, (skeletonOfMono i m : SSet) ⟶ T)
    (h : ∀ m, r i m ≫ z (m+1) = z m) :
    ∃! a : Y ⟶ T, ∀ m, (skeletonOfMono i m).ι ≫ a = z m := by
  let U := skeletonOfMono i
  have agree (j : SimplexCategoryᵒᵖ) (x : Y.obj j) (m n : ℕ)
      (hm : x ∈ (U m).obj j) (hn : x ∈ (U n).obj j) (e : m ≤ n) :
      (z m).app j ⟨x,hm⟩ = (z n).app j ⟨x,hn⟩ := by
    induction e with
    | refl => rfl
    | @step k _ ih =>
      have hk := U.monotone (show m ≤ k by assumption) j hm
      exact (ih hk).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (h k).symm j) ⟨x,hk⟩)
  have mem (j : SimplexCategoryᵒᵖ) (x : Y.obj j) : x ∈ (U (j.unop.len+1)).obj j :=
    skeleton_le_skeletonOfMono i _ _ (Y.mem_skeleton x)
  let a (j : SimplexCategoryᵒᵖ) (x : Y.obj j) := (z _).app j ⟨x,mem j x⟩
  have eq (j : SimplexCategoryᵒᵖ) (x : Y.obj j) (m : ℕ) (hm : x ∈ (U m).obj j) :
      a j x = (z m).app j ⟨x,hm⟩ := by
    rcases le_total (j.unop.len+1) m with e|e
    · exact agree j x _ _ (mem j x) hm e
    · exact (agree j x _ _ hm (mem j x) e).symm
  let A : Y ⟶ T :=
    { app := fun j => ↾(a j)
      naturality := by
        intro j k f
        ext x
        change a k (Y.map f x) = T.map f (a j x)
        rw [eq k _ _ ((U _).map f (mem j x))]
        exact NatTrans.naturality_apply (z _) f ⟨x,mem j x⟩ }
  refine ⟨A, fun m => ?_, fun B hb => ?_⟩
  · ext j x
    exact eq j x.val m x.property
  · ext j x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hb (j.unop.len+1)) j) ⟨x,mem j x⟩

private theorem represented
    (F : SSet.{u} → Type u) [∀ K, AddCommGroup (F K)] [∀ K, Module ℚ (F K)]
    (p : ∀ {A B : SSet.{u}}, (A ⟶ B) → F B →ₗ[ℚ] F A)
    (E : ∀ K, F K → (K ⟶ T)) (bij : ∀ K, Function.Bijective (E K))
    (nat : ∀ {A B : SSet.{u}} (f : A ⟶ B) a, E A (p f a) = f ≫ E B a)
    (extB : ∀ n, Function.Surjective (p (boundary n).ι)) :
    Tower F p := by
  have surj {A B : SSet.{u}} (f : A ⟶ B) [Mono f] : Function.Surjective (p f) := by
    have hp : ∀ n, HasLiftingProperty (boundary n).ι (terminal.from T) := by
      intro n
      constructor
      intro g k sq
      obtain ⟨a, rfl⟩ := (bij _).2 g
      obtain ⟨b', rfl⟩ := extB n a
      exact ⟨⟨⟨E _ b', (nat _ _).symm, terminal.hom_ext _ _⟩⟩⟩
    have := liftAgainstMonos _ hp f
    intro a
    have sq : CommSq (E A a) f (terminal.from T) (terminal.from B) :=
      ⟨terminal.hom_ext _ _⟩
    obtain ⟨v,hv⟩ := (bij _).2 sq.lift
    exact ⟨v, (bij _).1 (by rw [nat,hv,sq.fac_left])⟩
  intro L K i hi
  refine ⟨surj i, fun m => ⟨surj _, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha c
    apply (bij _).1
    rw [nat,nat,Category.assoc,← Category.assoc (boundary m).ι,← c.ι_l,
      Category.assoc,← Category.assoc (l i m),← w,Category.assoc,← nat,ha,
      ← nat,map_zero,← nat,map_zero]
  · intro z hz
    let g : sigmaStdSimplex i m ⟶ T := Sigma.desc fun c => E _ (z c)
    have hg (c : Cell i m) : c.ιSigmaStdSimplex ≫ g = E _ (z c) := by
      simp [g, Cell.ιSigmaStdSimplex]
    have he : t i m ≫ E _ 0 = l i m ≫ g := by
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaBoundary ≫ _ = c.ιSigmaBoundary ≫ _
      rw [← Category.assoc,← nat,map_zero,← Category.assoc,c.ι_l,Category.assoc,hg,
        ← nat,hz]
    have H := (skeletalAttachments i).2.2 m
    obtain ⟨a,ha⟩ := (bij _).2 (H.desc _ _ he)
    refine ⟨a, ⟨(bij _).1 (by rw [nat,ha,H.inl_desc]), fun c =>
      (bij _).1 (by rw [nat,ha,Category.assoc,H.inr_desc,hg])⟩, ?_⟩
    rintro v ⟨hv,hc⟩
    apply (bij _).1
    rw [ha]
    apply H.hom_ext
    · rw [H.inl_desc,← nat,hv]
    · rw [H.inr_desc]
      apply Sigma.hom_ext
      intro c
      change c.ιSigmaStdSimplex ≫ _ = c.ιSigmaStdSimplex ≫ g
      rw [hg,← Category.assoc,← nat,hc]
  · intro a m
    apply (bij _).1
    rw [nat,nat,nat,← Category.assoc]
    rfl
  · intro z hz
    obtain ⟨g,hg,hu⟩ := assemble i (fun m => E _ (z m))
      (fun m => by rw [← nat,hz])
    obtain ⟨a,rfl⟩ := (bij _).2 g
    refine ⟨a, fun m => (bij _).1 (by rw [nat,hg]), fun v hv => (bij _).1 (hu _ ?_)⟩
    intro m
    rw [← nat,hv]

section Polynomial
variable {S : SimplexSystem} (P : PolynomialForms.{u} S) (q : ℕ)

private def modelF (S : SimplexSystem) (d : ℕ) : SSet.{u} where
  obj j := ULift.{u} ↥((S.form j.unop).A.grade d)
  map f := ↾fun a => ⟨⟨(S.pull f.unop).toAlgHom a.down.val,
    (S.pull f.unop).graded a.down.property⟩⟩
  map_id j := by
    ext a
    exact S.identity _ _
  map_comp f g := by
    ext a
    exact S.composition _ _ _

private def encodeF (K : SSet.{u}) (a : Forms P q K) : K ⟶ modelF S q where
  app j := ↾fun x => ⟨⟨((P.obj K).ev j.unop x).toAlgHom a.val,
    ((P.obj K).ev j.unop x).graded a.property⟩⟩
  naturality := by
    intro j k f
    ext x
    apply ULift.ext; apply Subtype.ext
    exact ((P.obj K).compatible a.val f.unop x).symm

private lemma bijF (K : SSet.{u}) : Function.Bijective (encodeF P q K) := by
  constructor
  · intro a b' e
    apply Subtype.ext
    apply (P.obj K).separate
    intro m x
    exact congrArg (fun t : ULift.{u} ↥((S.form m).A.grade q) => t.down.val)
      (ConcreteCategory.congr_hom (NatTrans.congr_app e (op m)) x)
  · intro g
    let a : Family S K := fun m x => (g.app (op m) x).down.val
    have h : Compatible S K a := by
      intro m n f x
      exact congrArg (fun t : ULift.{u} ↥((S.form m).A.grade q) => t.down.val)
        (NatTrans.naturality_apply g f.op x).symm
    obtain ⟨v,hv,e⟩ := (P.obj K).realize q a h (fun m x => (g.app (op m) x).down.property)
    refine ⟨⟨v,hv⟩, ?_⟩
    ext j x
    apply ULift.ext; apply Subtype.ext
    exact e j.unop x

private lemma natF (f : X ⟶ Y) (a : Forms P q Y) :
    encodeF P q X (fp P q f a) = f ≫ encodeF P q Y a := by
  ext j x
  apply ULift.ext; apply Subtype.ext
  exact P.eval_pull f a.val j.unop x

open HFormExtend in
private lemma boundaryF (n : ℕ) : Function.Surjective (fp P q (boundary n).ι) := by
  intro a
  let g := encodeF P q _ a
  have iffB (m : SimplexCategory) (f : m ⟶ ⦋n⦌) :
      (stdSimplex.objEquiv.{u} (m := op m)).symm f ∈ (boundary n).obj (op m) ↔ Boundary f := by
    rw [mem_boundary_iff_notMem_range]
    change (∃ i, i ∉ Set.range f.toOrderHom) ↔ ∃ i, ∀ x, f.toOrderHom x ≠ i
    simp [Set.mem_range]
  let x (m : SimplexCategory) (f : m ⟶ ⦋n⦌) (h : Boundary f) :
      (boundary.{u} n : SSet).obj (op m) :=
    ⟨_, (iffB m f).2 h⟩
  let v (m : SimplexCategory) (f : m ⟶ ⦋n⦌) (h : Boundary f) :=
    (g.app (op m) (x m f h)).down.val
  obtain ⟨w',hw,e⟩ := C5_12.restrictionAndContraction.1 S ⦋n⦌ q v
    (fun m f h => (g.app (op m) (x m f h)).down.property)
    (by
      intro l' m k f h
      exact congrArg (fun t : ULift.{u} ↥((S.form l').A.grade q) => t.down.val)
        (NatTrans.naturality_apply g k.op (x m f h)).symm)
  let y : (modelF.{u} S q) _⦋n⦌ := ⟨⟨w',hw⟩⟩
  obtain ⟨b',hb⟩ := (bijF P q Δ[n]).2 (SSet.yonedaEquiv.symm y)
  refine ⟨b', (bijF P q _).1 ?_⟩
  rw [natF,hb]
  ext j s
  apply ULift.ext; apply Subtype.ext
  exact e j.unop (stdSimplex.objEquiv s.val) ((iffB _ _).1 s.property)

theorem forms : formTower.{u} := by
  intro S P q
  exact represented _ _ (encodeF P q) (bijF P q) (natF P q) (boundaryF P q)

/-- Degreewise extension also lifts arbitrary finite sums of homogeneous forms. -/
theorem liftForm (i : X ⟶ Y) [Mono i] :
    Function.Surjective (P.pull i).toAlgHom := by
  intro a
  induction a using DirectSum.Decomposition.inductionOn (P.obj X).A.grade with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨v,hv⟩ := hx
    obtain ⟨w',hw⟩ := hy
    exact ⟨v + w', by rw [map_add,hv,hw]⟩
  | @homogeneous d x =>
    obtain ⟨v,hv⟩ := (forms P d i).1 x
    exact ⟨v.val, congrArg Subtype.val hv⟩

end Polynomial

section Normalized
variable (q : ℕ)

/-- A test function on q-simplices of a representable is normalized
exactly when it vanishes on maps factoring through lower dimensions. -/
private abbrev Test (j : SimplexCategory) :=
  {a : (⦋q⦌ ⟶ j) → ℚ // ∀ m : ℕ, m < q → ∀ (f : ⦋q⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ j),
    a (f ≫ g) = 0}

private def modelC : SSet.{u} where
  obj j := ULift.{u} (Test q j.unop)
  map f := ↾fun a => ⟨⟨fun k => a.down.val (k ≫ f.unop),
    fun m hm k g => by dsimp only; rw [Category.assoc]; exact a.down.property m hm k _⟩⟩
  map_id j := by
    ext a k
    change a.down.val (k ≫ 𝟙 _) = a.down.val k
    rw [Category.comp_id]
  map_comp f g := by
    ext a k
    change a.down.val (k ≫ g.unop ≫ f.unop) = a.down.val ((k ≫ g.unop) ≫ f.unop)
    rw [Category.assoc]

private def encodeC (K : SSet.{u}) (a : NC q K) : K ⟶ modelC q where
  app j := ↾fun x => ⟨⟨fun k => a.val.val (K.map k.op x), by
    intro m hm f g
    apply a.property
    exact ⟨m,hm,f,K.map g.op x,by rw [op_comp,K.map_comp]; rfl⟩⟩⟩
  naturality := by
    intro j l' f
    ext x
    apply ULift.ext
    apply Subtype.ext
    funext k
    change a.val.val (K.map k.op (K.map f x)) = a.val.val (K.map (k ≫ f.unop).op x)
    rw [op_comp,K.map_comp]
    rfl

private lemma bijC (K : SSet.{u}) : Function.Bijective (encodeC q K) := by
  let read (g : K ⟶ modelC q) (x : K _⦋q⦌) := (g.app _ x).down.val (𝟙 _)
  have eval (g : K ⟶ modelC q) (j : SimplexCategoryᵒᵖ) (x : K.obj j) (k : ⦋q⦌ ⟶ j.unop) :
      read g (K.map k.op x) = (g.app _ x).down.val k := by
    unfold read
    rw [NatTrans.naturality_apply]
    change (g.app _ x).down.val (𝟙 _ ≫ k) = _
    rw [Category.id_comp]
  constructor
  · intro a b' h
    apply Subtype.ext
    apply Subtype.ext
    funext x
    have e := congrArg (fun g => read g x) h
    change a.val.val (K.map (𝟙 _) x) = b'.val.val (K.map (𝟙 _) x) at e
    rw [K.map_id] at e
    exact e
  · intro g
    have hn : ∀ x ∈ K.degenerate q, read g x = 0 := by
      rintro _ ⟨m,hm,k,x,rfl⟩
      rw [eval g (op ⦋m⦌) x k]
      simpa using (g.app _ x).down.property m hm k (𝟙 _)
    refine ⟨⟨⟨read g, fun _ h => False.elim h⟩,hn⟩,?_⟩
    ext j x
    apply ULift.ext
    apply Subtype.ext
    funext k
    exact eval g j x k

private lemma natC (f : X ⟶ Y) (a : NC q Y) :
    encodeC q X (cp q f a) = f ≫ encodeC q Y a := by
  ext j x
  apply ULift.ext
  apply Subtype.ext
  funext k
  exact congrArg a.val.val (NatTrans.naturality_apply f k.op x)

private lemma boundaryC (n : ℕ) : Function.Surjective (cp q (boundary.{u} n).ι) := by
  classical
  intro a
  let A := boundary.{u} n
  let v (x : Δ[n] _⦋q⦌) := if h : x ∈ A.obj _ then a.val.val ⟨x,h⟩ else 0
  have hn : ∀ x ∈ (Δ[n] : SSet.{u}).degenerate q, v x = 0 := by
    intro x hx
    unfold v
    split
    next h => exact a.property _ ((degenerate_iff_of_mono A.ι ⟨x,h⟩).1 hx)
    next => rfl
  refine ⟨⟨⟨v, fun _ h => False.elim h⟩,hn⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact dite_eq_left x.property

theorem cochains : cochainTower.{u} := by
  refine ⟨fun q => represented _ _ (encodeC q) (bijC q) (natC q) (boundaryC q), ?_, ?_⟩
  · intro K q a
    obtain ⟨N,e,_,he⟩ := normalization (absSub K)
    obtain ⟨b',hb⟩ := (he q a.val).2 a.property
    apply (he _ _).1
    refine ⟨N.d q (q+1) b',?_⟩
    rw [← hb]
    exact ConcreteCategory.congr_hom (e.hom.comm q (q+1)).symm b'
  · intro A B f
    obtain ⟨g,hg⟩ := natural (absSub A) (absSub B) f (fun _ _ h => False.elim h)
    exact ⟨g, fun q a => Subtype.ext (hg q a.val).1⟩

end Normalized
end JointTopology.Homotopy.Layers
