import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelationsRankSection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingPointwise

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotRelationsRankUnion
open Mot MotMappingCore Pointwise SSet
variable {P : Type u} [PartialOrder P]

namespace System
variable (F : System P)

structure Cell (m : SimplexCategoryᵒᵖ) where
  p : (nerve P).obj m
  val : ∀ {l : SimplexCategory} (θ : l ⟶ m.unop) (s : P), s ≤ p.obj (θ.toOrderHom 0) →
    (F.D s).obj (Opposite.op l)
  nat : ∀ {l k : SimplexCategory} (θ : l ⟶ m.unop) (φ : k ⟶ l) (s : P)
      (h : s ≤ p.obj (θ.toOrderHom 0)),
    (F.D s).map φ.op (val θ s h) =
      val (φ ≫ θ) s (h.trans (leOfHom (p.map (homOfLE
        (θ.toOrderHom.monotone (Fin.zero_le (φ.toOrderHom 0)))))))
  compat : ∀ {l : SimplexCategory} (θ : l ⟶ m.unop) {s t : P} (a : s ≤ t)
      (h : t ≤ p.obj (θ.toOrderHom 0)), (F.res a).app _ (val θ t h) = val θ s (a.trans h)
  vertex : ∀ θ : ⦋0⦌ ⟶ m.unop, val θ _ le_rfl = F.v _

variable {F}
@[ext] lemma Cell.ext' {m} (a b : F.Cell m) (e : a.p = b.p)
    (h : ∀ {l : SimplexCategory} (θ : l ⟶ m.unop) s ha hb,
      a.val θ s ha = b.val θ s hb) : a = b := by
  cases a; cases b; cases e
  congr 1
  funext l θ s ha
  exact h θ s ha ha

def Cell.reindex {m l} (c : F.Cell m) (f : m ⟶ l) : F.Cell l where
  p := (nerve P).map f c.p
  val θ := c.val (θ ≫ f.unop)
  nat θ φ := c.nat (θ ≫ f.unop) φ
  compat θ := c.compat (θ ≫ f.unop)
  vertex θ := c.vertex (θ ≫ f.unop)

variable (F)
def total : SSet.{u} where
  obj := F.Cell
  map f := ↾fun a => a.reindex f
  map_id := by
    intro m; ext x
    · rfl
    · rename_i l θ s ha hb
      change x.val (θ ≫ 𝟙 _) s ha = x.val θ s hb
      simp
  map_comp := by intros; ext x; all_goals rfl

def proj : F.total ⟶ nerve P where
  app _ := ↾fun a => a.p
  naturality := by intros; rfl

variable {F} {n : ℕ} {p : (nerve P) _⦋n⦌}
  {a : (∂Δ[n] : SSet) ⟶ F.total}
  (e : a ≫ F.proj = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm p)

include e in
lemma onBase {m} (z : (∂Δ[n] : SSet).obj m) :
    (a.app _ z : F.Cell m).p = (SSet.yonedaEquiv.symm p).app _ z.val :=
  by have h := ConcreteCategory.congr_hom (NatTrans.congr_app e m) z; exact h

def readAt {m} (c : F.Cell m) (s : P) (h : s ≤ c.p.obj 0) :=
  c.val (𝟙 _) s h

lemma readNat {m l} (φ : m ⟶ l) (c : F.Cell m) s (h : s ≤ c.p.obj 0) :
    ∀ h', (F.D s).map φ (readAt c s h) = readAt (c.reindex φ) s h' := by
  intro h'
  unfold readAt
  refine (c.nat (𝟙 _) φ.unop s h).trans ?_
  dsimp [Cell.reindex]
  simp

def bdVal {m} (z : (∂Δ[n] : SSet).obj m) (s : P)
    (h : s ≤ p.obj ((stdSimplex.asOrderHom z.val) 0)) :=
  readAt (a.app _ z) s (by rw [onBase e]; exact h)

lemma bdNat {m l} (φ : m ⟶ l) (z : (∂Δ[n] : SSet).obj m) s h h' :
    (F.D s).map φ (bdVal e z s h) = bdVal e ((∂Δ[n] : SSet).map φ z) s h' := by
  unfold bdVal
  have eq : a.app _ ((∂Δ[n] : SSet).map φ z) = (a.app _ z : F.Cell m).reindex φ :=
    NatTrans.naturality_apply a φ z
  generalize_proofs _ _ h₂
  revert h₂; rw [eq]; intros; apply readNat

def boundaryAt : (∂Δ[n] : SSet) ⟶ F.D (p.obj 0) where
  app _ := ↾fun z => bdVal e z _ (leOfHom (p.map (homOfLE (Fin.zero_le _))))
  naturality := by intros; ext z; symm; exact bdNat e _ z _ (leOfHom (p.map (homOfLE (Fin.zero_le _)))) (leOfHom (p.map (homOfLE (Fin.zero_le _))))

lemma firstZero {m} (z : (Δ[n] : SSet.{u}).obj m) (hz : z ∉ ∂Δ[n].obj m) :
    stdSimplex.asOrderHom z 0 = 0 := by
  have surj : Function.Surjective (stdSimplex.asOrderHom z) := not_not.mp hz
  obtain ⟨i,hi⟩ := surj 0
  exact le_antisymm (((stdSimplex.asOrderHom z).monotone (Fin.zero_le i)).trans_eq hi)
    (Fin.zero_le _)

variable (d : Δ[n] ⟶ F.D (p.obj 0))
open Classical in
def fillVal {m} (z : (Δ[n] : SSet).obj m) (s : P)
    (h : s ≤ p.obj ((stdSimplex.asOrderHom z) 0)) : (F.D s).obj m :=
  if hz : z ∈ ∂Δ[n].obj m then bdVal e ⟨z,hz⟩ s h
  else (F.res (show s ≤ p.obj 0 by rwa [firstZero z hz] at h)).app _ (d.app _ z)

lemma fillBd {m} (z : (Δ[n] : SSet).obj m) (hz : z ∈ ∂Δ[n].obj m) s h :
    fillVal e d z s h = bdVal e ⟨z,hz⟩ s h := dite_eq_left hz

variable (hd : ∂Δ[n].ι ≫ d = boundaryAt e)
include hd in
lemma fillFirst {m} (z : (Δ[n] : SSet).obj m) s h (hs : s ≤ p.obj 0) :
    fillVal e d z s h = (F.res hs).app _ (d.app _ z) := by
  by_cases hz : z ∈ ∂Δ[n].obj m
  · rw [fillBd e d z hz]
    let t : (∂Δ[n] : SSet).obj m := ⟨z,hz⟩
    have u : d.app _ z = (boundaryAt e).app _ t :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hd m) t
    rw [u]
    exact ((a.app _ t : F.Cell m).compat (𝟙 _) hs
      (by rw [onBase e]; exact leOfHom (p.map (homOfLE (Fin.zero_le _))))).symm
  · exact dite_eq_right hz

include hd in
lemma fillNat {m l} (φ : m ⟶ l) (z : (Δ[n] : SSet).obj m) s h h' :
    (F.D s).map φ (fillVal e d z s h) =
      fillVal e d ((Δ[n] : SSet).map φ z) s h' := by
  by_cases hz : z ∈ ∂Δ[n].obj m
  · rw [fillBd e d z hz, fillBd e d _ (∂Δ[n].map φ hz)]
    exact bdNat e φ ⟨z,hz⟩ s h h'
  · have hs : s ≤ p.obj 0 := by rwa [firstZero z hz] at h
    rw [fillFirst e d hd z s h hs, fillFirst e d hd _ s h' hs,
      ← NatTrans.naturality_apply, NatTrans.naturality_apply d]

include hd in
lemma fillCompat {m} (z : (Δ[n] : SSet).obj m) {s t : P} (w : s ≤ t) h h' :
    (F.res w).app _ (fillVal e d z t h) = fillVal e d z s h' := by
  by_cases hz : z ∈ ∂Δ[n].obj m
  · rw [fillBd e d z hz,fillBd e d z hz]
    exact (a.app _ ⟨z,hz⟩ : F.Cell m).compat (𝟙 _) w
      (by rw [onBase e]; exact h)
  · have ht : t ≤ p.obj 0 := by rwa [firstZero z hz] at h
    rw [fillFirst e d hd z t h ht,fillFirst e d hd z s h' (w.trans ht),← F.comp w ht]
    rfl

lemma readVertex (c : F.Cell (Opposite.op ⦋0⦌)) s (h : s = c.p.obj 0) :
    readAt c s h.le = F.v s := by
  subst s
  exact c.vertex (𝟙 _)

include e in
lemma bdVertex (z : Vertex (∂Δ[n] : SSet)) :
    bdVal e z _ le_rfl = F.v _ :=
  readVertex (a.app _ z) _ (by rw [onBase e]; rfl)

variable (hv : ∀ z : Vertex Δ[n], d.app _ z = F.v (p.obj 0) ∨ z ∈ ∂Δ[n].obj _)

include hd hv in
lemma fillVertex (z : Vertex Δ[n]) :
    fillVal e d z _ le_rfl = F.v _ := by
  by_cases hz : z ∈ ∂Δ[n].obj _
  · rw [fillBd e d z hz]; exact bdVertex e ⟨z,hz⟩
  · have eq := firstZero z hz
    have l := congrArg p.obj eq
    rw [fillFirst e d hd z _ _ l.le, (hv z).resolve_right hz]
    suffices H : ∀ s (w : s = p.obj 0), (F.res w.le).app _ (F.v (p.obj 0)) = F.v s from H _ l
    intro s w; subst s; rw [F.one]; rfl

def makeCell (hd : ∂Δ[n].ι ≫ d = boundaryAt e)
    (hv : ∀ z : Vertex Δ[n], d.app _ z = F.v (p.obj 0) ∨ z ∈ ∂Δ[n].obj _) :
    F.Cell (Opposite.op ⦋n⦌) where
  p := p
  val θ := fillVal e d (stdSimplex.objEquiv.symm θ)
  nat θ φ s h := fillNat e d hd φ.op (stdSimplex.objEquiv.symm θ) s h _
  compat θ _ _ w h := fillCompat e d hd (stdSimplex.objEquiv.symm θ) w h _
  vertex θ := fillVertex e d hd hv (stdSimplex.objEquiv.symm θ)

lemma readAlong {K : SSet.{u}} (f : K ⟶ F.total) {m} (x : K.obj m)
    {l : SimplexCategory} (θ : l ⟶ m.unop) s h :
    ∀ h', (f.app _ x : F.Cell m).val θ s h =
      readAt (f.app _ (K.map θ.op x)) s h' := by
  have q : f.app _ (K.map θ.op x) = (f.app _ x : F.Cell m).reindex θ.op :=
    NatTrans.naturality_apply f θ.op x
  rw [q]
  intro h'
  dsimp [readAt, Cell.reindex]
  simp

include hd hv in
lemma solveCell :
    ∃ b : Δ[n] ⟶ F.total, ∂Δ[n].ι ≫ b = a ∧ b ≫ F.proj = SSet.yonedaEquiv.symm p := by
  let c := makeCell e d hd hv
  refine ⟨SSet.yonedaEquiv.symm (c : F.total _⦋n⦌),?_,rfl⟩
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro z
  change c.reindex (stdSimplex.objEquiv z.val).op = a.app _ z
  apply Cell.ext'
  · exact (onBase e z).symm
  intro l θ s h h'
  let t := (∂Δ[n] : SSet).map θ.op z
  have ht : s ≤ p.obj ((stdSimplex.asOrderHom t.val) 0) := by
    change s ≤ ((SSet.yonedaEquiv.symm p).app _ t.val).obj 0
    rw [← onBase e t]
    have eq : a.app _ t = (a.app _ z : F.Cell m).reindex θ.op :=
      NatTrans.naturality_apply a θ.op z
    rw [eq]; exact h'
  exact (fillBd e d t.val t.property s ht).trans
    (readAlong a z θ s h' (by rw [onBase e]; exact ht)).symm

def Fills (F : System P) : Prop :=
  ∀ (i : P) (n : ℕ) (b : (∂Δ[n+1] : SSet) ⟶ F.D i)
    (z : Vertex (∂Δ[n+1] : SSet)), stdSimplex.obj₀Equiv z.val = 0 →
    b.app _ z = F.v i → ∃ d : Δ[n+1] ⟶ F.D i, ∂Δ[n+1].ι ≫ d = b

theorem assemble (hf : F.Fills) : ∃ q : nerve P ⟶ F.total, q ≫ F.proj = 𝟙 _ := by
  apply skeletalLift
  intro n x a h
  rw [Category.comp_id] at h ⊢
  cases n with
  | zero =>
    apply solveCell h (SSet.const (F.v (x.val.obj 0))) SSet.boundary.hom_ext₀
    exact fun z => Or.inl (MappingUniversal.constVertex _ _)
  | succ n =>
    let z : Vertex (∂Δ[n+1] : SSet.{u}) :=
      ⟨stdSimplex.obj₀Equiv.symm 0,by rw [boundary_obj_eq_univ 0 (n+1) (by omega)]; trivial⟩
    obtain ⟨d,hd⟩ := hf (x.val.obj 0) n (boundaryAt h) z
      (stdSimplex.obj₀Equiv.{u}.apply_symm_apply _) (bdVertex h z)
    exact solveCell h d hd (fun _ => Or.inr (by
      rw [boundary_obj_eq_univ 0 (n+1) (by omega)]; trivial))

end System

open Mot.MappingCore Mot.MappingUniversal MonoidalClosed Comparison
variable {C J : SSet.{u}}

lemma initialLocal {x y : Vertex C} (h : Contractible (mappingSpace x y))
    {T : SSet.{u}} (U : T.Subcomplex) (a : (U : SSet) ⟶ Arr C)
    (s : a ≫ src C = SSet.const x) (t : a ≫ tgt C = SSet.const y) :
    ∃ d : T ⟶ Arr C, d ≫ src C = SSet.const x ∧ d ≫ tgt C = SSet.const y ∧ U.ι ≫ d = a := by
  have tr : Mot.Kan.Trivial (toUnit (mappingSpace x y)) := by
    apply (MotKan.boundary _).mp
    intro n
    constructor
    intro f g sq
    obtain ⟨d,hd⟩ := h n f
    exact ⟨⟨d,hd,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  have : HasLiftingProperty U.ι (toUnit (mappingSpace x y)) := tr U.ι (by change Mono _; infer_instance)
  let z : CommSq (restrictTo a s t) U.ι (toUnit (mappingSpace x y)) (toUnit T) :=
    ⟨SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨_, (mem z.lift).1, (mem z.lift).2, by rw [← Category.assoc,z.fac_left]; rfl⟩

open MotMappingPointwise Border
lemma initialBoundary [C.Quasicategory] {x : Vertex C}
    (h : ∀ y, Contractible (mappingSpace x y)) {n : ℕ}
    (b : (∂Δ[n+1] : SSet) ⟶ C) (hb : b.app _ (point 0) = x) :
    ∃ d : Δ[n+1] ⟶ C, ∂Δ[n+1].ι ≫ d = b := by
  have : InnerFibration (toUnit C) :=
    (quasicategory_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).mp inferInstance
  have : (𝟙_ SSet.{u}).KanComplex := by
    apply kanOfExtensions
    intro T U j _ _
    exact ⟨toUnit _,SemiCartesianMonoidalCategory.toUnit_unique _ _⟩
  obtain ⟨d,hd,_⟩ := boundaryLift n (toUnit C) b (toUnit _)
    (SemiCartesianMonoidalCategory.toUnit_unique _ _) (by
      rw [hb]
      intro T U a g s t _ _ _
      obtain ⟨d,ds,dt,da⟩ := initialLocal (h _) U a s t
      refine ⟨d,ds,dt,da,?_⟩
      apply uncurry_injective
      exact SemiCartesianMonoidalCategory.toUnit_unique _ _)
  exact ⟨d,hd⟩

lemma System.fills_of_initial (F : System P) (q : ∀ i, (F.D i).Quasicategory)
    (h : ∀ i y, Contractible (mappingSpace (F.v i) y)) : F.Fills := by
  intro i n b z hz hb
  have ez : z = point 0 := Subtype.ext (stdSimplex.obj₀Equiv.injective
    (hz.trans (stdSimplex.obj₀Equiv.{u}.apply_symm_apply _).symm))
  subst z
  have := q i
  exact initialBoundary (h i) b hb

namespace System
variable {F : System P}

/-- Preserve an existing section on a subcomplex by imposing its equations
on all faces and degeneracies of admissible cells. -/
def matching (S : (nerve P).Subcomplex) (a : (S : SSet) ⟶ F.total) :
    F.total.Subcomplex where
  obj m := {z | ∀ {l} (φ : m ⟶ l) (h : (nerve P).map φ (F.proj.app _ z) ∈ S.obj l),
    F.total.map φ z = a.app _ ⟨_,h⟩}
  map {m n} f := by
    intro z hz l φ h
    rw [← NatTrans.naturality_apply F.proj,← Functor.map_comp_apply] at h
    simpa only [Functor.map_comp_apply,NatTrans.naturality_apply] using! hz (f ≫ φ) h

variable {S : (nerve P).Subcomplex} {a : (S : SSet) ⟶ F.total}

lemma matchAt {m} (z : (matching S a : SSet).obj m) (h : F.proj.app _ z.val ∈ S.obj m) :
    z.val = a.app _ ⟨_,h⟩ := by
  have w := z.property (𝟙 _) (by simpa)
  simpa using w

lemma matchingRange {A : SSet.{u}} (b : A ⟶ F.total)
    (hb : ∀ {m} (z : A.obj m) (h : F.proj.app _ (b.app _ z) ∈ S.obj m),
      b.app _ z = a.app _ ⟨_,h⟩) : Subcomplex.range b ≤ matching S a := by
  intro m x hx
  obtain ⟨z,rfl⟩ := hx
  intro l φ h
  rw [← NatTrans.naturality_apply F.proj,← NatTrans.naturality_apply b] at h
  simpa only [NatTrans.naturality_apply] using! hb (A.map φ z) h

lemma extendSection (ha : a ≫ F.proj = S.ι)
    (cell : ∀ n (x : (nerve P).nonDegenerate n), x.val ∉ S.obj _ →
      ∀ b : (∂Δ[n] : SSet) ⟶ F.total,
      b ≫ F.proj = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x.val →
      ∃ g : Δ[n] ⟶ F.total, ∂Δ[n].ι ≫ g = b ∧ g ≫ F.proj = SSet.yonedaEquiv.symm x.val) :
    ∃ q : nerve P ⟶ F.total, q ≫ F.proj = 𝟙 _ ∧ S.ι ≫ q = a := by
  let L := matching S a
  let π := L.ι ≫ F.proj
  suffices H : ∃ q : nerve P ⟶ (L : SSet), q ≫ π = 𝟙 _ by
    obtain ⟨q,hq⟩ := H
    refine ⟨q ≫ L.ι,by rw [Category.assoc]; exact hq,?_⟩
    apply NatTrans.ext; funext m; ext z
    have e : F.proj.app _ (q.app _ z.val).val = z.val := by
      have w := ConcreteCategory.congr_hom (NatTrans.congr_app hq m) z.val
      exact w
    exact (matchAt (q.app _ z.val) (by rw [e]; exact z.property)).trans
      (congrArg (a.app _ ·) (Subtype.ext e))
  apply skeletalLift
  intro n x b h
  rw [Category.comp_id] at h ⊢
  let y := SSet.yonedaEquiv.symm x.val
  have bd : (b ≫ L.ι) ≫ F.proj = ∂Δ[n].ι ≫ y := by rw [Category.assoc]; exact h
  have sol : ∃ g : Δ[n] ⟶ F.total, ∂Δ[n].ι ≫ g = b ≫ L.ι ∧
      g ≫ F.proj = y ∧ Subcomplex.range g ≤ L := by
    by_cases hx : x.val ∈ S.obj _
    · have hy : Subcomplex.range y ≤ S := by
        rw [Subcomplex.range_eq_ofSimplex,Subcomplex.ofSimplex_le_iff]
        exact (SSet.yonedaEquiv.apply_symm_apply x.val).symm ▸ hx
      let j := Subcomplex.lift y hy
      refine ⟨j ≫ a,?_,by rw [Category.assoc,ha]; rfl,matchingRange _ ?_⟩
      · apply NatTrans.ext; funext m; ext z
        have e : F.proj.app _ (b.app _ z).val = (j.app _ z.val).val := by
          have w := ConcreteCategory.congr_hom (NatTrans.congr_app bd m) z
          exact w
        exact ((matchAt (b.app _ z) (by rw [e]; exact (j.app _ z.val).property)).trans
          (congrArg (a.app _ ·) (Subtype.ext e))).symm
      · intro m z hz
        exact congrArg (a.app _ ·) (Subtype.ext
          (by have w := ConcreteCategory.congr_hom (NatTrans.congr_app ha m) (j.app _ z); exact w.symm))
    obtain ⟨g,hg,kg⟩ := cell n x hx _ bd
    refine ⟨g,hg,kg,matchingRange _ ?_⟩
    intro m z hz
    have eq : F.proj.app _ (g.app _ z) = y.app _ z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app kg m) z
    have hmem : z ∈ ∂Δ[n].obj m := by
      rw [eq] at hz
      obtain ⟨θ,rfl⟩ := stdSimplex.objEquiv.symm.surjective z
      intro surj
      have : Epi θ := SimplexCategory.epi_iff_surjective.mpr surj
      apply hx
      apply (Subcomplex.ofSimplex_le_iff _ S).mp
      rw [← Subcomplex.ofSimplex_map_of_epi θ x.val]
      exact (Subcomplex.ofSimplex_le_iff _ S).mpr hz
    let t : (∂Δ[n] : SSet).obj m := ⟨z,hmem⟩
    have e : g.app _ z = (b.app _ t).val := ConcreteCategory.congr_hom (NatTrans.congr_app hg m) t
    exact e.trans ((matchAt (b.app _ t) (by rw [← e]; exact hz)).trans
      (congrArg (a.app _ ·) (Subtype.ext (congrArg (F.proj.app _ ·) e.symm))))
  obtain ⟨g,hg,kg,r⟩ := sol
  refine ⟨Subcomplex.lift g r,?_,?_⟩
  · apply (cancel_mono L.ι).mp
    rw [Category.assoc,Subcomplex.lift_ι,hg]
  · unfold π
    rw [← Category.assoc,Subcomplex.lift_ι,kg]

/-- Relative assembly requires initiality only at the first vertex of
nondegenerate positive-dimensional cells outside the prescribed region. -/
theorem assembleRelative (ha : a ≫ F.proj = S.ι)
    (q : ∀ i, (F.D i).Quasicategory)
    (init : ∀ n (x : (nerve P).nonDegenerate (n+1)), x.val ∉ S.obj _ →
      ∀ y, Contractible (mappingSpace (F.v (x.val.obj 0)) y)) :
    ∃ r : nerve P ⟶ F.total, r ≫ F.proj = 𝟙 _ ∧ S.ι ≫ r = a := by
  apply extendSection ha
  intro n x hx b e
  cases n with
  | zero =>
    apply solveCell e (SSet.const (F.v (x.val.obj 0))) SSet.boundary.hom_ext₀
    exact fun z => Or.inl (MappingUniversal.constVertex _ _)
  | succ n =>
    have := q (x.val.obj 0)
    obtain ⟨d,hd⟩ := initialBoundary (init n x hx) (boundaryAt e) (bdVertex e (point 0))
    exact solveCell e d hd (fun _ => Or.inr (by
      rw [boundary_obj_eq_univ 0 (n+1) (by omega)]; trivial))


variable {E : SSet.{u}}

/-- Read the first fiber and apply the given projection. -/
def projectTotal (F : System P) (p : ∀ i, F.D i ⟶ E)
    (hp : ∀ {i j} (h : i ≤ j), F.res h ≫ p i = p j) : F.total ⟶ E where
  app _ := ↾fun x => (p (x.p.obj 0)).app _ (readAt x _ le_rfl)
  naturality := by
    intro m n φ
    apply ConcreteCategory.hom_ext
    intro x
    let y := Cell.reindex x φ
    have h : x.p.obj 0 ≤ y.p.obj 0 := leOfHom (x.p.map (homOfLE (Fin.zero_le _)))
    have r := ConcreteCategory.congr_hom (NatTrans.congr_app (hp h) n)
      (readAt y _ le_rfl)
    refine r.symm.trans ?_
    have eq : (p (x.p.obj 0)).app _ (readAt y _ h) =
        E.map φ ((p (x.p.obj 0)).app _ (readAt x _ le_rfl)) := by
      rw [← readNat φ x _ le_rfl h]
      exact NatTrans.naturality_apply _ _ _
    exact (congrArg ((p (x.p.obj 0)).app n ·) (y.compat (𝟙 _) h le_rfl)).trans eq

theorem extendProjected (F : System P) (S : (nerve P).Subcomplex)
    {E : SSet.{u}} (p : ∀ i, F.D i ⟶ E)
    (hp : ∀ {i j} (h : i ≤ j), F.res h ≫ p i = p j)
    (q : ∀ i, (F.D i).Quasicategory)
    (a : ∀ {m} (z : (S : SSet).obj m) (i : P), i ≤ z.val.obj 0 → (F.D i).obj m)
    (hn : ∀ {m l} (φ : m ⟶ l) (z : (S : SSet).obj m) i h h',
      (F.D i).map φ (a z i h) = a ((S : SSet).map φ z) i h')
    (hc : ∀ {m} (z : (S : SSet).obj m) {i j} (h : i ≤ j) (k : j ≤ z.val.obj 0),
      (F.res h).app _ (a z j k) = a z i (h.trans k))
    (hv : ∀ z : Vertex (S : SSet), a z _ le_rfl = F.v (z.val.obj 0))
    (init : ∀ n (x : (nerve P).nonDegenerate (n+1)), x.val ∉ S.obj _ →
      ∀ y, Contractible (mappingSpace (F.v (x.val.obj 0)) y)) :
    ∃ w : nerve P ⟶ E, ∀ {m} (z : (S : SSet).obj m) i h,
      w.app _ z.val = (p i).app _ (a z i h) := by
  let c : ∀ {m}, (S : SSet).obj m → F.Cell m := fun z => {
    p := z.val
    val := fun θ => a ((S : SSet).map θ.op z)
    nat := fun θ φ s h => hn φ.op ((S : SSet).map θ.op z) s h _
    compat := fun θ _ _ w k => hc ((S : SSet).map θ.op z) w k
    vertex := fun θ => hv ((S : SSet).map θ.op z) }
  let b : (S : SSet) ⟶ F.total := {
    app := fun _ => ↾fun z => c z
    naturality := by
      intro m l φ
      apply ConcreteCategory.hom_ext
      intro z
      apply Cell.ext'
      · rfl
      · intros; rfl }
  obtain ⟨r,_,hr⟩ := assembleRelative (a := b) rfl q init
  refine ⟨r ≫ projectTotal F p hp, ?_⟩
  intro m z i h
  have e : r.app _ z.val = c z := ConcreteCategory.congr_hom (NatTrans.congr_app hr m) z
  change (projectTotal F p hp).app m (r.app _ z.val) = _
  rw [e]
  have idval : readAt (c z) _ le_rfl = a z _ le_rfl := by
    have t := hn (𝟙 m) z _ le_rfl le_rfl
    rw [(F.D (z.val.obj 0)).map_id] at t
    exact t.symm
  change (p (z.val.obj 0)).app m (readAt (c z) _ le_rfl) = _
  rw [idval]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hp h) m)
    (a z _ le_rfl)).symm.trans (congrArg ((p i).app m ·) (hc z h le_rfl))

end System
end GeoVolumeTwo.MotRelationsRankUnion
