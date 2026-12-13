import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelations
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDiagramGenerators
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInertMappingTests
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMonoidal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingCore
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeFamilies
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaInterchange
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaAssembly
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingExistenceCore
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaDescent

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategories
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDiagramGenerators
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotInertMappingTests
/-!
# Small symmetric monoidal infinity-categories

The reflection uses the tests on the simplex categories at every arity.
The proof of freeness uses two descriptions of tuples. The diagonal bar
construction keeps every permutation. The equivalent model in `Slots`
gives distinct natural-number labels to the entries at each vertex so
that pushforward along pointed maps is strictly functorial.

The universal property follows by left Kan extension from inert maps.
On the inert category, evaluation at one suffices for targets satisfying
the Segal condition. At each pointed arity the Kan extension is computed
over the groupoid of active maps. We verify its mapping-space universal
property by changing from coherent prisms to equivariant families and
contracting the extra choices of labels.

The public conditional statements are `ambient_conditional`,
`comparisons_conditional`, `reflection_conditional`,
`tupleCategory_conditional` and `free_conditional`.
-/

noncomputable section
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.Monoidal

lemma realizes_iff {A B : SSet.{u}} {a : Relations.Arrow Categories.{u}} {f : A ⟶ B}
    (h : Realizes a f) : CategoricalEquivalence (edgeFunctor a) ↔ CategoricalEquivalence f := by
  obtain ⟨s,t,rfl⟩ := h
  subst A B
  simp

lemma local_iff (det : SmallCategories.Expected.detection.{u})
    {r : ℕ → ℕ → Relations.Arrow Ambient.{u}} (hr : Comparisons r) (x : Vertex Ambient.{u}) :
    Relations.Local (relations r) x ↔ Segal x := by
  obtain ⟨d,hd,w⟩ := hr
  constructor
  · intro h n
    obtain ⟨a,ha,e⟩ := w x n
    exact (realizes_iff ha).mp ((det d hd a).2.mp ((det d hd a).1.mp
      (fun m => (e m).mp (h _ ⟨(n,m),rfl⟩))))
  · rintro h _ ⟨⟨n,m⟩,rfl⟩
    obtain ⟨a,ha,e⟩ := w x n
    exact (e m).mpr ((det d hd a).1.mpr ((det d hd a).2.mpr
      ((realizes_iff ha).mpr (h n))) m)

lemma reflectOfComparisons (det : SmallCategories.Expected.detection.{u})
    (ref : Relations.Expected.reflection.{u+1,u})
    (amb : Monoidal.Expected.ambient.{u}) (cmp : Monoidal.Expected.comparisons.{u}) :
    Monoidal.Expected.reflection.{u} := by
  obtain ⟨r,hr⟩ := cmp
  have sm : Small.{u} (relations r) := by unfold relations; infer_instance
  obtain ⟨D,L,i,hD,hi,hL,hp,_⟩ := ref _ amb _ sm
  exact ⟨r,D,L,i,hr,local_iff det hr,hD,hi,hL,hp,hD.2⟩

/-! ## Filling inner horns of the permutation bar construction -/

namespace Bar
open SSet
variable {K : SSet.{u}} {n m l : SimplexCategory} {N : ℕ}

def pack (p : Index m → Equiv.Perm (Fin N)) (x : Fin N → K.obj (op m)) : Tuple K m where
  len := N
  move i j := (p i).symm.trans (p j)
  refl i := by ext; simp
  trans i j k := by ext; simp
  entry i b := x ((p i).symm b)
  compat i j b := by simp

lemma restrict_pack (p : Index m → Equiv.Perm (Fin N)) (x : Fin N → K.obj (op m))
    (a : l ⟶ m) : (pack p x).restrict a = pack (p ∘ a.toOrderHom) (fun b => K.map a.op (x b)) :=
  rfl

lemma pack_exists (z : Tuple K m) (i : Index m) (e : z.len = N) :
    ∃ (p : Index m → Equiv.Perm (Fin N)) (x : Fin N → K.obj (op m)),
      p i = Equiv.refl _ ∧ z = pack p x := by
  subst N
  refine ⟨z.move i,z.entry i,z.refl i,?_⟩
  have inv (j) : (z.move i j).symm = z.move j i := by
    apply Equiv.ext; intro a
    apply (z.move i j).injective
    rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, z.trans, z.refl]
    rfl
  unfold pack
  have h : (fun j k => (z.move i j).symm.trans (z.move i k)) = z.move := by
    funext j k
    rw [inv,z.trans]
  have g : (fun j b => z.entry i ((z.move i j).symm b)) = z.entry := by
    funext j b
    rw [inv,z.compat]
  simp only [h,g]

lemma pack_inj {p q : Index m → Equiv.Perm (Fin N)} {x y : Fin N → K.obj (op m)}
    (e : pack p x = pack q y) {i : Index m} (hi : p i = q i) : p = q ∧ x = y := by
  unfold pack at e
  injection e with _ h g
  constructor
  · funext j
    have a := congrFun (congrFun h i) j
    apply Equiv.ext; intro b
    simpa [hi] using DFunLike.congr_fun a (q i b)
  · funext b
    simpa [hi] using congrFun (congrFun g i) (q i b)

open GeoVolumeTwo.MotMappingCore.LongHom
variable {i : Index n} (hi : 0 < i) (hl : i < Fin.last n.len)
  (H : (horn n.len i : SSet) ⟶ tuples K)

def cell (r : n ⟶ n) (d : Missing i r) : (horn.{u} n.len i : SSet).obj (op n) :=
  ⟨stdSimplex.objEquiv.symm r, by
    obtain ⟨j,e,h⟩ := d
    rw [mem_horn_iff,ne_eq,Set.eq_univ_iff_forall]
    intro w
    rcases w j with ⟨x,hx⟩|hx
    · exact h x hx
    · exact e hx⟩

def face (r : n ⟶ n) (d : Missing i r) : Tuple K n := H.app _ (cell r d)

lemma subface (p r : n ⟶ n) (dp : Missing i p) (dr : Missing i r) (e : p ≫ r = p) :
    face H p dp = (face H r dr).restrict p := by
  have he : (horn n.len i : SSet.{u}).map p.op (cell r dr) = cell p dp := by
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    exact e
  exact (congrArg (H.app _) he.symm).trans (NatTrans.naturality_apply H p.op (cell r dr))

include hi hl in
lemma spoke (a : Index n) :
    ∃ p : n ⟶ n, Missing i p ∧ p.toOrderHom i = i ∧ p.toOrderHom a = a ∧
      ∀ r : n ⟶ n, r.toOrderHom i = i → r.toOrderHom a = a → p ≫ r = p := by
  let s : Flag n n := fun _ => {i,a}
  have h : Admissible (min i a) (max i a) s := by
    refine ⟨monotone_const,fun t => ?_⟩
    rcases le_total i a with e|e <;> simp [s,e,
      Set.insert_subset_iff, Set.singleton_subset_iff]
  have v : Visible i s := by
    by_cases e : a = 0
    · exact ⟨Fin.last _,hl.ne',fun _ => by simp [s,e,hl.ne',(hi.trans hl).ne']⟩
    exact ⟨0,hi.ne,fun _ => by simp [s,hi.ne,Ne.symm e]⟩
  obtain ⟨p,d,f,g⟩ := adapted h v
  refine ⟨p,d,f 0 _ (by simp [s]),f 0 _ (by simp [s]),fun r ri ra => g _ ?_⟩
  intro t j hj
  simp [s] at hj
  rcases hj with rfl|rfl <;> assumption

include hi hl in
lemma charts :
    ∃ (N : ℕ) (p : Index n → Equiv.Perm (Fin N)),
      ∀ (r : n ⟶ n) (d : Missing i r), r.toOrderHom i = i →
        ∃ x : Fin N → K.obj (op n),
          ∃ q : Index n → Equiv.Perm (Fin N), face H r d = pack q x ∧
            ∀ j, r.toOrderHom j = j → q j = p j := by
  let N := (face H _ (missConst hi hl i)).len
  have ex (r : n ⟶ n) (d : Missing i r) (e : r.toOrderHom i = i) :
      ∃ (q : Index n → Equiv.Perm (Fin N)) (x : Fin N → K.obj (op n)),
        q i = Equiv.refl _ ∧ face H r d = pack q x := by
    apply pack_exists
    have eq : n.const n i ≫ r = n.const n i := by ext : 2; funext j; exact e
    exact (congrArg Tuple.len (subface H _ r (missConst hi hl i) d eq)).symm
  choose b db bi bj stable using spoke hi hl
  choose q x qi hx using ex
  refine ⟨N,fun j => q (b j) (db j) (bi j) j,fun r d e => ⟨x r d e,⟨q r d e,hx r d e,?_⟩⟩⟩
  intro j hj
  have w := subface H _ r (db j) d (stable j r e hj)
  rw [hx _ _ (bi j),hx r d e,restrict_pack] at w
  have a := (pack_inj w (i := i) (by simp [bi,qi])).1
  simpa [bj] using (congrFun a j).symm

lemma cover (z : (horn.{u} n.len i : SSet).obj (op m)) :
    ∃ r : n ⟶ n, Missing i r ∧ r.toOrderHom i = i ∧
      ∀ j, r.toOrderHom ((stdSimplex.objEquiv z.val).toOrderHom j) =
        (stdSimplex.objEquiv z.val).toOrderHom j := by
  let f : m ⟶ n := stdSimplex.objEquiv z.val
  let s : Flag n n := fun _ => insert i (Set.range f.toOrderHom)
  let a := f.toOrderHom 0
  let b := f.toOrderHom (Fin.last m.len)
  have h : Admissible (min i a) (max i b) s := by
    refine ⟨monotone_const,fun t => ⟨?_,?_,?_⟩⟩
    · rcases le_total i a with e|e
      · rw [min_eq_left e]; exact Or.inl rfl
      · rw [min_eq_right e]; exact Or.inr ⟨0,rfl⟩
    · rcases le_total i b with e|e
      · rw [max_eq_right e]; exact Or.inr ⟨Fin.last _,rfl⟩
      · rw [max_eq_left e]; exact Or.inl rfl
    · rintro _ (rfl|⟨x,rfl⟩)
      · exact ⟨min_le_left _ _,le_max_left _ _⟩
      exact ⟨(min_le_right _ _).trans (f.toOrderHom.monotone (Fin.zero_le _)),
        (f.toOrderHom.monotone (Fin.le_last _)).trans (le_max_right _ _)⟩
  have v : Visible i s := by
    have hz := z.property
    rw [mem_horn_iff,ne_eq,Set.eq_univ_iff_forall,not_forall] at hz
    obtain ⟨j,hj⟩ := hz
    exact ⟨j,fun e => hj (Or.inr e),fun _ h => hj (Or.symm h)⟩
  obtain ⟨p,d,hp,_⟩ := adapted h v
  exact ⟨p,d,hp 0 i (Or.inl rfl),fun j => hp 0 _ (Or.inr ⟨j,rfl⟩)⟩

include hi hl in
lemma trivialize :
    ∃ (N : ℕ) (p : Index n → Equiv.Perm (Fin N)),
      ∀ (m : SimplexCategoryᵒᵖ) (z : (horn n.len i : SSet.{u}).obj m),
        ∃ x : Fin N → K.obj m, H.app _ z = pack (p ∘ (stdSimplex.objEquiv z.val).toOrderHom) x := by
  obtain ⟨N,p,hp⟩ := charts hi hl H
  refine ⟨N,p,fun m z => ?_⟩
  let f : m.unop ⟶ n := stdSimplex.objEquiv z.val
  obtain ⟨r,d,e,g⟩ := cover (m := m.unop) z
  obtain ⟨x,q,hx,hq⟩ := hp r d e
  have ze : (horn n.len i : SSet.{u}).map f.op (cell r d) = z := by
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext : 2
    funext j
    exact g j
  have w : H.app _ z = (face H r d).restrict f :=
    (congrArg (H.app _) ze.symm).trans (NatTrans.naturality_apply H f.op (cell r d))
  have a : q ∘ f.toOrderHom = p ∘ f.toOrderHom := funext fun j => hq _ (g j)
  refine ⟨fun b => K.map f.op (x b),?_⟩
  rw [w,hx,restrict_pack,a]

include hi hl in
lemma fill [K.Quasicategory] :
    ∃ σ : stdSimplex.obj n ⟶ tuples K, H = (horn n.len i).ι ≫ σ := by
  obtain ⟨N,p,hp⟩ := trivialize hi hl H
  choose x hx using hp
  have nat (a b : SimplexCategoryᵒᵖ) (f : a ⟶ b) (z : (horn n.len i : SSet.{u}).obj a) :
      x b ((horn n.len i : SSet.{u}).map f z) = fun j => K.map f (x a z j) := by
    have e := NatTrans.naturality_apply H f z
    rw [hx,hx] at e
    exact (pack_inj (e.trans (restrict_pack _ _ f.unop)) (i := 0) rfl).2
  let L (j : Fin N) : (horn n.len i : SSet) ⟶ K :=
    { app := fun a => ↾fun z => x a z j
      naturality := by
        intro a b f
        ext z
        exact congrFun (nat a b f z) j }
  choose y hy using fun j => Quasicategory.hornFilling hi hl (L j)
  let t : Tuple K n := pack p (fun j => yonedaEquiv (y j))
  refine ⟨yonedaEquiv.symm (show (tuples K).obj (op n) from t),?_⟩
  ext m z
  let f : m.unop ⟶ n := stdSimplex.objEquiv z.val
  change H.app _ z = t.restrict f
  unfold t
  rw [hx,restrict_pack]
  congr 1
  funext j
  have e : L j = (horn n.len i).ι ≫ yonedaEquiv.symm (yonedaEquiv (y j)) := by
    rw [Equiv.symm_apply_apply,hy]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) z

end Bar

theorem tupleCategory_conditional : Monoidal.Expected.tupleCategory.{u} := by
  intro K hK
  constructor
  intro n i H hi hl
  exact Bar.fill (n := ⦋n+2⦌) (i := i) hi hl H

namespace TestEdge
open SSet CartesianMonoidalCategory GeoVolumeTwo.MotMappingCore.Pointwise

def coordinate (K : SSet.{u}) {n : ℕ} (j : Fin n) : power K n ⟶ K where
  app _ := ↾fun x => x j
  naturality _ _ _ := rfl

lemma powerQuasi {K : SSet.{u}} (hK : K.Quasicategory) (n : ℕ) :
    (power K n).Quasicategory := by
  constructor
  intro m i H hi hl
  choose f hf using fun j : Fin n => Quasicategory.hornFilling hi hl (H ≫ coordinate K j)
  let g : Δ[m+2] ⟶ power K n :=
    { app := fun _ => ↾fun x j => (f j).app _ x
      naturality := by
        intro a b t
        ext x
        funext j
        exact NatTrans.naturality_apply (f j) t x }
  refine ⟨g,?_⟩
  ext a x
  funext j
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hf j) a) x

variable {X Y : InfinityCategory.{u}}

def endpoint (X Y : InfinityCategory.{u}) : Fin 2 → InfinityCategory.{u}
  | 0 => X
  | 1 => Y

def along (f : X.val ⟶ Y.val) (i j : Fin 2) (h : i ≤ j) :
    (endpoint X Y i).val ⟶ (endpoint X Y j).val :=
  match i,j with
  | 0,0 => 𝟙 _
  | 0,1 => f
  | 1,1 => 𝟙 _
  | 1,0 => False.elim (by revert h; decide)

lemma compose (f : X.val ⟶ Y.val) (i j k : Fin 2) (h : i ≤ j) (g : j ≤ k) :
    along (X := X) (Y := Y) f i j h ≫ along f j k g = along f i k (h.trans g) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | contradiction

def edge (f : X.val ⟶ Y.val) : Relations.Arrow Categories.{u} where
  ob := endpoint X Y
  act i j _ _ h := snd _ _ ≫ along f i j (((h.2 0).2.2 (h.2 0).1).2)
  inv i j _ _ h _ _ x :=
    good_map (along f i j (((h.2 0).2.2 (h.2 0).1).2)) (goodConstant _ x)
  natural _ _ _ _ _ _ _ _ := rfl
  unit i _ _ _ _ x := by fin_cases i <;> rfl
  comp i j k m _ _ _ h g _ _ x := by
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (compose (X := X) (Y := Y) f i j k (((h.2 0).2.2 (h.2 0).1).2)
        (((g.2 0).2.2 (g.2 0).1).2)) (op m)) x).symm

lemma realizes (f : X.val ⟶ Y.val) : Realizes (edge (X := X) (Y := Y) f) f :=
  ⟨rfl,rfl,rfl⟩

def comparison (F : MonoidalDiagram.{u}) (n : ℕ) : Relations.Arrow Categories.{u} :=
  edge (X := ⟨value F n, (F.app (op ⦋0⦌) (nerveEquiv.symm ⟨n⟩) |>.ob 0).property⟩)
    (Y := ⟨power (value F 1) n, powerQuasi
      (K := value F 1) (F.app (op ⦋0⦌) (nerveEquiv.symm ⟨1⟩) |>.ob 0).property n⟩) (segalMap F n)

lemma comparison_realizes (F : MonoidalDiagram.{u}) (n : ℕ) :
    Realizes (comparison F n) (segalMap F n) := ⟨rfl,rfl,rfl⟩

end TestEdge

lemma aritySmall : Small.{u} (nerve PointedArity.{u+1}).N := by
  have s : Small.{u} PointedArity.{u+1} :=
    small_of_injective (f := PointedArity.size) (by rintro ⟨i⟩ ⟨j⟩ rfl; rfl)
  have sm (m : ℕ) : Small.{u} ((nerve PointedArity.{u+1}) _⦋m⦌) := by
    let D := Fin (m+1)
    let T := Σ p : D → PointedArity.{u+1}, ∀ i j : D, (i ⟶ j) → (p i ⟶ p j)
    let enc : (D ⥤ PointedArity.{u+1}) → T := fun F => ⟨F.obj,@F.map⟩
    change Small.{u} (D ⥤ PointedArity.{u+1})
    have : Small.{u} T := by unfold T; infer_instance
    apply small_of_injective (f := enc)
    rintro ⟨x,f,h,g⟩ ⟨y,p,k,l⟩ e
    change (Sigma.mk (β := fun p : D → PointedArity.{u+1} =>
      ∀ i j : D, (i ⟶ j) → (p i ⟶ p j)) x (@f)) = ⟨y,@p⟩ at e
    cases e
    rfl
  let X := nerve PointedArity.{u+1}
  let enc : X.N → Σ m, X _⦋m⦌ := fun z => ⟨z.dim,z.simplex⟩
  have : Small.{u} (Σ m, X _⦋m⦌) := by unfold X; infer_instance
  apply small_of_injective (f := enc)
  rintro ⟨@⟨m,x⟩,h⟩ ⟨@⟨n,y⟩,g⟩ e
  change (Sigma.mk (β := fun m => X _⦋m⦌) m x) = ⟨n,y⟩ at e
  cases e
  rfl

lemma ambientQuasi (pres : SmallCategories.Expected.presentable.{u}) :
    Ambient.{u}.Quasicategory := by
  obtain ⟨κ,h⟩ := pres.1
  have := h.1
  exact MotMappingCore.exponentials.2 _ _

/- A strict model of the pointed-set action. At each vertex the slots
of a tuple occupy distinct natural numbers. Merge by taking the union
of the labelled strands. Sorting recovers the ordinary tuple. -/
/-! ## Strictly functorial unions of labelled tuples -/

namespace Slots

variable {K : SSet.{u}} {m l : SimplexCategory} {n k : ℕ}

abbrev Strand (K : SSet.{u}) (m : SimplexCategory) :=
  (Index m → ℕ) × K.obj (op m)

structure Row (K : SSet.{u}) (m : SimplexCategory) where
  data : Tuple K m
  pos : Index m → Fin data.len → ℕ
  inc : ∀ i, StrictMono (pos i)

def Row.strand (x : Row K m) (i : Index m) (a : Fin x.data.len) : Strand K m :=
  (fun j => x.pos j (x.data.move i j a), x.data.entry i a)

@[simp] lemma Row.at_self (x : Row K m) (i : Index m) (a : Fin x.data.len) :
    (x.strand i a).1 i = x.pos i a := by simp [strand,x.data.refl]

lemma Row.reindex (x : Row K m) (i j : Index m) (a : Fin x.data.len) :
    x.strand j (x.data.move i j a) = x.strand i a := by
  apply Prod.ext
  · funext t
    change x.pos t (x.data.move j t (x.data.move i j a)) = x.pos t _
    rw [← Equiv.trans_apply, x.data.trans]
  exact x.data.compat _ _ _

def Row.tracks (x : Row K m) : Set (Strand K m) := Set.range (x.strand 0)

lemma Row.range (x : Row K m) (i : Index m) : Set.range (x.strand i) = x.tracks := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,x.reindex i 0 a⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,x.reindex 0 i a⟩

lemma Row.pos_range (x : Row K m) (i : Index m) :
    Set.range (x.pos i) = (fun z : Strand K m => z.1 i) '' x.tracks := by
  rw [← x.range i, ← Set.range_comp]
  simp [Function.comp_def]

lemma Row.unique (x : Row K m) (i : Index m) {z w : Strand K m}
    (hz : z ∈ x.tracks) (hw : w ∈ x.tracks) (e : z.1 i = w.1 i) : z = w := by
  rw [← x.range i] at hz hw
  obtain ⟨a,rfl⟩ := hz
  obtain ⟨b,rfl⟩ := hw
  rw [at_self,at_self] at e
  rw [(x.inc i).injective e]

lemma Row.ext_tracks {x y : Row K m} (h : x.tracks = y.tracks) : x = y := by
  have hp (i) : Set.range (x.pos i) = Set.range (y.pos i) := by
    rw [x.pos_range,y.pos_range,h]
  have hl := congrArg Set.ncard (hp 0)
  rw [Set.ncard_range_of_injective (x.inc 0).injective,
    Set.ncard_range_of_injective (y.inc 0).injective] at hl
  simp only [Nat.card_fin] at hl
  obtain ⟨⟨a,p,r,t,e,c⟩,s,hs⟩ := x
  obtain ⟨⟨b,q,r',t',f,c'⟩,d,hd⟩ := y
  change a = b at hl
  subst b
  have sd : s = d := funext fun i => ((hs i).range_inj_of_wellFoundedLT (hd i)).mp (hp i)
  subst d
  let x : Row K m := ⟨⟨a,p,r,t,e,c⟩,s,hs⟩
  let y : Row K m := ⟨⟨a,q,r',t',f,c'⟩,s,hd⟩
  have w (i : Index m) (j : Fin a) : x.strand i j = y.strand i j := by
    apply x.unique i
    · rw [← x.range i]; exact ⟨_,rfl⟩
    · rw [show x.tracks = y.tracks from h, ← y.range i]; exact ⟨_,rfl⟩
    · rw [at_self,at_self]
  have pq : p = q := by
    funext i j
    apply Equiv.ext
    intro a
    exact (hs j).injective (congrArg (fun z => z.1 j) (w i a))
  have ef : e = f := funext fun i => funext fun j => congrArg Prod.snd (w i j)
  subst q f
  rfl

def Row.pull (x : Row K m) (a : l ⟶ m) : Row K l :=
  ⟨x.data.restrict a, x.pos ∘ a.toOrderHom, fun i => x.inc (a.toOrderHom i)⟩

def pullStrand (a : l ⟶ m) (z : Strand K m) : Strand K l :=
  (z.1 ∘ a.toOrderHom, K.map a.op z.2)

lemma Row.pull_tracks (x : Row K m) (a : l ⟶ m) :
    (x.pull a).tracks = pullStrand a '' x.tracks := by
  rw [← x.range (a.toOrderHom 0), ← Set.range_comp]
  rfl

lemma sort_labels {N : ℕ} (f : Fin N → ℕ) (hf : Function.Injective f) :
    ∃ (p : Equiv.Perm (Fin N)) (g : Fin N → ℕ), StrictMono g ∧ ∀ a, g (p a) = f a := by
  let s := Finset.univ.image f
  have hs : s.card = N := by simp [s, Finset.card_image_of_injective _ hf]
  let g := s.orderEmbOfFin hs
  have e : Set.range f = Set.range g := by simp [g,s]
  have h : ∀ a, ∃ b, g b = f a := fun a => show f a ∈ Set.range g from e ▸ Set.mem_range_self a
  choose p hp using h
  have inj : Function.Injective p := by
    intro a b h
    apply hf
    rw [← hp,← hp,h]
  exact ⟨Equiv.ofBijective p (And.intro inj (Finite.surjective_of_injective inj)),g,g.strictMono,hp⟩

lemma realize_tracks (S : Set (Strand K m)) (fin : S.Finite)
    (inj : ∀ i, Set.InjOn (fun z : Strand K m => z.1 i) S) :
    ∃ x : Row K m, x.tracks = S := by
  let _ := fin.fintype
  let N := Fintype.card S
  let z : Fin N ≃ S := (Fintype.equivFin S).symm
  have hi (i : Index m) : Function.Injective (fun a => (z a).val.1 i) := by
    intro a b h
    exact z.injective (Subtype.ext (inj i (z a).property (z b).property h))
  choose p g hg eq using fun i => sort_labels _ (hi i)
  let x : Row K m := ⟨Bar.pack p (fun a => (z a).val.2),g,hg⟩
  have w (a : Fin N) : x.strand 0 (p 0 a) = (z a).val := by
    apply Prod.ext
    · funext j
      change g j (p j ((p 0).symm (p 0 a))) = _
      rw [Equiv.symm_apply_apply,eq]
    · change (z ((p 0).symm (p 0 a))).val.2 = _
      rw [Equiv.symm_apply_apply]
  refine ⟨x,Set.ext fun b => ⟨?_,?_⟩⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨a,rfl⟩ := (p 0).surjective i
    rw [w]
    exact (z a).property
  · intro hb
    obtain ⟨a,ha⟩ := z.surjective ⟨b,hb⟩
    exact ⟨p 0 a,(w a).trans (congrArg Subtype.val ha)⟩

/-- At each vertex all colours use disjoint sets of slots. -/
structure Multi (K : SSet.{u}) (n : ℕ) (m : SimplexCategory) where
  row : Fin n → Row K m
  sep : ∀ i a b j k, (row a).pos i j = (row b).pos i k → a = b

def Multi.pull (x : Multi K n m) (a : l ⟶ m) : Multi K n l :=
  ⟨fun j => (x.row j).pull a,fun i => x.sep (a.toOrderHom i)⟩

lemma Multi.ext {x y : Multi K n m} (h : ∀ j, (x.row j).tracks = (y.row j).tracks) : x = y := by
  have : x.row = y.row := funext fun j => Row.ext_tracks (h j)
  cases x; cases y; cases this; rfl

def space (K : SSet.{u}) (n : ℕ) : SSet.{u} where
  obj m := Multi K n m.unop
  map a := ↾fun x => x.pull a.unop
  map_id := by
    intro m
    ext x
    apply Multi.ext
    intro j
    change ((x.row j).pull (𝟙 _)).tracks = _
    rw [Row.pull_tracks,show pullStrand (K := K) (𝟙 m.unop) = id by
      funext z; simp [pullStrand],Set.image_id]
    rfl
  map_comp := by
    intro m l k a b
    ext x
    apply Multi.ext
    intro j
    change ((x.row j).pull (b.unop ≫ a.unop)).tracks =
      (((x.row j).pull a.unop).pull b.unop).tracks
    rw [Row.pull_tracks,Row.pull_tracks,Row.pull_tracks, Set.image_image]
    congr 1
    funext z
    simp [pullStrand]
    rfl

def forget (K : SSet.{u}) (n : ℕ) : space K n ⟶ power (tuples K) n where
  app _ := ↾fun x i => (x.row i).data
  naturality _ _ _ := rfl

lemma Multi.separate (x : Multi K n m) {a b : Fin n} (i : Index m) {u v : Strand K m}
    (hu : u ∈ (x.row a).tracks) (hv : v ∈ (x.row b).tracks) (e : u.1 i = v.1 i) :
    a = b ∧ u = v := by
  have ab : a = b := by
    rw [← Row.range _ i] at hu hv
    obtain ⟨j,rfl⟩ := hu
    obtain ⟨h,rfl⟩ := hv
    rw [Row.at_self,Row.at_self] at e
    exact x.sep i a b j h e
  subst b
  exact ⟨rfl,(x.row a).unique i hu hv e⟩

def gather (x : Multi K n m) (f : Fin n → Option (Fin k)) (b : Fin k) : Set (Strand K m) :=
  {z | ∃ a, f a = some b ∧ z ∈ (x.row a).tracks}

lemma collect (x : Multi K n m) (f : Fin n → Option (Fin k)) :
    ∃ y : Multi K k m, ∀ b, (y.row b).tracks = gather x f b := by
  have h (b : Fin k) : ∃ r : Row K m, r.tracks = gather x f b := by
    apply realize_tracks
    · refine (Set.finite_iUnion (fun a => Set.finite_range ((x.row a).strand 0))).subset ?_
      rintro z ⟨a,_,hz⟩
      exact Set.mem_iUnion.mpr ⟨a,hz⟩
    · rintro i u ⟨a,_,hu⟩ v ⟨b,_,hv⟩ e
      exact (x.separate i hu hv e).2
  choose r hr using h
  refine ⟨⟨r,?_⟩,hr⟩
  intro i a b j l e
  have w (c) (s : Fin (r c).data.len) : (r c).strand i s ∈ gather x f c := by
    rw [← hr,← Row.range _ i]
    exact ⟨s,rfl⟩
  obtain ⟨d,hd,p⟩ := w a j
  obtain ⟨g,hg,q⟩ := w b l
  have dg := (x.separate i p q (by simpa using e)).1
  subst g
  exact Option.some.inj (hd.symm.trans hg)

def send (K : SSet.{u}) (f : Fin n → Option (Fin k)) : space K n ⟶ space K k where
  app _ := ↾fun x => (collect x f).choose
  naturality := by
    intro a b r
    ext x
    apply Multi.ext
    intro j
    change (((collect (x.pull r.unop) f).choose).row j).tracks =
      (((collect x f).choose.row j).pull r.unop).tracks
    erw [(collect _ _).choose_spec, Row.pull_tracks,(collect (m := a.unop) x f).choose_spec j]
    ext z
    constructor
    · rintro ⟨i,h,hz⟩
      change z ∈ ((x.row i).pull r.unop).tracks at hz
      rw [Row.pull_tracks] at hz
      obtain ⟨t,p,rfl⟩ := hz
      exact ⟨t,⟨i,h,p⟩,rfl⟩
    · rintro ⟨w,⟨i,h,p⟩,rfl⟩
      refine ⟨i,h,?_⟩
      change _ ∈ ((x.row i).pull r.unop).tracks
      rw [Row.pull_tracks]
      exact ⟨w,p,rfl⟩

lemma send_tracks (f : Fin n → Option (Fin k)) (x : Multi K n m) (j : Fin k) :
    (((send K f).app (op m) x).row j).tracks = gather x f j :=
  (collect x f).choose_spec j

lemma send_id (K : SSet.{u}) (n : ℕ) : send K (some : Fin n → _) = 𝟙 _ := by
  ext a x
  apply Multi.ext
  intro j
  change ((collect (m := a.unop) x some).choose.row j).tracks = (x.row j).tracks
  erw [(collect (m := a.unop) x some).choose_spec j]
  simp [gather]

lemma send_comp {l : ℕ} (K : SSet.{u}) (f : Fin n → Option (Fin k)) (g : Fin k → Option (Fin l)) :
    send K (fun i => (f i).bind g) = send K f ≫ send K g := by
  ext a x
  apply Multi.ext
  intro j
  change ((collect (m := a.unop) x (fun i => (f i).bind g)).choose.row j).tracks =
    ((collect (collect (m := a.unop) x f).choose g).choose.row j).tracks
  erw [(collect _ _).choose_spec, (collect (collect (m := a.unop) x f).choose g).choose_spec j]
  ext z
  constructor
  · rintro ⟨i,h,p⟩
    cases w : f i with
    | none => simp [w] at h
    | some b =>
      refine ⟨b,by simpa [w] using h,?_⟩
      erw [(collect (m := a.unop) x f).choose_spec b]
      exact ⟨i,w,p⟩
  · rintro ⟨b,h,p⟩
    erw [(collect (m := a.unop) x f).choose_spec b] at p
    obtain ⟨i,e,q⟩ := p
    exact ⟨i,by simpa [e] using h,q⟩

/-- Lengths and slot supports, independent of the simplex labels. -/
abbrev Layout (n : ℕ) := Fin n → Set ℕ

def Multi.layout (x : Multi K n m) (i : Index m) : Layout n :=
  fun j => Set.range ((x.row j).pos i)

def Fits (d : Fin n → ℕ) (s : Layout n) : Prop :=
  ∃ p : ∀ j, Fin (d j) → ℕ, (∀ j, StrictMono (p j)) ∧ (∀ j, Set.range (p j) = s j) ∧
    ∀ j k a b, p j a = p k b → j = k

lemma fits_default (d : Fin n → ℕ) : ∃ s, Fits d s := by
  let p (j : Fin n) (a : Fin (d j)) := a.val * n + j.val
  refine ⟨fun j => Set.range (p j),p,?_,fun _ => rfl,?_⟩
  · intro j a b h
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h (Nat.zero_lt_of_lt j.isLt)) _
  intro j k a b e
  have w (i : Fin n) (v : Fin (d i)) : p i v % n = i.val := by
    simp [p,Nat.add_mod,Nat.mod_eq_of_lt i.isLt]
  exact Fin.ext ((w j a).symm.trans ((congrArg (· % n) e).trans (w k b)))

def lengths (x : Fin n → Tuple K m) := fun j => (x j).len

lemma Multi.fits (x : Multi K n m) (i : Index m) :
    Fits (fun j => (x.row j).data.len) (x.layout i) :=
  ⟨fun j => (x.row j).pos i, fun j => (x.row j).inc i, fun _ => rfl, x.sep i⟩

lemma Multi.ext_layout {x y : Multi K n m}
    (h : ∀ j, (x.row j).data = (y.row j).data) (e : ∀ i, x.layout i = y.layout i) : x = y := by
  apply Multi.ext
  intro j
  have he : ∀ i, Set.range ((x.row j).pos i) = Set.range ((y.row j).pos i) :=
    fun i => congrFun (e i) j
  have eq := h j
  generalize x.row j = a, y.row j = b at he eq ⊢
  obtain ⟨x,f,hf⟩ := a
  obtain ⟨y,g,hg⟩ := b
  change x = y at eq
  subst y
  have : f = g := funext fun i => ((hf i).range_inj_of_wellFoundedLT (hg i)).mp (he i)
  subst g
  rfl

lemma decorate (x : Fin n → Tuple K m) (s : Index m → Layout n)
    (h : ∀ i, Fits (lengths x) (s i)) :
    ∃ y : Multi K n m, (∀ j, (y.row j).data = x j) ∧ ∀ i, y.layout i = s i := by
  unfold Fits at h
  choose p hp hr he using h
  exact ⟨⟨fun j => ⟨x j,fun i => p i j,fun i => hp i j⟩,he⟩,
    fun _ => rfl,fun i => funext (hr i)⟩

def corner {X : SSet.{u}} {a : SimplexCategoryᵒᵖ} (x : X.obj a) (i : Index a.unop) : Vertex X :=
  X.map (SimplexCategory.const ⦋0⦌ a.unop i).op x

lemma corner_map {X : SSet.{u}} {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    (x : X.obj a) (i : Index b.unop) :
    corner (X := X) (X.map f x) i = corner (X := X) x (f.unop.toOrderHom i) := by
  unfold corner
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

variable {A B : SSet.{u}}

lemma lift_layout (g : B ⟶ power (tuples K) n) (s : Vertex B → Layout n)
    (h : ∀ v, Fits (lengths (m := ⦋0⦌) (K := K) (g.app _ v)) (s v)) :
    ∃ p : B ⟶ space K n, p ≫ forget K n = g ∧
      ∀ a (x : B.obj a) (i : Index a.unop), (p.app _ x).layout i = s (corner (X := B) x i) := by
  have w (a : SimplexCategoryᵒᵖ) (x : B.obj a) (i : Index a.unop) :
      Fits (lengths (m := a.unop) (K := K) (g.app a x)) (s (corner (X := B) x i)) := by
    have e := h (corner (X := B) x i)
    unfold corner at e
    rw [NatTrans.naturality_apply] at e
    exact e
  choose y hy ey using fun a x => decorate _ _ (w a x)
  let p : B ⟶ space K n :=
    { app := fun a => ↾fun x => y a x
      naturality := by
        intro a b f
        ext x
        change y b (B.map f x) = (y a x).pull f.unop
        apply Multi.ext_layout
        · intro j
          change _ = ((y a x).row j).data.restrict f.unop
          rw [hy,hy,NatTrans.naturality_apply]
          rfl
        · intro i
          change _ = (y a x).layout (f.unop.toOrderHom i)
          rw [ey,ey,corner_map] }
  refine ⟨p,?_,ey⟩
  ext a x
  exact funext (hy a x)

lemma forget_trivial (K : SSet.{u}) (n : ℕ) : Kan.Trivial (forget K n) := by
  classical
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  have wi (v : Vertex A) : Fits (lengths (m := ⦋0⦌) (K := K) (b.app _ (i.app _ v)))
      ((a.app _ v).layout 0) := by
    have e : b.app _ (i.app _ v) = (forget K n).app _ (a.app _ v) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app sq.w.symm _) v
    rw [e]
    exact Multi.fits (a.app _ v) 0
  have ex (v : Vertex B) :
      ∃ t, Fits (lengths (m := ⦋0⦌) (K := K) (b.app _ v)) t ∧
        ∀ u : Vertex A, i.app _ u = v → t = (a.app _ u).layout 0 := by
    by_cases h : ∃ u : Vertex A, i.app _ u = v
    · obtain ⟨u,rfl⟩ := h
      refine ⟨_,wi u,fun w e => ?_⟩
      have wu : w = u := injective_of_mono (i.app _) e
      rw [wu]
    · obtain ⟨t,ht⟩ := fits_default (lengths (m := ⦋0⦌) (K := K) (b.app _ v))
      exact ⟨t,ht,fun u e => False.elim (h ⟨u,e⟩)⟩
  choose s hs es using ex
  obtain ⟨p,ep,hp⟩ := lift_layout b s hs
  refine ⟨⟨p,?_,ep⟩⟩
  have eq : (i ≫ p) ≫ forget K n = a ≫ forget K n := by
    rw [Category.assoc,ep,sq.w]
  ext m x
  apply Multi.ext_layout
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app eq m) x
    exact fun j => congrFun e j
  intro j
  change (p.app m (i.app m x)).layout j = (a.app m x).layout j
  rw [hp]
  have u := es _ (corner (X := A) x j)
    (NatTrans.naturality_apply i (SimplexCategory.const ⦋0⦌ m.unop j).op x)
  have e := NatTrans.naturality_apply a (SimplexCategory.const ⦋0⦌ m.unop j).op x
  exact u.trans (congrArg (fun v : Vertex (space K n) => v.layout 0) e)

lemma quasi (K : SSet.{u}) (h : K.Quasicategory) (n : ℕ) : (space K n).Quasicategory := by
  have hq := TestEdge.powerQuasi (tupleCategory_conditional K h) n
  constructor
  intro m i H hi hl
  obtain ⟨y,hy⟩ := SSet.Quasicategory.hornFilling hi hl (H ≫ forget K n)
  have : HasLiftingProperty Λ[m+2,i].ι (forget K n) := forget_trivial K n _ (by infer_instance)
  let sq : CommSq H Λ[m+2,i].ι (forget K n) y := ⟨hy⟩
  exact ⟨sq.lift,sq.fac_left.symm⟩

def drop (K : SSet.{u}) : space K 1 ⟶ tuples K :=
  forget K 1 ≫ TestEdge.coordinate (tuples K) 0

lemma drop_trivial (K : SSet.{u}) : Kan.Trivial (drop K) := by
  intro A B i hi
  refine ⟨fun {a b} sq => ?_⟩
  let d : B ⟶ power (tuples K) 1 :=
    { app := fun m => ↾fun z _ => b.app m z
      naturality := by
        intro x y f
        ext z
        exact funext fun _ => NatTrans.naturality_apply b f z }
  have w : CommSq a i (forget K 1) d := by
    constructor
    ext m z
    funext j
    rw [Subsingleton.elim j 0]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) z
  have : HasLiftingProperty i (forget K 1) := forget_trivial K 1 _ hi
  refine ⟨⟨w.lift,w.fac_left,?_⟩⟩
  rw [drop,← Category.assoc,w.fac_right]
  rfl

def allDrop (K : SSet.{u}) (n : ℕ) : power (space K 1) n ⟶ power (tuples K) n where
  app m := ↾fun x j => (drop K).app m (x j)
  naturality _ _ _ := rfl

lemma allDrop_trivial (K : SSet.{u}) (n : ℕ) : Kan.Trivial (allDrop K n) := by
  intro A B i hi
  have : HasLiftingProperty i (drop K) := drop_trivial K _ hi
  refine ⟨fun {a b} sq => ?_⟩
  have w (j : Fin n) : CommSq (a ≫ TestEdge.coordinate _ j) i (drop K)
      (b ≫ TestEdge.coordinate _ j) :=
    ⟨by rw [← Category.assoc i,← sq.w,Category.assoc,Category.assoc]; rfl⟩
  let d : B ⟶ power (space K 1) n :=
    { app := fun m => ↾fun z j => (w j).lift.app m z
      naturality := by
        intro x y f
        ext z
        exact funext fun j => NatTrans.naturality_apply (w j).lift f z }
  refine ⟨⟨d,?_,?_⟩⟩
  · ext m z
    exact funext fun j => ConcreteCategory.congr_hom (NatTrans.congr_app (w j).fac_left m) z
  · ext m z
    exact funext fun j => ConcreteCategory.congr_hom (NatTrans.congr_app (w j).fac_right m) z

open GeoVolumeTwo.MotMappingCore.Pointwise CartesianMonoidalCategory

def diagram (K : SSet.{u}) (hK : K.Quasicategory) : MonoidalDiagram.{u} where
  app m := ↾fun (x : ComposableArrows PointedArity.{u+1} m.unop.len) =>
    { ob := fun i => ⟨space K (x.obj i).size,quasi K hK _⟩
      act := fun i j _ _ h => snd _ _ ≫ send K
        (x.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2)))
      inv := fun i j _ _ h _ _ y =>
        good_map (send K (x.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2)))) (goodConstant _ y)
      natural := fun _ _ _ _ _ _ _ _ => rfl
      unit := by
        intro i l s h _ y
        have w : send K (x.map (𝟙 i)) = 𝟙 _ := by rw [x.map_id]; exact send_id K _
        exact ConcreteCategory.congr_hom (NatTrans.congr_app w (op l)) y
      comp := by
        intro i j k l s t r h g d _ y
        let f : i ⟶ j := homOfLE (((h.2 0).2.2 (h.2 0).1).2)
        let p : j ⟶ k := homOfLE (((g.2 0).2.2 (g.2 0).1).2)
        have w : send K (x.map (f ≫ p)) = send K (x.map f) ≫ send K (x.map p) := by
          rw [x.map_comp]
          exact send_comp K _ _
        exact ConcreteCategory.congr_hom (NatTrans.congr_app w (op l)) y }
  naturality _ _ _ := rfl

lemma project (K : SSet.{u}) (hK : K.Quasicategory) (n : ℕ) (j : Fin n) :
    (projection (diagram K hK) n j : space K n ⟶ space K 1) =
      send K (inert.{u+1} n j) := by rfl

lemma select (x : Multi K n m) (j : Fin n) :
    (((send K (inert.{u+1} n j)).app (op m) x).row 0) = x.row j := by
  apply Row.ext_tracks
  rw [send_tracks]
  ext z
  simp [gather,inert]

lemma segal_forget (K : SSet.{u}) (hK : K.Quasicategory) (n : ℕ) :
    segalMap (diagram K hK) n ≫ allDrop K n = forget K n := by
  ext a x
  funext j
  exact congrArg Row.data (select (m := a.unop) (K := K) x j)

def interval (x : Tuple K m) (offset : ℕ) : Row K m :=
  ⟨x,fun _ a => offset + a.val,fun _ _ _ e => Nat.add_lt_add_left e offset⟩

def single (x : Tuple K m) : Multi K 1 m :=
  ⟨fun _ => interval x 0,fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩

def embed (K : SSet.{u}) : tuples K ⟶ space K 1 where
  app _ := ↾single
  naturality _ _ _ := rfl

lemma embed_drop (K : SSet.{u}) : embed K ≫ drop K = 𝟙 _ := rfl

def pairRow (x y : Tuple K m) : Fin 2 → Row K m
  | 0 => interval x 0
  | 1 => interval y x.len

def pair (x y : Tuple K m) : Multi K 2 m where
  row := pairRow x y
  sep := by
    intro i a b
    fin_cases a <;> fin_cases b <;> intro j k e
    · rfl
    · change 0 + (j : Fin x.len).val = x.len + (k : Fin y.len).val at e
      have h : j.val < x.len := j.isLt
      omega
    · change x.len + (j : Fin y.len).val = 0 + (k : Fin x.len).val at e
      have h : k.val < x.len := k.isLt
      omega
    · rfl

def binary (K : SSet.{u}) : tuples K ⊗ tuples K ⟶ space K 2 where
  app _ := ↾fun z => pair z.1 z.2
  naturality := by
    intro a b f
    ext x
    apply Multi.ext
    intro j
    fin_cases j <;> rfl

lemma append_tracks (x y : Tuple K m) :
    (interval (x.append y) 0).tracks =
      (interval x 0).tracks ∪ (interval y x.len).tracks := by
  have left (a : Fin x.len) :
      (interval (x.append y) 0).strand 0 (Fin.castAdd y.len a) =
        (interval x 0).strand 0 a := by
    apply Prod.ext
    · funext i
      change 0 + (block (x.move 0 i) (y.move 0 i) (Fin.castAdd y.len a)).val =
        0 + (x.move 0 i a).val
      simp [block]
    change Sum.elim (x.entry 0) (y.entry 0) (finSumFinEquiv.symm (Fin.castAdd y.len a)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  have right (a : Fin y.len) :
      (interval (x.append y) 0).strand 0 (Fin.natAdd x.len a) =
        (interval y x.len).strand 0 a := by
    apply Prod.ext
    · funext i
      change 0 + (block (x.move 0 i) (y.move 0 i) (Fin.natAdd x.len a)).val =
        x.len + (y.move 0 i a).val
      simp [block]
    change Sum.elim (x.entry 0) (y.entry 0) (finSumFinEquiv.symm (Fin.natAdd x.len a)) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := x.len) (n := y.len)).surjective i
    cases a with
    | inl j => exact Or.inl ⟨j,(left j).symm⟩
    | inr j => exact Or.inr ⟨j,(right j).symm⟩
  · rintro (⟨a,rfl⟩|⟨a,rfl⟩)
    · exact ⟨_,left a⟩
    · exact ⟨_,right a⟩

lemma fold_pair (x y : Tuple K m) :
    (send K (fun _ : Fin 2 => some (0 : Fin 1))).app (op m) (pair x y) =
      single (x.append y) := by
  apply Multi.ext
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [send_tracks]
  change _ = (interval (x.append y) 0).tracks
  rw [append_tracks]
  ext z
  constructor
  · rintro ⟨a,_,hz⟩
    fin_cases a
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (h|h)
    · exact ⟨0,rfl,h⟩
    · exact ⟨1,rfl,h⟩

lemma binary_fold (K : SSet.{u}) (hK : K.Quasicategory) :
    binary K ≫ fold (diagram K hK) = append K ≫ embed K := by
  ext a x
  exact fold_pair (K := K) (m := a.unop) x.1 x.2

lemma binary_fst (K : SSet.{u}) (hK : K.Quasicategory) :
    (binary K ≫ projection (diagram K hK) 2 0) ≫ drop K = (fst _ _ ≫ embed K) ≫ drop K := by
  ext a x
  exact congrArg Row.data (select (pair (K := K) (m := a.unop) x.1 x.2) 0)

lemma binary_snd (K : SSet.{u}) (hK : K.Quasicategory) :
    (binary K ≫ projection (diagram K hK) 2 1) ≫ drop K = (snd _ _ ≫ embed K) ≫ drop K := by
  ext a x
  have w := congrArg Row.data (select (pair (K := K) (m := a.unop) x.1 x.2) 1)
  exact w

open GeoVolumeTwo.MotYonedaFree CategoryTheory.Limits

lemma compare_trivial {C : SSet.{u}} (f : A ⟶ B) (p : A ⟶ C) (q : B ⟶ C)
    (hp : Kan.Trivial p) (hq : Kan.Trivial q) (e : f ≫ q = p) : CategoricalEquivalence f := by
  have : HasLiftingProperty (initial.to B) p :=
    hp _ (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (initial.to A) (initial.to B) p q := ⟨by simp⟩
  refine ⟨sq.lift,equivalentOver p hp _ _ ?_,equivalentOver q hq _ _ ?_⟩
  · rw [Category.assoc,sq.fac_right,e,Category.id_comp]
  · rw [Category.assoc,e,sq.fac_right,Category.id_comp]

theorem segal (K : SSet.{u}) (hK : K.Quasicategory) (n : ℕ) :
    CategoricalEquivalence (segalMap (diagram K hK) n) :=
  compare_trivial _ (forget K n) (allDrop K n) (forget_trivial K n) (allDrop_trivial K n)
    (segal_forget K hK n)

def symmetric (K : SSet.{u}) (hK : K.Quasicategory) : SymmetricMonoidal.{u} :=
  ⟨diagram K hK,segal K hK⟩

theorem embed_equivalence (K : SSet.{u}) : CategoricalEquivalence (embed K) := by
  refine ⟨drop K,⟨Iso.refl _⟩, equivalentOver (drop K) (drop_trivial K) _ _ ?_⟩
  rw [Category.assoc,embed_drop,Category.comp_id,Category.id_comp]

theorem concatenates (K : SSet.{u}) (hK : K.Quasicategory) :
    Concatenates (diagram K hK) (embed K) := by
  refine ⟨binary K,equivalentOver (drop K) (drop_trivial K) _ _ (binary_fst K hK),
    equivalentOver (drop K) (drop_trivial K) _ _ (binary_snd K hK),?_⟩
  erw [binary_fold K hK]
  exact ⟨Iso.refl _⟩

def generator (K : SSet.{u}) (hK : K.Quasicategory) : Relations.Arrow Categories.{u} :=
  TestEdge.edge (X := ⟨K,hK⟩) (Y := ⟨space K 1,quasi K hK 1⟩) (singleton K ≫ embed K)

lemma catVertex {a b : Vertex Categories.{u}} (e : underlying a = underlying b) : a = b := by
  have h : a.ob = b.ob := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact Subtype.ext e
  cases a with
  | mk o act inv nat unit comp =>
    cases b with
    | mk p act' inv' nat' unit' comp' =>
      change o = p at h
      subst p
      apply CoherentSimplex.ext_act
      · rfl
      apply heq_of_eq
      change act = act'
      funext i j m s hs
      obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
      ext l z
      let f := SSet.stdSimplex.objEquiv z.1
      have k : Admissible i i (s ∘ f.toOrderHom) :=
        ⟨hs.1.comp f.toOrderHom.monotone,fun _ => hs.2 _⟩
      have v := (unit i _ _ k (MotMappingCore.LongHom.singletonFlag k) z.2).trans
        (unit' i _ _ k (MotMappingCore.LongHom.singletonFlag k) z.2).symm
      rw [nat _ _ _ _ hs _ f k,nat' _ _ _ _ hs _ f k] at v
      change (act i i m s hs).app l (SSet.stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) =
        (act' i i m s hs).app l (SSet.stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) at v
      rw [Category.id_comp,show SSet.stdSimplex.objEquiv.{u}.symm f = z.1 from
        SSet.stdSimplex.objEquiv.symm_apply_apply _] at v
      exact v

lemma generator_target (K : SSet.{u}) (hK : K.Quasicategory) :
    Categories.δ 0 (generator K hK) = ev.app _ (Named (diagram K hK)) := by
  refine Eq.trans ?_ (Contraction.evalNamed
    (J := nerve PointedArity.{u+1}) (nerveEquiv.symm ⟨1⟩) (diagram K hK)).symm
  exact catVertex rfl

open GeoVolumeTwo.MotMappingCore.Pointwise.Comparison
open GeoVolumeTwo.Mot.MappingUniversal
open SSet

lemma constEnd {C T : SSet.{u}} (e : Relations.Arrow C) (i : Fin 2) :
    SSet.const (X := T) (Named (yonedaEquiv.symm e)) ≫ evalAt C 1 i =
      SSet.const (C.δ i.rev e) := by
  rw [SSet.const_comp]
  apply congrArg
  refine (Contraction.evalNamed (J := Δ[1]) (stdSimplex.const 1 i _) (yonedaEquiv.symm e)).trans ?_
  have w : stdSimplex.const 1 i (op ⦋0⦌) = stdSimplex.objEquiv.{u}.symm (SimplexCategory.δ i.rev) := by
    apply stdSimplex.ext
    intro j
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    fin_cases i <;> rfl
  rw [w]
  rfl

/-- Restrict maps along an edge after applying a functor. This construction
keeps all parameters of the mapping space and the witnessing 2-simplex. -/
lemma restriction_exists {C D : SSet.{u}} [D.Quasicategory] (q : C ⟶ D) (x y : Vertex C)
    (a : Relations.Arrow D) (t : D.δ 0 a = q.app _ x) :
    ∃ (p : mappingSpace x y ⟶ mappingSpace (D.δ 1 a) (q.app _ y))
      (h : mappingSpace x y ⟶ Mapping Δ[2] D),
      h ≫ edgeRestriction _ 2 = SSet.const (Named (yonedaEquiv.symm a)) ∧
      h ≫ edgeRestriction _ 0 = forgetEndpoints x y ≫ (ihom Δ[1]).map q ∧
      h ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _ := by
  let b := SSet.const (X := mappingSpace x y) (Named (yonedaEquiv.symm a))
  let c := forgetEndpoints x y ≫ act q
  have e := MappingUniversal.mem (𝟙 (mappingSpace x y))
  rw [Category.id_comp] at e
  have bs : b ≫ src D = SSet.const (D.δ 1 a) := constEnd a 0
  have bt : b ≫ tgt D = SSet.const (D.δ 0 a) := constEnd a 1
  have cs : c ≫ src D = SSet.const (q.app _ x) := by
    rw [show c = forgetEndpoints x y ≫ act q from rfl,src,MappingUniversal.ev]
    rw [show evalAt C 1 0 = src C from rfl,e.1,SSet.const_comp]
  have ct : c ≫ tgt D = SSet.const (q.app _ y) := by
    rw [show c = forgetEndpoints x y ≫ act q from rfl,tgt,MappingUniversal.ev]
    rw [show evalAt C 1 1 = tgt C from rfl,e.2,SSet.const_comp]
  obtain ⟨h,l,r⟩ := compose b c (by rw [bt,cs,t])
  obtain ⟨s,u,_⟩ := faceEnds h
  rw [l,bs] at s
  rw [r,ct] at u
  exact ⟨restrictTo _ s u,h,l,r,rfl⟩

abbrev maps (K : SSet.{u}) (hK : K.Quasicategory) (G : SymmetricMonoidal.{u}) :=
  mappingSpace (Named (diagram K hK)) (Named G.val)

abbrev targets (K : SSet.{u}) (hK : K.Quasicategory) (G : SymmetricMonoidal.{u}) :=
  mappingSpace (Categories.δ 1 (generator K hK)) (Monoidal.ev.app _ (Named G.val))

def restriction (pres : SmallCategories.Expected.presentable.{u}) (K : SSet.{u})
    (hK : K.Quasicategory) (G : SymmetricMonoidal.{u}) : maps K hK G ⟶ targets K hK G :=
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  (restriction_exists Monoidal.ev (Named (diagram K hK)) (Named G.val) (generator K hK) (generator_target K hK)
    ).choose

lemma free_of_restriction (pres : SmallCategories.Expected.presentable.{u})
    (weak : ∀ K hK G, Mot.WeakEquivalence (restriction pres K hK G)) :
    Monoidal.Expected.free.{u} := by
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  intro K hK
  refine ⟨symmetric K hK, embed K, embed_equivalence K,concatenates K hK,
    generator K hK,⟨rfl,rfl,rfl⟩,generator_target K hK,?_⟩
  intro G
  obtain ⟨h,w⟩ := (restriction_exists Monoidal.ev (Named (diagram K hK)) (Named G.val)
    (generator K hK) (generator_target K hK)).choose_spec
  exact ⟨restriction pres K hK G,h,weak K hK G,w⟩

end Slots

/-- Colimits of category-valued diagrams, before imposing the inert relations. -/
lemma ambient_joint (pres : SmallCategories.Expected.presentable.{u})
    (J : SSet.{u+1}) (sm : Small.{u} J.N) (f : J ⟶ Ambient.{u}) :
    ∃ c, IsColimit f c ∧
      ∀ k : Vertex (nerve PointedArity.{u+1}), ∃ d,
        Diagram.imageCocone (Diagram.evaluate Categories k) f c d ∧ IsColimit _ d := by
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  obtain ⟨c,hc,w⟩ := MotMappingPointwise.Family.jointOfFamily 0 f (pres.2 J sm)
  refine ⟨c,hc,fun k => ?_⟩
  obtain ⟨d,x,y,h⟩ := w k
  exact ⟨d,⟨x,y⟩,h⟩

lemma ambient_colimits (pres : SmallCategories.Expected.presentable.{u}) :
    HasSmallColimits.{u+1,u} Ambient.{u} := by
  intro J sm f
  obtain ⟨c,hc,_⟩ := ambient_joint pres J sm f
  exact ⟨c,hc⟩

lemma ambient_pointwise (pres : SmallCategories.Expected.presentable.{u})
    (J : SSet.{u+1}) (sm : Small.{u} J.N) (f : J ⟶ Ambient.{u})
    (c : Vertex (cocones f)) : IsColimit f c ↔
      ∀ k : Vertex (nerve PointedArity.{u+1}), ∃ d,
        Diagram.imageCocone (Diagram.evaluate Categories k) f c d ∧ IsColimit _ d := by
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  obtain ⟨x,hx,h⟩ := ambient_joint pres J sm f
  exact MotMappingPointwise.colimitDetection f x hx
    (fun k => (MotMappingPointwise.imageCocone_iff f _ x).mp (h k)) c

lemma evaluation_preserves (pres : SmallCategories.Expected.presentable.{u})
    (k : Vertex (nerve PointedArity.{u+1})) :
    Relations.Preserves.{u+1,u} (Diagram.evaluate Categories.{u} k) :=
  fun J sm f c h => (ambient_pointwise pres J sm f c).mp h k

/-! ## Size bounds, presentability and reflection -/

namespace Size
open GeoVolumeTwo.MotYonedaFree.Transport SSet

/-- A set of categories is enough to bound all coherence data in every
dimension, since all the actions between a fixed pair are small. -/
def Bounded (G : Set (Vertex Categories.{u})) (m : SimplexCategoryᵒᵖ) :=
  {x : Categories.{u}.obj m // ∀ i : Index m.unop, Slots.corner (X := Categories) x i ∈ G}

abbrev Codes {m : SimplexCategory} (o : Index m → InfinityCategory.{u}) :=
  ∀ (i j : Index m) (l : SimplexCategory) (s : Mot.Flag m l),
    Admissible i j s → Family l (o i).val (o j).val

lemma bounded_small (G : Set (Vertex Categories.{u})) (hG : Small.{u} G)
    (m : SimplexCategoryᵒᵖ) : Small.{u} (Bounded G m) := by
  let obj (o : Index m.unop → G) (i : Index m.unop) := (o i).val.ob 0
  let tags (x : Bounded G m) (i : Index m.unop) : G :=
    ⟨Slots.corner (X := Categories) x.val i,x.property i⟩
  let code : Bounded G m → Σ o : Index m.unop → G, Codes (m := m.unop) (obj o) :=
    fun x => ⟨tags x,x.val.act⟩
  apply small_of_injective (f := code)
  intro x y e
  apply Subtype.ext
  apply CoherentSimplex.ext_act
  · exact congrArg obj (congrArg Sigma.fst e)
  exact (Sigma.mk.inj e).2

lemma diagrams_small {J : SSet.{u+1}} (h : FunctorToTypes.Small.{u} J)
    (G : Set (Vertex Categories.{u})) (hG : Small.{u} G) :
    Small.{u} {f : J ⟶ Categories.{u} // ∀ j : Vertex J, f.app _ j ∈ G} := by
  have sm := bounded_small G hG
  let code : {f : J ⟶ Categories.{u} // ∀ j : Vertex J, f.app _ j ∈ G} →
      ∀ m, J.obj m → Bounded G m := fun f m x => ⟨f.val.app _ x,by
        intro i
        unfold Slots.corner
        rw [← NatTrans.naturality_apply]
        exact f.property _⟩
  apply small_of_injective (f := code)
  intro f g e
  apply Subtype.ext
  ext m x
  exact congrArg Subtype.val (congrFun (congrFun e m) x)

lemma tensor_small {A B : SSet.{u+1}} (ha : FunctorToTypes.Small.{u} A)
    (hb : FunctorToTypes.Small.{u} B) : FunctorToTypes.Small.{u} (A ⊗ B) := by
  intro m
  change Small.{u} (A.obj m × B.obj m)
  have := ha m
  have := hb m
  infer_instance

lemma simplex_small (l : SimplexCategory) :
    FunctorToTypes.Small.{u} (stdSimplex.{u+1}.obj l) :=
  fun _ => small_of_injective stdSimplex.objEquiv.injective

lemma mapping_small {J : SSet.{u+1}} (h : Small.{u} J.N) (x y : Vertex (Mapping J Categories.{u})) :
    FunctorToTypes.Small.{u} (mappingSpace x y) := by
  have s := MotMappingExistence.smallLevels h
  have : Small.{u} (Vertex J) := s _
  obtain ⟨F,rfl⟩ : ∃ F, Named F = x := ⟨_,namedUnname x⟩
  obtain ⟨G,rfl⟩ : ∃ G, Named G = y := ⟨_,namedUnname y⟩
  let U := Set.range (F.app (op ⦋0⦌)) ∪ Set.range (G.app (op ⦋0⦌))
  have hu : Small.{u} U := by unfold U; infer_instance
  intro m
  let T := stdSimplex.{u+1}.obj m.unop
  let D := J ⊗ (Δ[1] ⊗ T)
  have hs : FunctorToTypes.Small.{u} D :=
    tensor_small s (tensor_small (simplex_small ⦋1⦌) (simplex_small m.unop))
  have hit (p : MappingCore.Prism T F G) (v : Vertex D) : p.val.app _ v ∈ U := by
    obtain ⟨a,b,c⟩ := v
    obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    fin_cases i
    · have eq := ConcreteCategory.congr_hom (NatTrans.congr_app p.property.1 (op ⦋0⦌))
        (show Vertex (J ⊗ T) from (a,c))
      exact Or.inl ⟨a,eq.symm⟩
    · have eq := ConcreteCategory.congr_hom (NatTrans.congr_app p.property.2 (op ⦋0⦌))
        (show Vertex (J ⊗ T) from (a,c))
      exact Or.inr ⟨a,eq.symm⟩
  have := diagrams_small hs U hu
  let enc : MappingCore.Prism T F G → {p : D ⟶ Categories.{u} // ∀ v : Vertex D, p.app _ v ∈ U} :=
    fun p => ⟨p.val,hit p⟩
  have hi : Function.Injective enc := by
    intro a b h
    have eq := congrArg Subtype.val h
    exact Subtype.ext eq
  obtain ⟨w,_⟩ := MotMappingCore.diagramMaps F G
  exact small_of_injective (hi.comp (SSet.yonedaEquiv.symm.trans (w T)).injective)

lemma ambient_small (x y : Vertex Ambient.{u}) : SmallMapping.{u+1,u} x y := by
  have s := mapping_small aritySmall x y
  constructor
  · have : Small.{u} (Vertex (mappingSpace x y)) := s _
    exact small_of_surjective π₀.mk_surjective
  intro n p
  have : Small.{u} (Δ[n+1] ⟶ mappingSpace x y) := by
    have := s (op ⦋n+1⦌)
    exact small_of_injective SSet.yonedaEquiv.injective
  have : Small.{u} (sphereRep (n+1) p) := by unfold sphereRep; infer_instance
  unfold homotopyGroup
  exact small_of_surjective Quot.mk_surjective

end Size

theorem ambient_conditional (pres : SmallCategories.Expected.presentable.{u})
    (gen : DiagramGenerators.Expected.generators.{u}) : Monoidal.Expected.ambient.{u} := by
  obtain ⟨κ, reg, G, sm, compact, generate⟩ := gen
  exact ⟨⟨κ, ambientQuasi pres, reg, fun J s _ => ambient_colimits pres J s,
    G, sm, fun x _ y _ => Size.ambient_small x y, compact, generate⟩, ambient_colimits pres⟩

theorem comparisons_conditional (tests : InertMappingTests.Expected.comparisons.{u}) :
    Monoidal.Expected.comparisons.{u} :=
  tests

theorem reflection_conditional (pres : SmallCategories.Expected.presentable.{u})
    (gen : DiagramGenerators.Expected.generators.{u})
    (tests : InertMappingTests.Expected.comparisons.{u})
    (det : SmallCategories.Expected.detection.{u}) : Monoidal.Expected.reflection.{u} :=
  reflectOfComparisons det MotRelations.reflection.{u+1,u}
    (ambient_conditional pres gen) (comparisons_conditional tests)

end GeoVolumeTwo.MotMonoidal

end

/-!
## Mapping out of a pointwise left Kan extension

We extend cocones over simplices relative to a prescribed boundary.
The extension property makes the pointwise universal cocone initial
in the category of cocones over the entire comma diagram. The comma
contraction then identifies its universal map with restriction.
-/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
universe u v

namespace GeoVolumeTwo.MotMonoidal.Left
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore GeoVolumeTwo.MotMappingPointwise
open GeoVolumeTwo.MotYonedaFree GeoVolumeTwo.MotYonedaFree.Coherence
open Border MappingUniversal Pointwise Pointwise.Comparison SSet Diagram Transport
open Coherence.Patch
variable {A B K E : SSet.{u}} {i : A ⟶ B}

/-- Only the initial parameter values of the cells being attached have
to be colimit cones. The entire parameter boundary is held fixed. -/
structure Region (i : A ⟶ B) (b : A ⊗ K ⟶ E) (S : K.Subcomplex) where
  part : B.Subcomplex
  chart : Patch i (fst B K) (input B b) (part.unionProd S)

namespace Region
variable {b : A ⊗ K ⟶ E} {S : K.Subcomplex}

instance : Preorder (Region i b S) where
  le x y := x.part ≤ y.part ∧ x.chart.Extends y.chart
  le_refl _ := ⟨le_rfl,le_rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1,h.2.le.trans g.2.le,
    fun y hy => (g.2.obj y _).trans (h.2.obj y hy),
    fun y hy z e => (g.2.line y _ z e).trans (h.2.line y hy z e)⟩

lemma upper (c : Set (Region i b S)) (chain : IsChain (· ≤ ·) c)
    (p : Region i b S) (h : p ∈ c) : ∃ d, ∀ x ∈ c, x ≤ d := by
  classical
  let U := ⨆ x : c, x.val.part
  let W := U.unionProd S
  have sub (x : c) : x.val.part.unionProd S ≤ W := by
    intro n y hy
    exact (Subcomplex.mem_unionProd_iff _ _ _).mpr
      (((Subcomplex.mem_unionProd_iff _ _ _).mp hy).imp_right
        (fun k => (show x.val.part ≤ U from le_iSup (fun z : c => z.val.part) x) n k))
  have mem {m} (y : (B ⊗ K : SSet).obj m) (hy : y ∈ W.obj m) :
      ∃ x : c, y ∈ (x.val.part.unionProd S).obj m := by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).mp hy with k | k
    · exact ⟨⟨p,h⟩,(Subcomplex.mem_unionProd_iff _ _ _).mpr (.inl k)⟩
    · simp only [U,Subfunctor.iSup_obj,Set.mem_iUnion] at k
      obtain ⟨x,hx⟩ := k
      exact ⟨x,(Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr hx)⟩
  let apex {m} (y : (B ⊗ K : SSet).obj m) (hy : y ∈ W.obj m) :=
    (mem y hy).choose.val.chart.apex y (mem y hy).choose_spec
  let leg {m} (y : (B ⊗ K : SSet).obj m) (hy : y ∈ W.obj m)
      (z : (Coherence.Comma i).obj m) (e : (over i).app m z = y.1) :=
    (mem y hy).choose.val.chart.leg y (mem y hy).choose_spec z e
  have agree (x : c) {m} (y : (B ⊗ K : SSet).obj m)
      (hy : y ∈ (x.val.part.unionProd S).obj m) :
      apex y (sub x m hy) = x.val.chart.apex y hy ∧
      ∀ z e, leg y (sub x m hy) z e = x.val.chart.leg y hy z e := by
    let r := mem y (sub x m hy)
    rcases chain.total x.property r.choose.property with h | h
    · exact ⟨h.2.obj y hy,h.2.line y hy⟩
    · exact ⟨(h.2.obj y r.choose_spec).symm,fun z e => (h.2.line y r.choose_spec z e).symm⟩
  refine ⟨⟨U,⟨apex,leg,?_,?_,?_,?_⟩⟩,?_⟩
  · intro m l g y hy
    obtain ⟨x,hx⟩ := mem y hy
    exact (congrArg (E.map g) (agree x y hx).1).trans ((x.val.chart.an g y hx).trans
      (agree x _ ((x.val.part.unionProd S).map g hx)).1.symm)
  · intro m l g y hy z e
    obtain ⟨x,hx⟩ := mem y hy
    exact (congrArg ((Arr E).map g) ((agree x y hx).2 z e)).trans
      ((x.val.chart.ln g y hx z e).trans ((agree x _ ((x.val.part.unionProd S).map g hx)).2 _ _).symm)
  · intro m y hy z e
    exact (mem y hy).choose.val.chart.left y _ z e
  · intro m y hy z e
    exact (mem y hy).choose.val.chart.right y _ z e
  · intro x hx
    exact ⟨le_iSup (fun z : c => z.val.part) ⟨x,hx⟩,sub ⟨x,hx⟩,
      fun y hy => (agree ⟨x,hx⟩ y hy).1,fun y hy => (agree ⟨x,hx⟩ y hy).2⟩

/-- The restriction to the complement of the old region of a nondegenerate
simplex is injective, even when some of its faces are identified. -/
lemma product_inj {n : ℕ} (x : B.nonDegenerate n) {m}
    (z w : (domain K n).obj m) (hz : z ∉ (rim n S).obj m)
    (eq : (SSet.yonedaEquiv.symm x.val ▷ K).app m z =
      (SSet.yonedaEquiv.symm x.val ▷ K).app m w) : z = w := by
  have hz' : ¬ z.1 ∈ (∂Δ[n]).obj m :=
    fun h => hz ((Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr h))
  have e : (SSet.yonedaEquiv.symm x.val).app m z.1 = (SSet.yonedaEquiv.symm x.val).app m w.1 :=
    congrArg Prod.fst eq
  refine Prod.ext (stdSimplex.objEquiv.injective ?_) (congrArg (fun a => a.2) eq)
  have : Epi (stdSimplex.objEquiv z.1) := SimplexCategory.epi_iff_surjective.mpr (not_not.mp hz')
  exact B.unique_nonDegenerate_map _ _ x rfl _ x e

lemma enlarge [B.Quasicategory] [E.Quasicategory] (hs : ∀ x : Vertex B, Small.{v} (elements i x).N)
    (he : HasSmallColimits.{u,v} E) (P : Vertex K → Prop) (st : Start S P)
    (p : Region i b S)
    (good : ∀ y : Vertex (B ⊗ K), ∀ h, P y.2 → p.chart.UniversalAt y h)
    (short : ¬ ⊤ ≤ p.part) :
    ∃ q, p ≤ q ∧ ¬ q ≤ p := by
  obtain ⟨n,x,hx⟩ := Stage.missing p.part short
  let α := SSet.yonedaEquiv.symm x.val
  let r := α ▷ K
  have lens {m} (z : (domain K n).obj m) :
      z ∈ ((p.part.unionProd S).preimage r).obj m ↔ z ∈ (rim n S).obj m := by
    change r.app _ z ∈ (p.part.unionProd S).obj m ↔ _
    erw [Subcomplex.mem_unionProd_iff,rim,Subcomplex.mem_unionProd_iff,← hx]
    rfl
  have l : rim n S ≤ (p.part.unionProd S).preimage r := fun _ z => (lens z).mpr
  obtain ⟨a,e⟩ := Patch.simplex hs he n α b S P st (p.chart.pull r l)
    (fun k hk w => pullUniv p.chart r l _ hk (good _ _ w))
  let U := p.part ⊔ Subcomplex.range α
  have old : p.part.unionProd S ≤ U.unionProd S := by
    intro m y hy
    exact (Subcomplex.mem_unionProd_iff _ _ y).mpr
      (((Subcomplex.mem_unionProd_iff _ _ y).mp hy).imp_right Or.inl)
  have reach {m} (z : (domain K n).obj m) : r.app _ z ∈ (U.unionProd S).obj m :=
    (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr (.inr ⟨z.1,rfl⟩))
  have cover {m} (y : (B ⊗ K : SSet).obj m) (h : y ∈ (U.unionProd S).obj m)
      (miss : y ∉ (p.part.unionProd S).obj m) : ∃ z, r.app m z = y := by
    have o := mt (Subcomplex.mem_unionProd_iff p.part S y).mpr miss
    obtain ⟨z,hz⟩ := (((Subcomplex.mem_unionProd_iff _ _ _).mp h).resolve_left
      (fun k => o (.inl k)) : y.1 ∈ p.part.obj m ∨ y.1 ∈ (Subcomplex.range α).obj m).resolve_left
        (fun k => o (.inr k))
    exact ⟨(z,y.2),Prod.ext hz rfl⟩
  obtain ⟨d,t,_⟩ := Patch.attach p.chart r l (fun _ z => (lens z).mp)
    (product_inj x) old reach cover a e
  refine ⟨⟨U,d⟩,⟨le_sup_left,t⟩,fun h => ?_⟩
  have all : Subcomplex.range α ≤ p.part := le_sup_right.trans h.1
  have y := all (op ⦋n⦌) (show α.app _ (SSet.yonedaEquiv (𝟙 Δ[n])) ∈ (Subcomplex.range α).obj _
    from ⟨_,rfl⟩)
  change SSet.yonedaEquiv (𝟙 Δ[n]) ∈ (p.part.preimage α).obj _ at y
  rw [show p.part.preimage α = ∂Δ[n] from hx] at y
  exact y Function.surjective_id

end Region

/-- Extend relative to the given parameter boundary without constraining the
other endpoint of the extension to be a colimit. -/
lemma extend [B.Quasicategory] [E.Quasicategory]
    (hs : ∀ x : Vertex B, Small.{v} (elements i x).N) (he : HasSmallColimits.{u,v} E)
    {b : A ⊗ K ⟶ E} {S : K.Subcomplex} (P : Vertex K → Prop) (st : Start S P)
    (hP : ∀ t, P t → t ∈ S.obj _)
    (w : Patch i (fst B K) (input B b) (param B S))
    (initial : ∀ y : Vertex (B ⊗ K), ∀ h, P y.2 → w.UniversalAt y h) : w.Solves := by
  let V := (⊥ : B.Subcomplex).unionProd S
  have eq : V = param B S := by
    ext m y
    unfold V
    erw [Subcomplex.mem_unionProd_iff]
    exact or_iff_left (fun h => h)
  let start : Region i b S := ⟨⊥,show Patch i (fst B K) (input B b) V from eq.symm ▸ w⟩
  have h₀ : w.Extends start.chart := by
    have aux (U : (B ⊗ K : SSet).Subcomplex) (e : U = param B S) :
        w.Extends (show Patch i (fst B K) (input B b) U from e.symm ▸ w) := by
      subst U
      exact ⟨le_rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
    exact aux V eq
  obtain ⟨s,h,top⟩ := zorn_le_nonempty_Ici₀ start (fun c _ => Region.upper c) start le_rfl
  have hw : w.Extends s.chart := ⟨h₀.le.trans h.2.le,
    fun y hy => (h.2.obj y _).trans (h₀.obj y hy),
    fun y hy z e => (h.2.line y _ z e).trans (h₀.line y hy z e)⟩
  have covers : ⊤ ≤ s.part := by
    by_contra hn
    obtain ⟨r,f,g⟩ := Region.enlarge hs he P st s
      (fun y _ hy => hw.univ (initial y (hP _ hy) hy)) hn
    exact g (top f)
  have full : s.part.unionProd S = ⊤ := top_unique fun m y _ =>
    (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr (covers m (Set.mem_univ y.1)))
  rw [Patch.Solves,← full]
  exact ⟨_,hw⟩

abbrev Cone (i : A ⟶ B) (b : A ⟶ E) :=
  paths (SSet.const (Named (root i ≫ b))) ((pre (over i)).app E)

variable {b : A ⟶ E}

abbrev ap (w : K ⟶ Cone i b) := uncurry (w ≫ MappingUniversal.base _ _)
abbrev legs (w : K ⟶ Cone i b) := Border.swap (w ≫ MappingUniversal.leg _ _)

lemma unconst {X : SSet.{u}} (f : X ⟶ E) :
    uncurry (SSet.const (X := K) (Named f)) = fst X K ≫ f := by
  rw [constName,uncurry_natural_left,name,uncurry_curry]
  rfl

lemma left (w : K ⟶ Cone i b) : legs w ≫ src E = fst _ _ ≫ root i ≫ b := by
  unfold legs
  rw [src,swapEnd,show (_ ≫ MappingUniversal.leg _ _) ≫ evalAt _ 1 0 = _ from (endsOf w).1,
    comp_const,unconst]

lemma right (w : K ⟶ Cone i b) : legs w ≫ tgt E = (over i ▷ K) ≫ ap w := by
  unfold legs
  rw [tgt,swapEnd,show (_ ≫ MappingUniversal.leg _ _) ≫ evalAt _ 1 1 = _ from (endsOf w).2,
    uncurry_pre_app]

lemma ofData (a : B ⊗ K ⟶ E) (L : Coherence.Comma i ⊗ K ⟶ Arr E)
    (l : L ≫ src E = fst _ _ ≫ root i ≫ b) (r : L ≫ tgt E = (over i ▷ K) ≫ a) :
    ∃ w : K ⟶ Cone i b, ap w = a ∧ legs w = L := by
  obtain ⟨m,hm⟩ := swapSurj L
  refine ⟨pack (curry a) m ?_ ?_,uncurry_curry _,hm⟩
  · apply uncurry_injective
    rw [src,← swapEnd,hm,l,comp_const,unconst]
  · apply uncurry_injective
    rw [tgt,← swapEnd,hm,r,uncurry_pre_app,uncurry_curry]

def rawChart {S : K.Subcomplex} (a : B ⊗ (S : SSet) ⟶ E)
    (L : Coherence.Comma i ⊗ (S : SSet) ⟶ Arr E)
    (hl : L ≫ src E = fst _ _ ≫ root i ≫ b)
    (hr : L ≫ tgt E = (over i ▷ (S : SSet)) ≫ a) :
    Patch i (fst B K) (input B (fst A K ≫ b)) (param B S) where
  apex y hy := a.app _ (y.1,⟨y.2,hy⟩)
  leg y hy z _ := L.app _ (z,⟨y.2,hy⟩)
  an := by
    intro n l f y hy
    exact (NatTrans.naturality_apply a f ((y.1,⟨y.2,hy⟩) : (B ⊗ (S : SSet) : SSet).obj n)).symm
  ln := by
    intro n l f y hy z e
    exact (NatTrans.naturality_apply L f
      ((z,⟨y.2,hy⟩) : (Coherence.Comma i ⊗ (S : SSet) : SSet).obj n)).symm
  left := by intro n y hy z e; exact evalEq hl (z,⟨y.2,hy⟩)
  right := by
    intro n y hy z e
    exact (evalEq hr (z,⟨y.2,hy⟩)).trans
      (congrArg (fun u => a.app n (u,⟨y.2,hy⟩)) e)

def chart {S : K.Subcomplex} (w : (S : SSet) ⟶ Cone i b) :=
  rawChart (S := S) (ap w) (legs w) (left w) (right w)

lemma ap_pre {U : SSet.{u}} (z : K ⟶ Cone i b) (r : U ⟶ K) :
    ap (r ≫ z) = (B ◁ r) ≫ ap z := by
  unfold ap
  rw [Category.assoc r,uncurry_natural_left]

lemma legs_pre {U : SSet.{u}} (z : K ⟶ Cone i b) (r : U ⟶ K) :
    legs (r ≫ z) = (Coherence.Comma i ◁ r) ≫ legs z := by
  unfold legs
  rw [Category.assoc r,swapLeft]

lemma solve {S : K.Subcomplex} (w : (S : SSet) ⟶ Cone i b) (sol : (chart w).Solves) :
    ∃ z : K ⟶ Cone i b, S.ι ≫ z = w := by
  obtain ⟨q,h⟩ := sol
  have l : q.lines ≫ src E = fst _ _ ≫ root i ≫ b := by
    ext n y
    exact q.left ((over i).app n y.1,y.2) trivial y.1 rfl
  have r : q.lines ≫ tgt E = (over i ▷ K) ≫ q.result := by
    ext n y
    exact q.right ((over i).app n y.1,y.2) trivial y.1 rfl
  obtain ⟨z,e,t⟩ := ofData _ _ l r
  refine ⟨z,over_ext ?_ ?_⟩
  · apply uncurry_injective
    change ap (S.ι ≫ z) = ap w
    rw [ap_pre,e]
    ext n y
    exact h.obj (y.1,y.2.val) y.2.property
  · apply swapInj
    change legs (S.ι ≫ z) = legs w
    rw [legs_pre,t]
    ext n y
    exact h.line ((over i).app n y.1,y.2.val) y.2.property y.1 rfl

def Universal (c : Vertex (Cone i b)) : Prop :=
  ∀ (x : Vertex B) (k : elements i x ⟶ Coherence.Comma i),
    k ≫ over i = SSet.const x → k ≫ root i = objects i x → k ≫ Frame.line = arrows i x →
    ConeAt (objects i x ≫ b) ((unname c.val.1).app _ x) (k ≫ Family.turn (unname c.val.2))

lemma universalAt {S : K.Subcomplex} (w : (S : SSet) ⟶ Cone i b) (y : Vertex (B ⊗ K))
    (hy : y ∈ (param B S).obj _) (h : Universal (w.app _ ⟨y.2,hy⟩)) :
    (chart w).UniversalAt y hy := by
  rcases y with ⟨x,t⟩
  intro u k l r d e
  change x = u at e; subst u
  let z : Vertex (S : SSet) := ⟨t,hy⟩
  have eq : unname (w.app _ z).val.1 = atParam B z ≫ ap w := by
    have e := paramUnname (ap w) z
    unfold ap at e
    rw [curry_uncurry] at e
    exact e
  have hL : Family.turn (unname (w.app _ z).val.2) = atParam (Coherence.Comma i) z ≫ legs w :=
    (paramSwap (w ≫ MappingUniversal.leg _ _) z).symm
  have v := h x k l r d
  change ConeAt _ ((unname (w.app _ z).val.1).app _ x) (k ≫ Family.turn (unname (w.app _ z).val.2)) at v
  rw [eq,hL,paramZero] at v
  refine ⟨_,v,?_⟩
  intro n j a ha hu f
  subst a
  rfl

/-- In a boundary lifting test for arrows out of c, each missing simplex
starts at c. This permits a relative extension at time zero. -/
lemma initial_criterion {C : SSet.{u}} (c : Vertex C)
    (f : ∀ (n : ℕ) (w : (rim 1 (∂Δ[n]) : SSet) ⟶ C),
      (∀ y : Vertex (rim 1 (∂Δ[n]) : SSet), y.val.1 = time 0 _ → w.app _ y = c) →
      ∃ z : (Δ[1] ⊗ Δ[n]) ⟶ C, (rim 1 (∂Δ[n])).ι ≫ z = w) :
    ∀ d, Contractible (mappingSpace c d) := by
  intro d n a
  let u := a ≫ forgetEndpoints _ _
  let v := pairEnds (SSet.const (X := Δ[n]) c) (SSet.const d)
  have h : (∂Δ[1].ι ▷ (∂Δ[n] : SSet)) ≫ uncurry u =
      ((∂Δ[1] : SSet) ◁ ∂Δ[n].ι) ≫ uncurry v := by
    rw [← uncurry_pre_app,← uncurry_natural_left,show u ≫ _ = _ from
      (pairIff _ _ u).mpr (MappingUniversal.mem a)]
    unfold v
    rw [pairPre,comp_const,comp_const]
  let Z := Subcomplex.unionProd.isPushout ∂Δ[1] ∂Δ[n]
  let w := Z.desc _ _ h
  have l : Subcomplex.unionProd.ι₁ ∂Δ[1] ∂Δ[n] ≫ w = uncurry u := Z.inl_desc _ _ _
  have r : Subcomplex.unionProd.ι₂ ∂Δ[1] ∂Δ[n] ≫ w = uncurry v := Z.inr_desc _ _ _
  obtain ⟨z,hz⟩ := f n w (by
    rintro ⟨⟨t,y⟩,hy⟩ ht
    change t = _ at ht
    subst t
    have ht' : time.{u} 0 (op ⦋0⦌) ∈ (∂Δ[1]).obj _ := (timeBd _).mpr (.inr rfl)
    have k := evalEq r (⟨_,ht'⟩,y)
    have m : (uncurry v).app _ (⟨_,ht'⟩,y) = (SSet.const (X := Δ[n]) c).app _ y := by
      unfold v pairEnds
      rw [uncurry_curry]
      rfl
    exact k.trans (m.trans (constVertex c y)))
  have side : curry z ≫ (pre ∂Δ[1].ι).app C = v := by
    apply uncurry_injective
    rw [uncurry_pre_app,uncurry_curry,← Subcomplex.unionProd.ι₂_ι,Category.assoc,hz,r]
  obtain ⟨s,t⟩ := (pairIff _ _ _).mp side
  refine ⟨restrictTo (curry z) s t,mapExt ?_⟩
  rw [Category.assoc]
  change ∂Δ[n].ι ≫ curry z = u
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry,← Subcomplex.unionProd.ι₁_ι,Category.assoc,hz,l]

theorem initial [B.Quasicategory] [E.Quasicategory]
    (hs : ∀ x : Vertex B, Small.{v} (elements i x).N) (he : HasSmallColimits.{u,v} E)
    (c : Vertex (Cone i b)) (hc : Universal c) :
    ∀ d, Contractible (mappingSpace c d) := by
  apply initial_criterion
  intro n w hw
  apply solve w
  have hP : Start (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) (fun _ => True) :=
    fun _ _ _ => trivial
  apply extend hs he _ (nextStart hP)
  · intro t ht
    exact (Subcomplex.mem_unionProd_iff _ _ _).mpr (.inr ((timeBd _).mpr (.inr ht.1)))
  · intro y h hy
    apply universalAt
    rw [hw _ hy.1]
    exact hc

theorem comparison [B.Quasicategory] [E.Quasicategory]
    (hs : ∀ x : Vertex B, Small.{v} (elements i x).N) (he : HasSmallColimits.{u,v} E)
    (b : A ⟶ E) (p : B ⟶ E) (H : Coherence.Comma i ⟶ Arr E)
    (s : H ≫ src E = root i ≫ b) (t : H ≫ tgt E = over i ≫ p)
    (hf : ∀ (x : Vertex B) (k : elements i x ⟶ Coherence.Comma i),
      k ≫ over i = SSet.const x → k ≫ root i = objects i x → k ≫ Frame.line = arrows i x →
      ConeAt (objects i x ≫ b) (p.app _ x) (k ≫ H)) (y : Vertex (Mapping B E)) :
    ∃ (e : mappingSpace (Named p) y ⟶
       mappingSpace (Named (root i ≫ b)) (((pre (over i)).app E).app _ y))
      (d : mappingSpace (Named p) y ⟶ Tri (Mapping (Coherence.Comma i) E)),
      WeakEquivalence e ∧ d ≫ edgeRestriction _ 2 = SSet.const (Named (Family.turn H)) ∧
      d ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act ((pre (over i)).app E) ∧
      d ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _ := by
  let c : Vertex (Cone i b) := ⟨(Named p,Named (Family.turn H)),by
    apply Prod.ext
    · change (SSet.const (X := Mapping B E) (Named (root i ≫ b))).app _ (Named p) =
        (evalAt _ 1 0).app _ (Named (Family.turn H))
      rw [constVertex,turnEndpoint,show H ≫ evalAt E 1 0 = _ from s]
    · change ((pre (over i)).app E).app _ (Named p) =
        (evalAt _ 1 1).app _ (Named (Family.turn H))
      rw [namedPre,turnEndpoint,show H ≫ evalAt E 1 1 = _ from t]⟩
  have u : Universal c := by
    intro x k l r d
    change ConeAt _ ((unname (Named p)).app _ x) (k ≫ Family.turn (unname (Named (Family.turn H))))
    rw [unnameNamed,unnameNamed,turnTwice]
    exact hf x k l r d
  have : (Mapping B E).Quasicategory := GeoVolumeTwo.MotMappingCore.exponentials.2 _ _
  have : (Mapping (Coherence.Comma i) E).Quasicategory := GeoVolumeTwo.MotMappingCore.exponentials.2 _ _
  have h := MappingUniversal.col (Named (root i ≫ b)) ((pre (over i)).app E) y c (initial hs he c u)
  unfold MappingUniversal.inc fiberAt at h
  rw [constVertex] at h
  exact h

end GeoVolumeTwo.MotMonoidal.Left

end

noncomputable section
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Comma
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.MotMappingPointwise Family MappingUniversal Pointwise Pointwise.Comparison
open GeoVolumeTwo.MotMappingCopowers hiding turn
open MonoidalClosed Diagram
open GeoVolumeTwo.MotMappingPointwise.Border
set_option maxHeartbeats 250000

variable {A C J : SSet.{u}}

/-- A contraction starting at the section gives an equivalence on maps
out of fixed objects. Its inverse extends an arrow by the section and
then composes with the component of the contraction at the target. -/
lemma restrict_weak [A.Quasicategory] [C.Quasicategory] {r : C ⟶ A} {g : A ⟶ C}
    (H : C ⟶ Arr C) (s : H ≫ src C = r ≫ g) (t : H ≫ tgt C = 𝟙 _)
    (rg : g ≫ r = 𝟙 A)
    (x y : Vertex C) (hx : g.app (op ⦋0⦌) (r.app (op ⦋0⦌) x) = x)
    (v : H.app (op ⦋0⦌) x = frozen Δ[1] x)
    (u : (act r).app (op ⦋0⦌) (H.app (op ⦋0⦌) y) = frozen Δ[1] (r.app (op ⦋0⦌) y)) :
    WeakEquivalence (onMaps r x y) := by
  have := mappingKan (r.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y)
  have := mappingKan x y
  let p := forgetEndpoints x y
  let d := forgetEndpoints (r.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y)
  have ps : p ≫ src C = SSet.const x := (mem (𝟙 _)).1
  have pt : p ≫ tgt C = SSet.const y := (mem (𝟙 _)).2
  have ds : d ≫ src A = SSet.const (r.app (op ⦋0⦌) x) := (mem (𝟙 _)).1
  have dt : d ≫ tgt A = SSet.const (r.app (op ⦋0⦌) y) := (mem (𝟙 _)).2
  have sy := ConcreteCategory.congr_hom (NatTrans.congr_app s (op ⦋0⦌)) y
  have ty := ConcreteCategory.congr_hom (NatTrans.congr_app t (op ⦋0⦌)) y
  simp only [NatTrans.comp_app,ConcreteCategory.comp_apply,NatTrans.id_app,ConcreteCategory.id_apply] at sy ty
  obtain ⟨j,l,m⟩ := Pointwise.Comparison.compose (d ≫ act g) (SSet.const (H.app (op ⦋0⦌) y))
    (by rw [const_comp,sy,tgt,ev,dt,const_comp])
  let a := restrictTo (j ≫ edgeRestriction C 1) (x := x) (y := y)
    (by rw [(faceEnds j).1,l,src,ev,ds,const_comp,hx])
    (by rw [(faceEnds j).2.1,m,const_comp,ty])
  apply isoOfInverse (onMaps r x y) a
  · let W := p ≫ act H
    have b : Square.tri W 0 ≫ edgeRestriction C 2 = SSet.const (frozen Δ[1] x) := by
      unfold W; rw [Square.bottom,src,ev,ps,const_comp,v]
    have e : Square.tri W 0 ≫ edgeRestriction C 0 = p := by
      unfold W; rw [Square.right,actComp,t,act,CategoryTheory.Functor.map_id,Category.comp_id]
    have k : Square.tri W 1 ≫ edgeRestriction C 2 = p ≫ act (r ≫ g) := by
      unfold W; rw [Square.left,actComp,s]
    have w : Square.tri W 1 ≫ edgeRestriction C 0 = SSet.const (H.app (op ⦋0⦌) y) := by
      unfold W; rw [Square.top,tgt,ev,pt,const_comp]
    let h := restrictTo (Square.tri W 0 ≫ edgeRestriction C 1) (x := x) (y := y)
      (by rw [(faceEnds _).1,b,← deg0 p _ ps,← (faceEnds _).1,degId 0 p 1 (.inr rfl),ps])
      (by rw [(faceEnds _).2.1,e,pt])
    refine .trans _ h _ (sameComposite (onMaps r x y ≫ j) (Square.tri W 1) ?_
      (Square.seam W).symm ?_ ?_) (sameComposite (Square.tri W 0) (deg 0 p) rfl
        (degId 0 p 1 (.inr rfl)) ?_ ?_)
    · rfl
    · rw [Category.assoc,l,k,← actComp,← Category.assoc]; rfl
    · rw [Category.assoc,m,comp_const,w]
    · rw [b,deg0 p _ ps]
    · rw [e,degId 0 p 0 (.inl rfl)]
  · apply sameComposite (j ≫ (ihom Δ[2]).map r) (deg 1 d)
    · rw [postFace,Category.assoc a,onMaps_eq]; rfl
    · exact degId 1 d 1 (.inl rfl)
    · rw [postFace,l,actComp,rg,act,CategoryTheory.Functor.map_id,Category.comp_id,
        degId 1 d 2 (.inr rfl)]
    · rw [postFace,m,const_comp,u,deg1 d _ dt]

open CartesianMonoidalCategory
variable {B E : SSet.{u}}

/-- The line from the identity arrow on the root to an arbitrary arrow. -/
lemma contraction {i : A ⟶ B} {o : A ⟶ Coherence.Comma i}
    (oproj : o ≫ Frame.proj = i) (ot : o ≫ Frame.tip = 𝟙 A)
    (ol : o ≫ Frame.line = still i) :
    ∃ η : Coherence.Comma i ⟶ Arr (Coherence.Comma i),
      η ≫ src _ = Frame.tip ≫ o ∧ η ≫ tgt _ = 𝟙 _ ∧
      η ≫ act Frame.tip = still Frame.tip ∧ η ≫ act Frame.proj = Frame.line := by
  let a : Coherence.Comma i ⟶ Arr B := Frame.line
  have s : a ≫ src B = Frame.tip ≫ i := (Frame.sides (𝟙 (Coherence.Comma i))).2
  have t : a ≫ tgt B = Frame.proj := (Frame.sides (𝟙 (Coherence.Comma i))).1
  obtain ⟨w,l,r⟩ := Square.glue (deg 0 a) (deg 0 a) rfl
  obtain ⟨η,p,q,h⟩ := Frame.arrowMake 1 i a (still Frame.tip) w
    (by change w ≫ act (tgt B) = _; rw [← Square.right,l,degId 0 a 0 (.inl rfl)])
    (by change w ≫ act (src B) = _; rw [← Square.left,r,Coherence.degStart,s,stillPost])
  refine ⟨η,?_,?_,q,p⟩
  · apply Frame.ext
    · rw [src,← ev,p,Category.assoc,oproj]; exact s
    · rw [src,← ev,q,stillEnd,Category.assoc,ot,Category.comp_id]
    · rw [src,← ev,h,← Square.bottom,l,Coherence.degStart,s,Category.assoc Frame.tip o,ol,stillPre]
  · apply Frame.ext
    · rw [tgt,← ev,p,Category.id_comp]; exact t
    · rw [tgt,← ev,q,stillEnd,Category.id_comp]
    · rw [tgt,← ev,h,← Square.top,r,degId 0 a 0 (.inl rfl),Category.id_comp]

lemma turnStill (b : A ⟶ E) : Named (turn (still b)) = frozen Δ[1] (Named b) := by
  rw [frozen,diagonalNamed]
  congr 1
  apply uncurry_injective
  rw [turn,still,uncurry_curry,uncurry_curry,constName,uncurry_natural_left,name,uncurry_curry]
  rfl

theorem restrict_origin [E.Quasicategory] {i : A ⟶ B} {o : A ⟶ Coherence.Comma i}
    (oproj : o ≫ Frame.proj = i) (ot : o ≫ Frame.tip = 𝟙 A)
    (ol : o ≫ Frame.line = still i) (b : A ⟶ E) (g : B ⟶ E) :
    WeakEquivalence (onMaps ((MonoidalClosed.pre o).app E)
      (Named (Coherence.root i ≫ b)) (Named (Coherence.over i ≫ g))) := by
  obtain ⟨η,s,t,l,r⟩ := contraction oproj ot ol
  have := exponentials.2 (Coherence.Comma i) E
  have := exponentials.2 A E
  unfold Coherence.root Coherence.over
  refine restrict_weak (g := (MonoidalClosed.pre Frame.tip).app E) (induced E η) ?_ ?_ ?_ _ _ ?_ ?_ ?_
  · rw [src,inducedEnd,show η ≫ evalAt _ 1 0 = _ from s,pre_map]; rfl
  · rw [tgt,inducedEnd,show η ≫ evalAt _ 1 1 = _ from t,pre_id]; rfl
  · rw [← NatTrans.comp_app,← pre_map,ot,pre_id]; rfl
  · rw [namedPre,← Category.assoc o,ot,Category.id_comp,namedPre]
  · rw [inducedAt,← actComp,l,stillPost,turnStill]
  · rw [inducedAt,← actComp,r,act,namedPost,← turnPre,← Category.assoc,ol,
      stillPost,turnStill,namedPre,← Category.assoc,oproj]

end GeoVolumeTwo.MotMonoidal.Comma

end

noncomputable section
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
universe u v
namespace GeoVolumeTwo.MotMonoidal.Assemble
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.MotMappingPointwise Family MappingUniversal Pointwise Pointwise.Comparison
open MonoidalClosed Diagram
open GeoVolumeTwo.MotMappingPointwise.Border

variable {A B C D E : SSet.{u}}

/-- Restriction by applying a functor then precomposing, with the
comparison triangles specified on the entire mapping space. -/
def Test (q : C ⟶ D) (x y : Vertex C) (z : Vertex D) (a : Vertex (Arr D)) : Prop :=
  ∃ (p : mappingSpace x y ⟶ mappingSpace z (q.app _ y)) (t : mappingSpace x y ⟶ Tri D),
    WeakEquivalence p ∧ t ≫ edgeRestriction _ 2 = SSet.const a ∧
    t ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ act q ∧
    t ≫ edgeRestriction _ 1 = p ≫ forgetEndpoints _ _

variable {q : C ⟶ D} {r : D ⟶ E} {x y : Vertex C} {z : Vertex D} {a : Vertex (Arr D)}
  {w : Vertex E} {e d : Vertex (Arr E)}

lemma weakComp [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (h : WeakEquivalence f) (k : WeakEquivalence g) : WeakEquivalence (f ≫ g) :=
  (MotKan.weakIso _).mpr (((MotKan.weakIso _).mp h).comp ((MotKan.weakIso _).mp k))

lemma Test.post [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (h : Test q x y z a) (k : WeakEquivalence (onMaps r z (q.app _ y))) :
    Test (q ≫ r) x y (r.app _ z) ((act r).app _ a) := by
  obtain ⟨p,t,hp,l,m,n⟩ := h
  have := mappingKan x y
  have := mappingKan z (q.app _ y)
  have := mappingKan (r.app _ z) (r.app _ (q.app _ y))
  have hpq := weakComp hp k
  refine ⟨p ≫ onMaps r _ _,t ≫ (ihom Δ[2]).map r,
    hpq,?_,?_,?_⟩
  · rw [postFace,l,const_comp]
  · rw [postFace,m,actComp]
  · rw [postFace,n,Category.assoc,Category.assoc]; rfl

lemma Test.comp [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (h : Test q x y z a) (k : Test r z (q.app _ y) w e)
    (b : Vertex (Tri E)) (b₂ : (edgeRestriction E 2).app _ b = e)
    (b₀ : (edgeRestriction E 0).app _ b = (act r).app _ a)
    (b₁ : (edgeRestriction E 1).app _ b = d) :
    Test (q ≫ r) x y w d := by
  obtain ⟨p,t,hp,l,m,n⟩ := h
  obtain ⟨f,s,hf,u,v,j⟩ := k
  have := mappingKan x y
  have := mappingKan z (q.app _ y)
  have := mappingKan w (r.app _ (q.app _ y))
  obtain ⟨c,l',m',n'⟩ := Interchange.paste (t ≫ (ihom Δ[2]).map r) (p ≫ s)
    (SSet.const b)
    (by rw [postFace,n,Category.assoc,Category.assoc p s,v])
    (by rw [postFace,l,const_comp,const_comp,b₀])
    (by rw [Category.assoc,u,comp_const,const_comp,b₂])
  have hpq := weakComp hp hf
  refine ⟨p ≫ f,c,
    hpq,?_,?_,?_⟩
  · rw [l',const_comp,b₁]
  · rw [m',postFace,m,actComp]
  · rw [n',Category.assoc,j,Category.assoc]; rfl

lemma faceNamed (t : E _⦋2⦌) (k : Fin 3) :
    (edgeRestriction E k).app _ (Named (yonedaEquiv.symm t)) =
      Named (yonedaEquiv.symm (E.δ k t)) := by
  rw [edgeRestriction,namedPre]
  exact congrArg Named (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _)

lemma component (H : A ⟶ Arr E) (x : Vertex A) :
    (act (Diagram.evaluate E x)).app _ (Named (turn H)) = H.app _ x := by
  rw [act,namedPost,Relative.atTurn,namedUnname]

theorem combine [E.Quasicategory] {i : A ⟶ B} {o : A ⟶ Coherence.Comma i}
    (oproj : o ≫ Frame.proj = i) (ot : o ≫ Frame.tip = 𝟙 A)
    (ol : o ≫ Frame.line = still i) (b : A ⟶ E) (F G : B ⟶ E)
    (H : Coherence.Comma i ⟶ Arr E) (j : Vertex A)
    (left : Test ((pre (Coherence.over i)).app E) (Named F) (Named G)
      (Named (Coherence.root i ≫ b)) (Named (turn H)))
    (right : Test (Diagram.evaluate E j) (Named b) (Named (i ≫ G)) w e)
    (t : Vertex (Tri E))
    (t₂ : (edgeRestriction E 2).app _ t = e)
    (t₀ : (edgeRestriction E 0).app _ t = H.app _ (o.app _ j))
    (t₁ : (edgeRestriction E 1).app _ t = d) :
    Test (Diagram.evaluate E (i.app _ j)) (Named F) (Named G) w d := by
  have h := Comma.restrict_origin oproj ot ol b G
  rw [← namedPre (Coherence.over i) G] at h
  have p := left.post h
  have ui : o ≫ Coherence.over i = i := oproj
  have ut : o ≫ Coherence.root i = 𝟙 A := ot
  rw [← NatTrans.comp_app,← pre_map,ui,namedPre,← Category.assoc,ut,Category.id_comp] at p
  rw [← namedPre i G] at right
  have k := p.comp right t t₂ (by
    rw [act,namedPost,← turnPre,component]
    exact t₀) t₁
  rw [Diagram.evaluate,eval_pre] at k
  exact k

end GeoVolumeTwo.MotMonoidal.Assemble

end

/-!
## The inert indexing category

An inert arrow is an injection from the set of outputs into the set
of inputs. Marking one surviving input gives the category of inert maps
to the one-point arity. It has a terminal object.
-/

noncomputable section
open CategoryTheory MonoidalCategory Opposite CartesianMonoidalCategory
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal
open GeoVolumeTwo.Mot

/-- Finite arities and inert arrows. The embedding points from the surviving
outputs to their unique preimages. -/
structure Input : Type u where
  size : ℕ

namespace Input

instance : Category.{0} Input.{u} where
  Hom a b := Fin b.size ↪ Fin a.size
  id _ := Function.Embedding.refl _
  comp f g := g.trans f
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

variable {a b c : Input.{u}}
instance : CoeFun (a ⟶ b) (fun _ => Fin b.size → Fin a.size) := ⟨fun f => (f : Fin b.size ↪ Fin a.size).toFun⟩
lemma inj (f : a ⟶ b) : Function.Injective (fun i => f i) := (f : Fin b.size ↪ Fin a.size).injective

open Classical in
def partialMap (f : a ⟶ b) (i : Fin a.size) : Option (Fin b.size) :=
  if h : ∃ j, f j = i then some h.choose else none

lemma partial_some (f : a ⟶ b) (i : Fin a.size) (j : Fin b.size) :
    partialMap f i = some j ↔ f j = i := by
  unfold partialMap
  split
  · rename_i h
    rw [Option.some.injEq, ← (inj f).eq_iff, h.choose_spec, eq_comm]
  · rename_i h
    exact iff_of_false (by simp) (fun e => h ⟨_,e⟩)

def incl : Input.{u} ⥤ PointedArity.{u} where
  obj a := ⟨a.size⟩
  map f := partialMap f
  map_id a := funext fun i => (partial_some _ _ _).mpr rfl
  map_comp {a b c} f g := by
    funext i
    change partialMap (f ≫ g) i = (partialMap f i).bind (partialMap g)
    cases h : partialMap f i with
    | some j =>
      rw [← (partial_some f i j).mp h]
      simp only [Option.bind_some]
      cases e : partialMap g j with
      | some k => exact (partial_some _ _ _).mpr (congrArg (fun j => f j) ((partial_some g j k).mp e))
      | none =>
        cases w : partialMap (f ≫ g) (f j) with
        | none => rfl
        | some k =>
          have u := (partial_some g j k).mpr ((inj f) ((partial_some (f ≫ g) _ _).mp w))
          rw [e] at u
          contradiction
    | none =>
      cases w : partialMap (f ≫ g) i with
      | none => rfl
      | some k =>
        have u := (partial_some f i (g k)).mpr ((partial_some (f ≫ g) _ _).mp w)
        rw [h] at u
        contradiction

def base : nerve Input.{u+1} ⟶ nerve PointedArity.{u+1} := nerveMap incl
def one : Vertex (nerve Input.{u+1}) := nerveEquiv.symm ⟨1⟩

def project (K : SSet.{u}) {a b : Input.{u+1}} (f : a ⟶ b) : power K a.size ⟶ power K b.size where
  app _ := ↾fun x j => x (f j)
  naturality _ _ _ := rfl

open GeoVolumeTwo.MotMappingCore.Pointwise

def powers (K : SSet.{u}) (hK : K.Quasicategory) :
    nerve Input.{u+1} ⟶ Categories.{u} where
  app m := ↾fun (x : ComposableArrows Input.{u+1} m.unop.len) =>
    { ob := fun i => ⟨power K (x.obj i).size,TestEdge.powerQuasi hK _⟩
      act := fun _ _ _ _ h => snd _ _ ≫ project K
        (x.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2)))
      inv := fun _ _ _ _ h _ _ y =>
        good_map (project K (x.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2)))) (goodConstant _ y)
      natural := fun _ _ _ _ _ _ _ _ => rfl
      unit := by
        intro i l s h _ y
        have w : project K (x.map (𝟙 i)) = 𝟙 _ := by rw [x.map_id]; rfl
        exact ConcreteCategory.congr_hom (NatTrans.congr_app w (op l)) y
      comp := by
        intro i j k l s t r h g d _ y
        let f : i ⟶ j := homOfLE (((h.2 0).2.2 (h.2 0).1).2)
        let p : j ⟶ k := homOfLE (((g.2 0).2.2 (g.2 0).1).2)
        have w : project K (x.map (f ≫ p)) = project K (x.map f) ≫ project K (x.map p) := by
          rw [x.map_comp]; rfl
        exact ConcreteCategory.congr_hom (NatTrans.congr_app w (op l)) y }
  naturality _ _ _ := rfl

end Input
end GeoVolumeTwo.MotMonoidal

end

noncomputable section
open CategoryTheory MonoidalCategory Opposite MonoidalClosed
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.MotMappingPointwise Family MappingUniversal Pointwise Pointwise.Comparison
open GeoVolumeTwo.MotMappingPointwise.Border
open GeoVolumeTwo.MotMappingExistence

variable {J D C : SSet.{u}}

/-- Restriction to a retract admitting a deformation towards the retract
is an equivalence on the spaces of transformations into each constant. -/
theorem restriction [C.Quasicategory] (r : J ⟶ D) (i : D ⟶ J) (η : J ⟶ Arr J)
    (s : η ≫ src J = 𝟙 J) (t : η ≫ tgt J = r ≫ i)
    (ri : i ≫ r = 𝟙 D) (fixed : i ≫ η = still i) (F : J ⟶ C) :
    Interchange.RestrictionTest i F := by
  let R : Interchange.Retraction ((pre i).app C) ((pre r).app C) := {
    section_eq := by rw [← NatTrans.comp_app,← pre_map,ri,pre_id]; rfl
    hom := induced C η
    start := by rw [src,inducedEnd,show η ≫ evalAt J 1 0 = _ from s,pre_id]; rfl
    finish := by rw [tgt,inducedEnd,show η ≫ evalAt J 1 1 = _ from t,pre_map]; rfl }
  intro x
  rw [← preDiagApp r x]
  refine R.maps _ _ ?_ ?_
  · change (induced C η).app _ _ = _
    rw [preDiagApp,inducedConstant]
  · change (act ((pre i).app C)).app _ ((induced C η).app _ _) = _
    rw [inducedAt,act,namedPost,← turnPre,← Category.assoc i,fixed]
    change Named (turn (still i ≫ act F)) = _
    rw [stillPost,Comma.turnStill,namedPre]

/-- Detect a colimit on the retract by comparing the restriction of
the universal mapping triangles at each test object. -/
theorem colimit [C.Quasicategory] (r : J ⟶ D) (i : D ⟶ J) (η : J ⟶ Arr J)
    (s : η ≫ src J = 𝟙 J) (t : η ≫ tgt J = r ≫ i)
    (ri : i ≫ r = 𝟙 D) (fixed : i ≫ η = still i)
    (F : J ⟶ C) (c : Vertex (cocones F)) (d : Vertex (cocones (i ≫ F)))
    (hx : d.val.1 = c.val.1) (hl : Mot.legs _ d = i ≫ Mot.legs _ c)
    (hd : IsColimit _ d) : IsColimit F c := by
  let p := (pre i).app C
  have l : d.val.2 = (act p).app _ c.val.2 := by
    rw [← legsName _ d,hl,turnPre,← namedPost,legsName]
  have h := restriction r i η s t ri fixed F
  apply (isColimit_iff F c).mpr
  intro x
  obtain ⟨a,u,ul,ur,ud⟩ := compositeCocone F c x
  refine ⟨a,u,?_,ul,ur,ud⟩
  have k := (isColimit_iff _ d).mp hd x
  rw [show apex _ d = apex _ c from hx,l,← namedPre i F,← preDiagApp i x] at k
  obtain ⟨f,v,hf,vl,vr,vd⟩ := k
  have := mappingKan (apex F c) x
  have := mappingKan (Named F) ((diagonal J C).app _ x)
  have := mappingKan (p.app _ (Named F)) (p.app _ ((diagonal J C).app _ x))
  apply cancelWeak (h x)
  apply comparisonWeak hf v (u ≫ (ihom Δ[2]).map p) vd
  · rw [postFace,ud,Category.assoc,Category.assoc a,onMaps_eq]
  · rw [vl,postFace,ul,const_comp]
  · rw [vr,postFace,ur,actComp,show diagonal J C ≫ p = diagonal D C from preDiag i C]

end GeoVolumeTwo.MotMonoidal.Active

end

noncomputable section
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Input
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.MotMappingPointwise Family MappingUniversal Pointwise Pointwise.Comparison
open MonoidalClosed Diagram
open GeoVolumeTwo.MotMappingPointwise.Border

namespace Terminal
section
variable {B : Type u} [Category.{0} B] {o : B} (h : Limits.IsTerminal o)

def stage (o b : B) : Fin 2 → B
  | 0 => b
  | 1 => o

def advance {a b : B} (f : a ⟶ b) (i j : Fin 2) (e : i ≤ j) :
    stage o a i ⟶ stage o b j :=
  match i,j with
  | 0,0 => f
  | 0,1 => h.from a
  | 1,0 => False.elim (by revert e; decide)
  | 1,1 => 𝟙 o

lemma advance_id (b : B) (i : Fin 2) :
    advance h (𝟙 b) i i le_rfl = 𝟙 _ := by fin_cases i <;> rfl

lemma advance_comp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (i j k : Fin 2)
    (e : i ≤ j) (d : j ≤ k) :
    advance h (f ≫ g) i k (e.trans d) = advance h f i j e ≫ advance h g j k d := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | contradiction | rfl | apply h.hom_ext

def path {l : SimplexCategory} (t : l ⟶ ⦋1⦌) (F : ComposableArrows B l.len) :
    ComposableArrows B l.len where
  obj i := stage o (F.obj i) (t.toOrderHom i)
  map {i j} f := advance h (F.map f) _ _ (t.toOrderHom.monotone (leOfHom f))
  map_id i := by rw [F.map_id,advance_id]
  map_comp f g := by rw [F.map_comp,advance_comp]

def line : Δ[1] ⊗ nerve B ⟶ nerve B where
  app m := ↾fun z => path h (l := m.unop) (stdSimplex.objEquiv z.1) z.2
  naturality _ _ _ := rfl

lemma fixed : (curry (line h)).app (op ⦋0⦌) (nerveEquiv.symm o) = frozen Δ[1] (nerveEquiv.symm o) := by
  let j : Vertex (nerve B) := nerveEquiv.symm o
  have e : SSet.const (X := pt) j ≫ curry (line h) = SSet.const (frozen Δ[1] j) := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,frozenEq]
    ext m z
    change path h (l := m.unop) (stdSimplex.objEquiv z.1)
      ((SSet.const (X := pt) j).app m z.2) = (SSet.const (X := Δ[1] ⊗ pt) j).app m z
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro i
      change stage o o ((stdSimplex.objEquiv z.1).toOrderHom i) = o
      generalize (stdSimplex.objEquiv z.1).toOrderHom i = k
      fin_cases k <;> rfl
    · intro i k f
      apply (cancel_mono (eqToHom (show stage o o ((stdSimplex.objEquiv z.1).toOrderHom k) = o by
        generalize (stdSimplex.objEquiv z.1).toOrderHom k = a
        fin_cases a <;> rfl))).mp
      apply h.hom_ext
  rw [const_comp] at e
  have w := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) PUnit.unit
  rw [constVertex,constVertex] at w
  exact w

end
end Terminal

/-- A coherent transformation into a constant diagram over an ordinary
category with a terminal object is determined by its terminal component. -/
theorem terminal_evaluation {B : Type u} [Category.{0} B] {o : B} (h : Limits.IsTerminal o)
    {C : SSet.{u}} [C.Quasicategory] (x : Vertex C) (f : nerve B ⟶ C) :
    WeakEquivalence (onMaps (Diagram.evaluate C (J := nerve B) (nerveEquiv.symm o))
      (Named f) (Named (SSet.const x))) := by
  let T : Interchange.TerminalHom (nerve B) := {
    vertex := nerveEquiv.symm o
    line := curry (Terminal.line h)
    start := by rw [src,← end_uncurry,uncurry_curry]; rfl
    finish := by rw [tgt,← end_uncurry,uncurry_curry]; rfl
    fixed := Terminal.fixed h }
  rw [← diagonalNamed]
  exact Interchange.evalTerminal T f x

end GeoVolumeTwo.MotMonoidal.Input

end

noncomputable section
open CategoryTheory MonoidalCategory Opposite CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Change
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise Pointwise.Comparison SSet
open GeoVolumeTwo.MotYonedaFree.Transport
open GeoVolumeTwo.MotMappingCopowers
open GeoVolumeTwo.Mot.MappingUniversal
open GeoVolumeTwo.MotRelationsCells.Transport (rawEdge equiv_of_good raw_named raw_src raw_tgt)
open GeoVolumeTwo.MotRelationsCells.Families (raw_act)
variable {A B C : SSet.{u}}

lemma weak_comp [A.KanComplex] [B.KanComplex] [C.KanComplex] {a : A ⟶ B} {b : B ⟶ C}
    (ha : Mot.WeakEquivalence a) (hb : Mot.WeakEquivalence b) : Mot.WeakEquivalence (a ≫ b) :=
  (MotKan.weakIso _).mpr (((MotKan.weakIso _).mp ha).comp ((MotKan.weakIso _).mp hb))

lemma cancel_left [A.KanComplex] [B.KanComplex] [C.KanComplex] {a : A ⟶ B} {b : B ⟶ C}
    (ha : Mot.WeakEquivalence a) (h : Mot.WeakEquivalence (a ≫ b)) : Mot.WeakEquivalence b := by
  obtain ⟨r,s,t⟩ := inverse a ha
  have hr := isoOfInverse r a (.symm _ _ (.rel _ _ s)) (.symm _ _ (.rel _ _ t))
  have w := weak_comp hr h
  rw [← Category.assoc] at w
  have e : Rel b ((r ≫ a) ≫ b) := by
    simpa only [Category.id_comp] using post (.rel _ _ s) b
  exact (MotKan.weakIso _).mpr ((moveIso e).mpr ((MotKan.weakIso _).mp w))

lemma backward [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) (a b : Vertex (Arr A))
    (ha : Good (rawEdge a)) (hb : Good (rawEdge b))
    (w : WeakEquivalence (onMaps p ((tgt A).app _ a) ((tgt A).app _ b))) :
    WeakEquivalence (onMaps p ((src A).app _ a) ((src A).app _ b)) := by
  have := exponentials.2 Δ[1] A
  have := exponentials.2 Δ[1] B
  let aa := (act p).app (op ⦋0⦌) a
  let bb := (act p).app (op ⦋0⦌) b
  have qa : Good (rawEdge aa) := by unfold aa; rw [raw_act]; exact good_map p ha
  have qb : Good (rawEdge bb) := by unfold bb; rw [raw_act]; exact good_map p hb
  have step (X : SSet.{u}) [X.Quasicategory] (a b : Vertex (Arr X))
      (ha : Good (rawEdge a)) (hb : Good (rawEdge b)) :
      WeakEquivalence (onMaps (src X) a b) ∧ WeakEquivalence (onMaps (tgt X) a b) := by
    have := exponentials.2 Δ[1] X
    have := mappingKan a b
    have := mappingKan ((src X).app _ a) ((src X).app _ b)
    have := mappingKan ((tgt X).app _ a) ((tgt X).app _ b)
    exact ⟨(MotKan.weakIso _).mpr (MotKan.trivialIso _
      (MotRelationsCells.Transport.src_trivial a b (equiv_of_good a ha))),
      (MotKan.weakIso _).mpr (MotKan.trivialIso _
      (MotRelationsCells.Transport.tgt_trivial a b (equiv_of_good b hb)))⟩
  have h := step A a b ha hb
  have k := step B aa bb qa qb
  have := mappingKan a b
  have := mappingKan aa bb
  have := mappingKan ((src A).app _ a) ((src A).app _ b)
  have := mappingKan ((tgt A).app _ a) ((tgt A).app _ b)
  have := mappingKan (p.app _ ((src A).app _ a)) (p.app _ ((src A).app _ b))
  have := mappingKan (p.app _ ((tgt A).app _ a)) (p.app _ ((tgt A).app _ b))
  have := mappingKan ((src B).app _ aa) ((src B).app _ bb)
  have := mappingKan ((tgt B).app _ aa) ((tgt B).app _ bb)
  have r := weak_comp h.2 w
  have endEq (i : Fin 2) : evalAt A 1 i ≫ p = act p ≫ evalAt B 1 i := by
    simpa only [Category.id_comp] using (ev (𝟙 (Arr A)) p i).symm
  rw [← onMaps_comp] at r
  change WeakEquivalence (onMaps (evalAt A 1 1 ≫ p) a b) at r
  rw [endEq,onMaps_comp] at r
  have j := cancelWeak k.2 r
  apply cancel_left h.1
  rw [← onMaps_comp]
  change WeakEquivalence (onMaps (evalAt A 1 0 ≫ p) a b)
  rw [endEq,onMaps_comp]
  exact weak_comp j (b := onMaps (src B) aa bb) k.1

lemma target [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) (x y z : Vertex A)
    (a : A _⦋1⦌) (s : A.δ 1 a = y) (t : A.δ 0 a = z) (h : Good a)
    (w : WeakEquivalence (onMaps p x z)) : WeakEquivalence (onMaps p x y) := by
  let r (e : A _⦋1⦌) := Named (yonedaEquiv.symm e)
  have u := backward p (r (A.σ 0 x)) (r a)
    (by rw [show r _ = _ from rfl,raw_named]; exact goodConstant _ _)
    (by unfold r; rw [raw_named]; exact h)
  unfold r at u
  have ShowS : A.δ 0 (A.σ 0 x) = x := δ_comp_σ_self_apply 0 _
  have ShowT : A.δ 1 (A.σ 0 x) = x := δ_comp_σ_succ_apply 0 _
  rw [← raw_src,← raw_src,← raw_tgt,← raw_tgt,raw_named,raw_named,s,t,
    ShowS, ShowT] at u
  exact u w

end GeoVolumeTwo.MotMonoidal.Change

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u v
namespace GeoVolumeTwo.MotMonoidal.Input
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.Mot.MappingCore
open GeoVolumeTwo.MotYonedaFree Transport Contraction
abbrev Mark := Over (⟨1⟩ : Input.{u+1})
abbrev unmark : nerve Mark.{u} ⟶ nerve Input.{u+1} := nerveMap (Over.forget _)
abbrev tip : Vertex (nerve Mark.{u}) := nerveEquiv.symm (Over.mk (𝟙 (⟨1⟩ : Input.{u+1})))

namespace Select
abbrev arity (n : ℕ) : Vertex (nerve Input.{u+1}) := nerveEquiv.symm ⟨n⟩
abbrev mark (n : ℕ) (j : Fin n) : (⟨n⟩ : Input.{u+1}) ⟶ (⟨1⟩ : Input.{u+1}) :=
  (⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin n)
abbrev marked (n : ℕ) (j : Fin n) : Vertex (nerve Mark.{u}) := nerveEquiv.symm (Over.mk (mark n j))

lemma image_mark (n : ℕ) (j : Fin n) :
    incl.map (mark.{u} n j) = inert.{u+1} n j := by
  funext i
  change Fin n at i
  change partialMap (mark n j) i = if i = j then some 0 else none
  by_cases h : i = j
  · rw [ite_eq_left h]; exact (partial_some _ _ _).mpr h.symm
  · rw [ite_eq_right h]
    cases e : partialMap (mark.{u} n j) i with
    | none => rfl
    | some k => exact (h ((partial_some _ _ k).mp e).symm).elim

abbrev last : Mark.{u} := Over.mk (𝟙 (⟨1⟩ : Input.{u+1}))
def finalObj : Limits.IsTerminal last.{u} := Over.mkIdTerminal
abbrev unitObj (G : SymmetricMonoidal.{u}) := G.val.app (op ⦋0⦌) (nerveEquiv.symm ⟨1⟩)
abbrev H (G : SymmetricMonoidal.{u}) := base ≫ G.val

def atOne (G : SymmetricMonoidal.{u}) :
    Prism (𝟙_ SSet) (unmark ≫ H G) (SSet.const (unitObj G)) := by
  refine ⟨lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ Terminal.line finalObj ≫ unmark ≫ H G,?_,?_⟩
  · rfl
  · have e : (nerve Mark.{u} ◁ atEnd 1 (𝟙_ SSet)) ≫
        lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ Terminal.line finalObj ≫ unmark ≫ base =
        SSet.const (nerveEquiv.symm (⟨1⟩ : PointedArity.{u+1})) := by
      ext m y
      refine CategoryTheory.Functor.ext ?_ ?_
      · intro i; rfl
      · intro i j f
        change incl.map (𝟙 _) = _
        rw [incl.map_id]
        rfl
    unfold H
    simp only [← Category.assoc] at e ⊢
    rw [e,comp_const]; exact SSet.const_comp (X := nerve Mark ⊗ 𝟙_ SSet) _ G.val

lemma component (G : SymmetricMonoidal.{u}) (n : ℕ) (j : Fin n) :
    (atOne G).val.app (op ⦋1⦌)
      ((SSet.const (X := Δ[1]) (marked n j)).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), PUnit.unit) = arrow G.val n j := by
  unfold atOne
  refine congrArg (G.val.app (op ⦋1⦌)) ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  change incl.map ((finalObj.{u}.from (Over.mk (mark n j))).left) = 𝟙 _ ≫ inert.{u+1} n j ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id,← image_mark.{u}]; apply congrArg
  have e := Over.w (finalObj.{u}.from (Over.mk (mark n j)))
  change _ ≫ 𝟙 _ = mark n j at e
  rwa [Category.comp_id] at e

end Select
end GeoVolumeTwo.MotMonoidal.Input

end

/-!
## Coherent transformations with a product target

A prism is determined by its two ends and the actions on flags crossing
from one end to the other. For a product target we can read one coordinate
at a time by marking it at the end of a crossing flag. Restricting to the
prefix through that vertex lets us transport the mark backwards.
-/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u v
namespace GeoVolumeTwo.MotMonoidal.Input
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.Mot.MappingCore
open GeoVolumeTwo.MotYonedaFree Transport Contraction

namespace Split
set_option maxHeartbeats 500000

open SSet.HomotopyCategory in
lemma powerGood {K : SSet.{u}} [K.Quasicategory] {n : ℕ} (w : (power K n) _⦋1⦌)
    (h : ∀ i, Good (C := K) (w i)) : Good w := by
  have split (x : (power K n) _⦋1⦌) (hx : ∀ i, Good (C := K) (x i)) :
      ∃ d : SSet.Edge ((power K n).δ 0 x) ((power K n).δ 1 x),
        homMk (SSet.Edge.mk' x) ≫ homMk d = 𝟙 _ := by
    choose t ht et using fun i => outerTwo (hx i) (g := K.σ 0 (K.δ 1 (x i)))
      (δ_comp_σ_succ_apply 0 _)
    exact splitTriangle (SSet.Edge.mk' x) t (funext ht) (funext et)
  obtain ⟨d,hd⟩ := split w h
  have h' : ∀ i, Good (C := K) (d.edge i) := by
    intro i
    let p := TestEdge.coordinate K i
    let F := mapHomotopyCategory p
    have : IsIso (F.map (homMk (SSet.Edge.mk' w))) := by
      rw [mapHomotopyCategory_map_homMk]
      exact (good_iff _).mp (h i)
    have eq : F.map (homMk d) = inv (F.map (homMk (SSet.Edge.mk' w))) := by
      rw [← cancel_epi (F.map (homMk (SSet.Edge.mk' w))),← F.map_comp,hd,F.map_id,IsIso.hom_inv_id]
    rw [show d.edge i = (d.map p).edge from rfl,good_iff,← mapHomotopyCategory_map_homMk]
    change IsIso (F.map (homMk d))
    rw [eq]
    infer_instance
  have e : ∃ a : SSet.Edge ((power K n).δ 1 w) ((power K n).δ 0 w),
      homMk d ≫ homMk a = 𝟙 _ := by
    choose t ht et using fun i => outerTwo (h' i) (g := K.σ 0 (K.δ 1 (d.edge i)))
      (δ_comp_σ_succ_apply 0 _)
    have he : (power K n).δ 1 t = (power K n).σ 0 ((power K n).δ 1 d.edge) := funext et
    rw [d.src_eq] at he
    exact splitTriangle d t (funext ht) he
  obtain ⟨a,ha⟩ := e
  have ea : homMk (SSet.Edge.mk' w) = homMk a := by
    rw [← Category.comp_id (homMk (SSet.Edge.mk' w)),← ha,← Category.assoc,hd,Category.id_comp]
  exact ⟨homMk d,hd,by rw [ea,ha]⟩

abbrev Smp := CoherentSimplex.{u} Quasicategory true
variable {n m l : SimplexCategory}

def reframe (X : Smp.{u} n) (o : Index n → InfinityCategory.{u}) (e : X.ob = o)
    (i j : Index n) (m : SimplexCategory) (s : Mot.Flag n m) (h : Admissible i j s) :
    Family m (o i).val (o j).val := e ▸ X.act i j m s h

lemma reframe_heq (X : Smp.{u} n) (o : Index n → InfinityCategory.{u}) (e : X.ob = o)
    (i j : Index n) (m : SimplexCategory) (s : Mot.Flag n m) (h : Admissible i j s) :
    HEq (reframe X o e i j m s h) (X.act i j m s h) := by subst o; rfl

lemma reframeInv (X : Smp.{u} n) (o : Index n → InfinityCategory.{u}) (e : X.ob = o)
    (i j : Index n) (m : SimplexCategory) (s : Mot.Flag n m) (h : Admissible i j s) :
    CoreFamily (reframe X o e i j m s h) := by subst o; exact X.inv _ _ _ _ h rfl

lemma reframeNat (X : Smp.{u} n) (o : Index n → InfinityCategory.{u}) (e : X.ob = o)
    (i j : Index n) (m : SimplexCategory) (s : Mot.Flag n m) (h : Admissible i j s)
    (l : SimplexCategory) (a : l ⟶ m) (g : Admissible i j (s ∘ a.toOrderHom)) :
    reframe X o e i j l _ g = (stdSimplex.map a ▷ _) ≫ reframe X o e i j m s h := by
  subst o; exact X.natural _ _ _ _ h _ a g

lemma reframeUnit (X : Smp.{u} n) (o : Index n → InfinityCategory.{u}) (e : X.ob = o)
    (i : Index n) (m : SimplexCategory) (s : Mot.Flag n m) (h : Admissible i i s)
    (g : ∀ t, s t = {i}) : ∀ x, run (reframe X o e i i m s h) x = x := by
  subst o; exact X.unit _ _ _ h g

lemma reframeComp (X : Smp.{u} n) (o : Index n → InfinityCategory.{u}) (e : X.ob = o)
    (i j k : Index n) (m : SimplexCategory) (s t r : Mot.Flag n m)
    (h : Admissible i j s) (g : Admissible j k t) (d : Admissible i k r)
    (a : ∀ b, r b = s b ∪ t b) :
    ∀ x, run (reframe X o e i k m r d) x =
      run (reframe X o e j k m t g) (run (reframe X o e i j m s h) x) := by
  subst o; exact X.comp _ _ _ _ _ _ _ h g d a

lemma smp_ext (X Y : Smp.{u} n) (e : X.ob = Y.ob)
    (w : ∀ i j m s h, HEq (X.act i j m s h) (Y.act i j m s h)) : X = Y := by
  cases X; cases Y; cases e
  exact CoherentSimplex.ext_act rfl (heq_of_eq (funext fun i => funext fun j =>
    funext fun m => funext fun s => funext fun h => eq_of_heq (w i j m s h)))

variable {B : Type (u+1)} [Category.{0} B] {T : SSet.{u+1}}
abbrev N (B : Type (u+1)) [Category.{0} B] (n : SimplexCategory) := ComposableArrows B n.len
abbrev sub (x : N B n) (a : l ⟶ n) : N B l := (nerve B).map a.op x
abbrev Ob (F : nerve B ⟶ Categories.{u}) (b : B) : InfinityCategory.{u} :=
  (F.app (op ⦋0⦌) (nerveEquiv.symm b)).ob 0

def cap (j : Index n) : n ⟶ n := SimplexCategory.Hom.mk ⟨fun i => min i j, fun _ _ e => min_le_min_right _ e⟩
def raise (i : Index n) : n ⟶ n := SimplexCategory.Hom.mk ⟨fun j => max i j, fun _ _ e => max_le_max_left i e⟩

lemma sameAct {X : Smp.{u} n} {Y : Smp.{u} l}
    (a : l ⟶ n) (e : Y = CoherentSimplex.restrict a X) (i j : Index l)
    (s : Mot.Flag l m) (h : Admissible i j s) :
    HEq (Y.act i j m s h) (X.act _ _ m _ (admissible_image a h)) := by subst Y; rfl

lemma stableAct {X Y : Smp.{u} n} (a : n ⟶ n)
    (e : CoherentSimplex.restrict a X = CoherentSimplex.restrict a Y)
    {i j : Index n} {s : Mot.Flag n m} (h : Admissible i j s)
    (ha : ∀ k ∈ Set.Icc i j, a.toOrderHom k = k) :
    HEq (X.act i j m s h) (Y.act i j m s h) := by
  have w (b c : Index n) (t : Mot.Flag n m) (g : Admissible b c t)
      (l : b = i) (r : c = j) (d : t = s) :
      HEq (X.act b c m t g) (Y.act b c m t g) → HEq (X.act i j m s h) (Y.act i j m s h) := by
    subst b c t; exact id
  apply w _ _ _ (admissible_image a h) (ha _ ((h.2 0).2.2 (h.2 0).1))
    (ha _ ((h.2 0).2.2 (h.2 0).2.1))
  · funext t; exact (Set.image_congr (g := id) fun k hk => ha k ((h.2 t).2.2 hk)).trans (Set.image_id _)
  · exact sameAct a e i j s h

variable {F G : nerve B ⟶ Categories.{u}}
abbrev sample (q : Prism T F G) (x : N B n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n)) : Smp n :=
  q.val.app (op n) (x, stdSimplex.objEquiv.symm p,z)

abbrev flat (n : SimplexCategory) (b : Fin 2) := n.const ⦋1⦌ b

lemma leftEq (q : Prism T F G) (x : N B n) (z : T.obj (op n)) :
    sample q x (flat n 0) z = F.app _ x :=
  by exact ConcreteCategory.congr_hom (NatTrans.congr_app q.property.1 (op n)) ((x,z) : (nerve B ⊗ T).obj (op n))
lemma rightEq (q : Prism T F G) (x : N B n) (z : T.obj (op n)) :
    sample q x (flat n 1) z = G.app _ x :=
  by exact ConcreteCategory.congr_hom (NatTrans.congr_app q.property.2 (op n)) ((x,z) : (nerve B ⊗ T).obj (op n))

lemma sample_nat (q : Prism T F G) (x : N B n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n)) (a : l ⟶ n) :
    sample q (sub x a) (a ≫ p) (T.map a.op z) = CoherentSimplex.restrict a (sample q x p z) :=
  NatTrans.naturality_apply q.val a.op ((x,stdSimplex.objEquiv.symm p,z) : (nerve B ⊗ (Δ[1] ⊗ T)).obj (op n))

lemma ob_eq (F : nerve B ⟶ Categories.{u}) (x : N B n) :
    (F.app _ x).ob = fun i => Ob F (x.obj i) := by
  funext i
  have e := NatTrans.naturality_apply F (SimplexCategory.const ⦋0⦌ n i).op x
  have he : (nerve B).map (SimplexCategory.const ⦋0⦌ n i).op x = nerveEquiv.symm (x.obj i) :=
    nerveEquiv.injective (by rw [Equiv.apply_symm_apply];rfl)
  rw [he] at e
  exact congrArg (fun y : Smp ⦋0⦌ => y.ob 0) e.symm

def side (A D : InfinityCategory.{u}) : Fin 2 → InfinityCategory.{u}
  | 0 => A
  | 1 => D

abbrev frame (F G : nerve B ⟶ Categories.{u}) (x : N B n) (p : n ⟶ ⦋1⦌) (i : Index n) :=
  side (Ob F (x.obj i)) (Ob G (x.obj i)) (p.toOrderHom i)

lemma sample_ob (q : Prism T F G) (x : N B n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n)) :
    (sample q x p z).ob = frame F G x p := by
  funext i
  let a := SimplexCategory.const ⦋0⦌ n i
  have e := sample_nat q x p z a
  have k : a ≫ p = flat ⦋0⦌ (p.toOrderHom i) := rfl
  rw [k] at e
  have d := congrArg (fun y : Smp ⦋0⦌ => y.ob 0) e.symm
  unfold frame
  generalize p.toOrderHom i = b at d ⊢
  fin_cases b
  · erw [leftEq q (sub x a),ob_eq F] at d; exact d
  · erw [rightEq q (sub x a),ob_eq G] at d; exact d

abbrev row (F : nerve B ⟶ Categories.{u}) (x : N B n)
    {i j : Index n} {s : Mot.Flag n m} (h : Admissible i j s) :=
  reframe _ _ (ob_eq F x) i j m s h

lemma row_nat (F : nerve B ⟶ Categories.{u}) (x : N B n)
    {i j : Index l} {s : Mot.Flag l m} (h : Admissible i j s) (a : l ⟶ n) :
    row F (sub x a) h = row F x (admissible_image a h) := by
  apply eq_of_heq
  exact (reframe_heq _ _ (ob_eq F (sub x a)) _ _ _ _ h).trans
    ((sameAct a (NatTrans.naturality_apply F _ x) _ _ _ h).trans
      (reframe_heq _ _ (ob_eq F x) _ _ _ _ (admissible_image a h)).symm)

lemma stay (q : Prism T F G) (x : N B n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n))
    {i j : Index n} {s : Mot.Flag n m} (h : Admissible i j s) :
    (p.toOrderHom j = 0 → HEq ((sample q x p z).act i j m s h) (row F x h)) ∧
    (p.toOrderHom i = 1 → HEq ((sample q x p z).act i j m s h) (row G x h)) := by
  constructor
  · intro e
    apply HEq.trans _ (reframe_heq _ _ (ob_eq F x) _ _ _ _ h).symm
    apply stableAct (cap j) _ h (fun k hk => min_eq_left hk.2)
    have a : cap j ≫ p = flat n 0 := by
      ext k : 3
      exact le_antisymm ((p.toOrderHom.monotone (min_le_right k j)).trans e.le) (Fin.zero_le _)
    rw [← sample_nat,a,leftEq]
    exact NatTrans.naturality_apply F _ x
  · intro e
    apply HEq.trans _ (reframe_heq _ _ (ob_eq G x) _ _ _ _ h).symm
    apply stableAct (raise i) _ h (fun k hk => max_eq_right hk.1)
    have a : raise i ≫ p = flat n 1 := by
      ext k : 3
      exact le_antisymm (Fin.le_last _) (e.ge.trans (p.toOrderHom.monotone (le_max_left i k)))
    rw [← sample_nat,a,rightEq]
    exact NatTrans.naturality_apply G _ x

def extract (q : Prism T F G) (x : N B n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n))
    {i j : Index n} {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    Family m (Ob F (x.obj i)).val (Ob G (x.obj j)).val :=
  have l : (sample q x p z).ob i = Ob F (x.obj i) := by rw [sample_ob,frame,e];rfl
  have r : (sample q x p z).ob j = Ob G (x.obj j) := by rw [sample_ob,frame,v];rfl
  cast (congrArg₂ (fun A D : InfinityCategory => Family m A.val D.val) l r) ((sample q x p z).act i j m s h)

lemma jump_heq (q : Prism T F G) (x : N B n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n))
    {i j : Index n} {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    HEq (extract q x p z h e v) ((sample q x p z).act i j m s h) := by
  unfold extract
  simp only
  exact cast_heq _ _

structure Cross (T : SSet.{u+1}) (F G : nerve B ⟶ Categories.{u}) where
  val : ∀ {n : SimplexCategory} (x : N B n) (p : n ⟶ ⦋1⦌) (_z : T.obj (op n))
    {i j : Index n} {m} {s : Mot.Flag n m}, Admissible i j s →
    p.toOrderHom i = 0 → p.toOrderHom j = 1 →
    Family m (Ob F (x.obj i)).val (Ob G (x.obj j)).val
  inv : ∀ {n} (x : N B n) p z {i j m} {s : Mot.Flag n m} (h : Admissible i j s) e v,
    CoreFamily (val x p z h e v)
  nat : ∀ {n} (x : N B n) p z {i j m} {s : Mot.Flag n m} (h : Admissible i j s) e v
    {l} (a : l ⟶ m) (g : Admissible i j (s ∘ a.toOrderHom)),
    val x p z g e v = (stdSimplex.map a ▷ _) ≫ val x p z h e v
  pre : ∀ {n} (x : N B n) p z {l} (a : l ⟶ n) {i j m} {s : Mot.Flag l m}
    (h : Admissible i j s) e v,
    val (sub x a) (a ≫ p) (T.map a.op z) h e v = val x p z (admissible_image a h) e v
  left : ∀ {n} (x : N B n) p z {i j k m} {s t r : Mot.Flag n m} (h : Admissible i j s)
    (g : Admissible j k t) (d : Admissible i k r) (_u : ∀ b, r b = s b ∪ t b) e v w y,
    run (val x p z d e w) y = run (val x p z g v w) (run (row F x h) y)
  right : ∀ {n} (x : N B n) p z {i j k m} {s t r : Mot.Flag n m} (h : Admissible i j s)
    (g : Admissible j k t) (d : Admissible i k r) (_u : ∀ b, r b = s b ∪ t b) e v w y,
    run (val x p z d e w) y = run (row G x g) (run (val x p z h e v) y)

lemma transferComp {X : Smp.{u} n} {i j k : Index n} {s t r : Mot.Flag n m} (h : Admissible i j s)
    (g : Admissible j k t) (d : Admissible i k r) (u : ∀ b, r b = s b ∪ t b)
    {A B C : InfinityCategory.{u}} (a : X.ob i = A) (b : X.ob j = B) (c : X.ob k = C)
    {f : Family m A.val B.val} {l : Family m B.val C.val} {w : Family m A.val C.val}
    (hf : HEq (X.act i j m s h) f) (hl : HEq (X.act j k m t g) l) (hw : HEq (X.act i k m r d) w) :
    ∀ y, run w y = run l (run f y) := by
  subst A B C
  rw [← eq_of_heq hf,← eq_of_heq hl,← eq_of_heq hw]
  exact X.comp _ _ _ _ _ _ _ h g d u

lemma jump_left (q : Prism T F G) (x : N B n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n))
    (i : Index n) (e : p.toOrderHom i = 0) :
    (sample q x p z).ob i = Ob F (x.obj i) := by rw [sample_ob,frame,e];rfl
lemma jump_right (q : Prism T F G) (x : N B n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n))
    (i : Index n) (e : p.toOrderHom i = 1) :
    (sample q x p z).ob i = Ob G (x.obj i) := by rw [sample_ob,frame,e];rfl

def read (q : Prism T F G) : Cross T F G where
  val := fun x p z _ _ _ _ h e v => extract q x p z h e v
  inv := by
    intro n x p z i j m s h e v
    have help {A B : InfinityCategory.{u}} (a : (sample q x p z).ob i = A) (b : (sample q x p z).ob j = B)
        {w : Family m A.val B.val} (hw : HEq w ((sample q x p z).act i j m s h)) :
        CoreFamily w := by
      subst A B
      rw [eq_of_heq hw]
      exact (sample q x p z).inv _ _ _ _ h rfl
    exact help (jump_left q x p z i e) (jump_right q x p z j v) (jump_heq q x p z h e v)
  nat := by
    intro n x p z i j m s h e v l a g
    have help {A B : InfinityCategory.{u}} (aa : (sample q x p z).ob i = A) (b : (sample q x p z).ob j = B)
        {w : Family m A.val B.val} {u : Family l A.val B.val}
        (hw : HEq w ((sample q x p z).act i j m s h)) (hu : HEq u ((sample q x p z).act i j l _ g)) :
        u = (stdSimplex.map a ▷ _) ≫ w := by
      subst A B
      rw [eq_of_heq hw,eq_of_heq hu]
      exact (sample q x p z).natural _ _ _ _ h _ a g
    exact help (jump_left q x p z i e) (jump_right q x p z j v)
      (jump_heq q x p z h e v) (jump_heq q x p z g e v)
  pre := by
    intro n x p z l a i j m s h e v
    apply eq_of_heq
    exact (jump_heq q _ _ _ h e v).trans ((sameAct a (sample_nat q x p z a) _ _ _ h).trans
      (jump_heq q x p z (admissible_image a h) e v).symm)
  left := by
    intro n x p z i j k m s t r h g d u e v w
    exact transferComp h g d u (jump_left q x p z i e) (jump_left q x p z j v)
      (jump_right q x p z k w) ((stay q x p z h).1 v) (jump_heq q x p z g v w).symm
      (jump_heq q x p z d e w).symm
  right := by
    intro n x p z i j k m s t r h g d u e v w
    exact transferComp h g d u (jump_left q x p z i e) (jump_right q x p z j v)
      (jump_right q x p z k w) (jump_heq q x p z h e v).symm ((stay q x p z g).2 v)
      (jump_heq q x p z d e w).symm

lemma row_const (d : Vertex Categories.{u}) (x : N B n) {i j : Index n} {s : Mot.Flag n m}
    (h : Admissible i j s) : row (SSet.const d) x h = snd _ _ := by
  apply eq_of_heq
  apply HEq.trans (reframe_heq _ _ (ob_eq (SSet.const d) x) _ _ _ _ h)
  change HEq (d.act 0 0 _ _ (admissible_image (n.const ⦋0⦌ 0) h)) _
  apply heq_of_eq
  ext l z
  obtain ⟨α,hα⟩ := stdSimplex.objEquiv.symm.surjective z.1
  let t := imageFlag (n.const ⦋0⦌ 0) s
  have g := admissible_image (n.const ⦋0⦌ 0) h
  have k : Admissible 0 0 (t ∘ α.toOrderHom) := ⟨g.1.comp α.toOrderHom.monotone, fun b => g.2 _⟩
  have u := d.unit 0 _ _ k (LongHom.singletonFlag k) z.2
  erw [d.natural _ _ _ _ g _ α k] at u
  change (d.act 0 0 _ _ g).app _ (z.1,z.2) = z.2
  rw [← hα]
  have aq : (stdSimplex.map α).app l (stdSimplex.objEquiv.symm (𝟙 l.unop)) = stdSimplex.objEquiv.symm α := by
    apply stdSimplex.objEquiv.injective
    exact (Category.id_comp α).trans (stdSimplex.objEquiv.{u}.apply_symm_apply α).symm
  rw [← aq]
  exact u

def chooseAct {A B C D : InfinityCategory.{u}} (i j : Fin 2) (h : i ≤ j)
    (a : Family m A.val B.val) (b : Family m C.val D.val)
    (c : i = 0 → j = 1 → Family m A.val D.val) :
    Family m (side A C i).val (side B D j).val :=
  match i,j with
  | 0,0 => a
  | 0,1 => c rfl rfl
  | 1,0 => False.elim (by revert h;decide)
  | 1,1 => b

lemma chooseInv {A B C D : InfinityCategory.{u}} (i j : Fin 2) (h : i ≤ j)
    (a : Family m A.val B.val) (b : Family m C.val D.val)
    (c : i = 0 → j = 1 → Family m A.val D.val)
    (ha : CoreFamily a) (hb : CoreFamily b) (hc : ∀ e v, CoreFamily (c e v)) :
    CoreFamily (chooseAct (A:=A) (B:=B) (C:=C) (D:=D) i j h a b c) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | exact ha | exact hb | exact hc rfl rfl

lemma chooseNat {A B C D : InfinityCategory.{u}} (i j : Fin 2) (h : i ≤ j)
    (a : Family m A.val B.val) (b : Family m C.val D.val)
    (c : i = 0 → j = 1 → Family m A.val D.val)
    (a' : Family l A.val B.val) (b' : Family l C.val D.val)
    (c' : i = 0 → j = 1 → Family l A.val D.val) (f : l ⟶ m)
    (ha : a' = (stdSimplex.map f ▷ _) ≫ a) (hb : b' = (stdSimplex.map f ▷ _) ≫ b)
    (hc : ∀ e v, c' e v = (stdSimplex.map f ▷ _) ≫ c e v) :
    chooseAct (A:=A) (B:=B) (C:=C) (D:=D) i j h a' b' c' =
      (stdSimplex.map f ▷ _) ≫ chooseAct (A:=A) (B:=B) (C:=C) (D:=D) i j h a b c := by
  fin_cases i <;> fin_cases j <;> first | contradiction | exact ha | exact hb | exact hc rfl rfl

lemma chooseUnit {A C : InfinityCategory.{u}} (i : Fin 2)
    (a : Family m A.val A.val) (b : Family m C.val C.val)
    (c : i = 0 → i = 1 → Family m A.val C.val)
    (ha : ∀ x, run a x = x) (hb : ∀ x, run b x = x) :
    ∀ x, run (chooseAct (A:=A) (B:=A) (C:=C) (D:=C) i i le_rfl a b c) x = x := by
  fin_cases i <;> first | exact ha | exact hb

lemma chooseComp {A B C D E L : InfinityCategory.{u}} (i j k : Fin 2) (h : i ≤ j) (g : j ≤ k)
    (a : Family m A.val B.val) (b : Family m B.val C.val) (c : Family m A.val C.val)
    (d : Family m D.val E.val) (e : Family m E.val L.val) (f : Family m D.val L.val)
    (a' : i = 0 → j = 1 → Family m A.val E.val)
    (b' : j = 0 → k = 1 → Family m B.val L.val)
    (c' : i = 0 → k = 1 → Family m A.val L.val)
    (ha : ∀ x, run c x = run b (run a x)) (hb : ∀ x, run f x = run e (run d x))
    (hl : ∀ u v w x, run (c' u w) x = run (b' v w) (run a x))
    (hr : ∀ u v w x, run (c' u w) x = run e (run (a' u v) x)) :
    ∀ x, run (chooseAct (A:=A) (B:=C) (C:=D) (D:=L) i k (h.trans g) c f c') x =
      run (chooseAct (A:=B) (B:=C) (C:=E) (D:=L) j k g b e b')
        (run (chooseAct (A:=A) (B:=B) (C:=D) (D:=E) i j h a d a') x) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | contradiction | exact ha | exact hb | exact hl rfl rfl rfl | exact hr rfl rfl rfl

def cell (q : Cross T F G) (x : N B n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n)) : Smp n where
  ob := frame F G x p
  act i j m s h := chooseAct _ _ (p.toOrderHom.monotone (((h.2 0).2.2 (h.2 0).1).2))
    (row F x h) (row G x h) (q.val x p z h)
  inv := by
    intro i j m s h _
    apply chooseInv
    · exact reframeInv _ _ (ob_eq F x) _ _ _ _ h
    · exact reframeInv _ _ (ob_eq G x) _ _ _ _ h
    · exact q.inv x p z h
  natural := by
    intro i j m s h l a g
    apply chooseNat
    · exact reframeNat _ _ (ob_eq F x) _ _ _ _ h _ a g
    · exact reframeNat _ _ (ob_eq G x) _ _ _ _ h _ a g
    · exact fun e v => q.nat x p z h e v a g
  unit := by
    intro i m s h d
    apply chooseUnit
    · exact reframeUnit _ _ (ob_eq F x) _ _ _ h d
    · exact reframeUnit _ _ (ob_eq G x) _ _ _ h d
  comp := by
    intro i j k m s t r h g d u
    apply chooseComp
    · exact reframeComp _ _ (ob_eq F x) _ _ _ _ _ _ _ h g d u
    · exact reframeComp _ _ (ob_eq G x) _ _ _ _ _ _ _ h g d u
    · exact q.left x p z h g d u
    · exact q.right x p z h g d u

lemma cell_nat (q : Cross T F G) (x : N B n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n)) (a : l ⟶ n) :
    cell q (sub x a) (a ≫ p) (T.map a.op z) = CoherentSimplex.restrict a (cell q x p z) := by
  refine smp_ext _ _ rfl ?_
  intro i j m s h
  apply heq_of_eq
  dsimp only [cell,CoherentSimplex.restrict]
  rw [row_nat,row_nat]
  congr 1
  funext e v
  exact q.pre x p z a h e v

def write (q : Cross T F G) : Prism T F G := by
  let f : nerve B ⊗ (Δ[1] ⊗ T) ⟶ Categories.{u} :=
    { app n := ↾fun x => cell q (n := n.unop) x.1 (stdSimplex.objEquiv x.2.1) x.2.2
      naturality := by
        intro n l a
        ext z
        exact cell_nat q (n := n.unop) z.1 (stdSimplex.objEquiv z.2.1) z.2.2 a.unop }
  refine ⟨f,?_,?_⟩
  · ext n z
    change cell q (n := n.unop) z.1 (flat n.unop 0) z.2 = F.app _ z.1
    apply smp_ext _ _ (ob_eq F _).symm
    exact fun i j m s h => reframe_heq _ _ (ob_eq F _) _ _ _ _ h
  · ext n z
    change cell q (n := n.unop) z.1 (flat n.unop 1) z.2 = G.app _ z.1
    apply smp_ext _ _ (ob_eq G _).symm
    exact fun i j m s h => reframe_heq _ _ (ob_eq G _) _ _ _ _ h

lemma write_eq (q : Cross T F G) (x : N B n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n)) :
    sample (write q) x p z = cell q x p z := by
  change cell q x (stdSimplex.objEquiv.{u+1} (stdSimplex.objEquiv.symm p)) z = _
  rw [Equiv.apply_symm_apply]

lemma chooseJump {A B C D : InfinityCategory.{u}} (i j : Fin 2) (h : i ≤ j)
    (a : Family m A.val B.val) (b : Family m C.val D.val)
    (c : i = 0 → j = 1 → Family m A.val D.val) (e : i = 0) (v : j = 1) :
    HEq (chooseAct (A:=A) (B:=B) (C:=C) (D:=D) i j h a b c) (c e v) := by subst i j; rfl

lemma extract_write (q : Cross T F G) (x : N B n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n))
    {i j : Index n} {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    extract (write q) x p z h e v = q.val x p z h e v := by
  apply eq_of_heq
  apply (jump_heq (write q) x p z h e v).trans
  rw [write_eq]
  exact chooseJump _ _ _ _ _ _ e v

lemma prism_ext {q w : Prism T F G}
    (k : ∀ {n} (x : N B n) p z {i j m} {s : Mot.Flag n m} (h : Admissible i j s) e v,
      extract q x p z h e v = extract w x p z h e v) : q = w := by
  apply Subtype.ext
  ext n z
  obtain ⟨x,t,y⟩ := z
  obtain ⟨p,rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  change sample q x p y = sample w x p y
  apply smp_ext _ _ ((sample_ob q x p y).trans (sample_ob w x p y).symm)
  intro i j m s h
  have either : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases either (p.toOrderHom i) with e|e
  · rcases either (p.toOrderHom j) with v|v
    · exact ((stay q x p y h).1 v).trans ((stay w x p y h).1 v).symm
    · exact (jump_heq q x p y h e v).symm.trans ((heq_of_eq (k x p y h e v)).trans
        (jump_heq w x p y h e v))
  · exact ((stay q x p y h).2 e).trans ((stay w x p y h).2 e).symm

lemma write_read (q : Prism T F G) : write (read q) = q :=
  prism_ext (fun x p z _ _ _ _ h e v => extract_write (read q) x p z h e v)

end Split
end GeoVolumeTwo.MotMonoidal.Input

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u v
namespace GeoVolumeTwo.MotMonoidal.Input
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.Mot.MappingCore
open GeoVolumeTwo.MotYonedaFree Transport Contraction

namespace Strict
open Split GeoVolumeTwo.Mot.MappingUniversal
open GeoVolumeTwo.MotMappingPointwise.Family
open Pointwise.Comparison
set_option maxHeartbeats 400000

variable {B D : Type (u+1)} [Category.{0} B] [Category.{0} D] {T : SSet.{u+1}}
  {F G : nerve B ⟶ Categories.{u}} {F' G' : nerve D ⟶ Categories.{u}}
  {n m : SimplexCategory}

lemma row_eq (x : N B n) (y : N D n) (e : F.app (op n) x = F'.app _ y)
    {i j : Index n} {s : Mot.Flag n m} (h : Admissible i j s) :
    HEq (row F x h) (row F' y h) := by
  apply HEq.trans (reframe_heq _ _ (ob_eq F x) _ _ _ _ h)
  apply HEq.trans _ (reframe_heq _ _ (ob_eq F' y) _ _ _ _ h).symm
  rw [e]

lemma piece (q : Prism T F G) (r : Prism T F' G') (x : N B n) (y : N D n)
    (l : F.app (op n) x = F'.app _ y) (k : G.app (op n) x = G'.app _ y)
    (p : n ⟶ ⦋1⦌) (z : T.obj (op n))
    (w : ∀ {i j m} {s : Mot.Flag n m} (h : Admissible i j s) (u : p.toOrderHom i = 0)
      (v : p.toOrderHom j = 1), HEq (extract q x p z h u v) (extract r y p z h u v)) :
    sample q x p z = sample r y p z := by
  apply smp_ext
  · rw [sample_ob,sample_ob]
    have e := congrArg CoherentSimplex.ob l
    have d := congrArg CoherentSimplex.ob k
    rw [ob_eq,ob_eq] at e d
    funext i
    unfold frame
    exact congrArg₂ (fun X Y => side X Y (p.toOrderHom i)) (congrFun e i) (congrFun d i)
  intro i j m s h
  by_cases a : p.toOrderHom j = 0
  · exact ((stay q x p z h).1 a).trans ((row_eq x y l h).trans ((stay r y p z h).1 a).symm)
  by_cases b : p.toOrderHom i = 1
  · exact ((stay q x p z h).2 b).trans ((row_eq x y k h).trans ((stay r y p z h).2 b).symm)
  have u : p.toOrderHom i = 0 := by generalize p.toOrderHom i = z at b ⊢; fin_cases z <;> first | rfl | contradiction
  have v : p.toOrderHom j = 1 := by generalize p.toOrderHom j = z at a ⊢; fin_cases z <;> first | rfl | contradiction
  exact (jump_heq q x p z h u v).symm.trans ((w h u v).trans (jump_heq r y p z h u v))

abbrev atOne (n : SimplexCategory) : N Input.{u+1} n :=
  (nerve Input.{u+1}).map (n.const ⦋0⦌ 0).op one
abbrev atTip (n : SimplexCategory) : N Mark.{u} n :=
  (nerve Mark.{u}).map (n.const ⦋0⦌ 0).op tip

lemma unmark_tip : unmark.{u}.app _ tip = one := by apply nerveEquiv.injective; rfl
lemma mark_left (H : nerve Input.{u+1} ⟶ Categories.{u}) (n : SimplexCategory) :
    H.app (op n) (atOne n) = (unmark ≫ H).app (op n) (atTip n) := by
  exact congrArg (H.app (op n)) ((NatTrans.naturality_apply unmark.{u} (n.const ⦋0⦌ 0).op tip).trans (congrArg ((nerve Input.{u+1}).map (n.const ⦋0⦌ 0).op) unmark_tip)).symm
lemma mark_right (G : nerve Input.{u+1} ⟶ Categories.{u}) (n : SimplexCategory) :
    G.app (op n) (atOne n) = (SSet.const (X := nerve Mark) (G.app _ one)).app (op n) (atTip n) := by
  exact NatTrans.naturality_apply G (n.const ⦋0⦌ 0).op one

lemma transport {A C E : SSet.{u}} [A.KanComplex] [C.KanComplex] [E.Quasicategory]
    {x y x' y' : Vertex E} (e : A ≅ C) (a : A ⟶ mappingSpace x y)
    (b : C ⟶ mappingSpace x' y') (k : WeakEquivalence b) (s : x = x') (t : y = y')
    (h : a ≫ forgetEndpoints _ _ = e.hom ≫ b ≫ forgetEndpoints _ _) :
    WeakEquivalence a := by
  subst x' y'
  have := mappingKan x y
  have w : a = e.hom ≫ b := mapExt (h.trans (Category.assoc _ _ _).symm)
  rw [w]
  exact (MotKan.weakIso _).mpr ((MotKan.anodyneIso _ (anodyneExtensions.of_isIso _)).comp
    ((MotKan.weakIso _).mp k))

lemma evaluated {J C T : SSet.{u}} {F G : J ⟶ C}
    (j : Vertex J) (q : T ⟶ mappingSpace (Named F) (Named G)) :
    uncurry (q ≫ onMaps (Diagram.evaluate C j) (Named F) (Named G) ≫ forgetEndpoints _ _) =
      GeoVolumeTwo.MotMappingPointwise.Family.insert j (Δ[1] ⊗ T) ≫ (prismEquiv _ F G q).val := by
  rw [onMaps_eq,← Category.assoc,act,uncurry_natural_right,← atK]
  rfl

theorem evaluate [Categories.{u}.Quasicategory] (H G : nerve Input.{u+1} ⟶ Categories.{u})
    (e : mappingSpace (Named H) (Named G) ≅
      mappingSpace (Named (unmark ≫ H)) (Named (SSet.const (G.app _ one))))
    (w : ∀ {n : SimplexCategory} (p : n ⟶ ⦋1⦌)
      (z : (mappingSpace (Named H) (Named G)).obj (op n))
      {i j m} {s : Mot.Flag n m} (h : Admissible i j s)
      (l : p.toOrderHom i = 0) (r : p.toOrderHom j = 1),
      HEq (extract (prismEquiv _ H G (𝟙 _)) (atOne n) p z h l r)
        (extract (prismEquiv _ _ _ e.hom) (atTip n) p z h l r)) :
    WeakEquivalence (onMaps (Diagram.evaluate Categories one) (Named H) (Named G)) := by
  have := mappingKan (Named H) (Named G)
  have := mappingKan (Named (unmark ≫ H)) (Named (SSet.const (G.app _ one)))
  have ht : Limits.IsTerminal (Over.mk (𝟙 (⟨1⟩ : Input.{u+1}))) := Over.mkIdTerminal
  refine transport e _ (onMaps (Diagram.evaluate Categories tip) _ _)
    (terminal_evaluation ht (G.app _ one) (unmark ≫ H)) ?_ ?_ ?_
  · rw [evalNamed,evalNamed,NatTrans.comp_app,ConcreteCategory.comp_apply,unmark_tip]
  · rw [evalNamed,evalNamed,constVertex]
  apply uncurry_injective
  rw [← Category.id_comp (onMaps (Diagram.evaluate Categories one) _ _ ≫ _),evaluated,evaluated]
  ext m x
  exact piece _ _ _ _ (mark_left H m.unop) (mark_right G m.unop) (stdSimplex.objEquiv x.1)
    x.2 (w _ _)

end Strict
end GeoVolumeTwo.MotMonoidal.Input

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Input
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.Mot.MappingCore
open GeoVolumeTwo.MotYonedaFree Transport Contraction

namespace Split
set_option maxHeartbeats 500000
variable {n l m : SimplexCategory} {i j k : Index n}
  {T : SSet.{u+1}} {H : nerve Input.{u+1} ⟶ Categories.{u}} {d : Vertex Categories.{u}}

abbrev lower (x : N Mark.{u} n) : N Input.{u+1} n := unmark.app (op n) x
abbrev coord (x : N Mark.{u} n) (j : Index n) : Fin ((lower x).obj j).size := (x.obj j).hom 0
abbrev arrowTo {A : Input.{u+1}} (b : Fin A.size) : A ⟶ (⟨1⟩ : Input.{u+1}) :=
  (⟨fun _ => b,fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩ : Fin 1 ↪ Fin A.size)

def markAt (x : N Input.{u+1} n) (j : Index n) (c : Fin (x.obj j).size) : N Mark.{u} n where
  obj i := Over.mk (x.map (homOfLE (min_le_right i j)) ≫ arrowTo c)
  map {a b} f := Over.homMk ((sub x (cap j)).map f) (by
    change x.map _ ≫ (x.map _ ≫ _) = _
    erw [← Category.assoc,← x.map_comp];rfl)
  map_id a := by ext; exact CategoryTheory.Functor.map_id (sub x (cap j)) a
  map_comp f g := by ext; exact CategoryTheory.Functor.map_comp (sub x (cap j)) f g

lemma mark_lower (x : N Input.{u+1} n) (j : Index n) (c : Fin (x.obj j).size) :
    lower (markAt x j c) = sub x (cap j) := rfl

lemma mark_ext {x y : N Mark.{u} n} (e : lower x = lower y) (h : ∀ i, (x.obj i).hom ≍ (y.obj i).hom) :
    x = y := by
  have w (i : Index n) : x.obj i = y.obj i := by
    have l : (x.obj i).left = (y.obj i).left := congrArg (fun z => z.obj i) e
    have a := h i
    generalize x.obj i = p, y.obj i = q at l a ⊢
    cases p; cases q
    cases l; cases a; congr 1; subsingleton
  refine CategoryTheory.Functor.ext w ?_
  intro i j f
  apply (Over.forget _).map_injective
  rw [Functor.map_comp,Functor.map_comp,eqToHom_map,eqToHom_map]
  have v : ∀ z : N Input.{u+1} n, lower x = z → ∀ (a : (lower x).obj i = z.obj i)
      (b : z.obj j = (lower x).obj j),
      (lower x).map f = eqToHom a ≫ z.map f ≫ eqToHom b := by
    intro z hz a b; subst z; simp
  exact v _ e _ _

lemma mark_pre (x : N Input.{u+1} n) (a : l ⟶ n) (j : Index l)
    (c : Fin (x.obj (a.toOrderHom j)).size) :
    markAt (sub x a) j c = sub (markAt x (a.toOrderHom j) c) (cap j ≫ a) := by
  have h (i : Index l) :
      (cap (a.toOrderHom j)).toOrderHom ((cap j ≫ a).toOrderHom i) =
        a.toOrderHom ((cap j).toOrderHom i) :=
    min_eq_left (a.toOrderHom.monotone (min_le_right i j))
  apply mark_ext
  · have t : (cap j ≫ a) ≫ cap (a.toOrderHom j) = cap j ≫ a := by
      ext i : 3;exact h i
    exact congrArg (sub x) t.symm
  · intro i
    have w (r s : Index n) (f : r ⟶ a.toOrderHom j) (g : s ⟶ a.toOrderHom j) (e : s = r) :
        HEq (x.map f ≫ arrowTo c) (x.map g ≫ arrowTo c) := by
      subst s; have : f = g := Subsingleton.elim _ _;subst g;rfl
    exact w _ _ _ _ (h i)

lemma mark_above (x : N Input.{u+1} n) (u : j ≤ k) (c : Fin (x.obj k).size) :
    markAt x j (x.map (homOfLE u) c) = sub (markAt x k c) (cap j) := by
  have h (i : Index n) : (cap k).toOrderHom ((cap j).toOrderHom i) = (cap j).toOrderHom i :=
    min_eq_left ((min_le_right i j).trans u)
  apply mark_ext
  · have t : cap j ≫ cap k = cap j := by ext i : 3;exact h i
    exact congrArg (sub x) t.symm
  · intro i
    have w (r s : Index n) (f : r ⟶ j) (g : s ⟶ k) (e : s = r) :
        HEq (x.map f ≫ arrowTo (x.map (homOfLE u) c)) (x.map g ≫ arrowTo c) := by
      subst s; have : g = f ≫ homOfLE u := Subsingleton.elim _ _;subst g;rw [x.map_comp];rfl
    exact w _ _ _ _ (h i)

lemma mark_orig (x : N Mark.{u} n) (j : Index n) :
    markAt (lower x) j (coord x j) = sub x (cap j) := by
  refine mark_ext rfl ?_
  intro i
  have h := Over.w (x.map (homOfLE (min_le_right i j)))
  have e : arrowTo (coord x j) = (x.obj j).hom := by
    apply Function.Embedding.ext
    intro b; obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _;rfl
  exact heq_of_eq (by rw [← e] at h; exact h)

abbrev Marked (T : SSet.{u+1}) (H : nerve Input.{u+1} ⟶ Categories.{u})
    (d : Vertex Categories.{u}) := Cross T (unmark ≫ H) (SSet.const d)
abbrev Fam (H : nerve Input.{u+1} ⟶ Categories.{u}) (d : Vertex Categories.{u})
    (x : Input.{u+1}) (m : SimplexCategory) := Family m (Ob H x).val (d.ob 0).val

lemma admit_le {s : Mot.Flag n m} (h : Admissible i j s) : i ≤ j := ((h.2 0).2.2 (h.2 0).1).2

lemma capZero (p : n ⟶ ⦋1⦌) (e : p.toOrderHom i = 0) (j : Index n) :
    (cap j ≫ p).toOrderHom i = 0 :=
  le_antisymm ((p.toOrderHom.monotone (min_le_left i j)).trans e.le) (Fin.zero_le _)

lemma capOne (p : n ⟶ ⦋1⦌) (e : p.toOrderHom j = 1) (u : j ≤ k) :
    (cap k ≫ p).toOrderHom j = 1 := (congrArg p.toOrderHom (min_eq_left u)).trans e

lemma unchanged {s : Mot.Flag n m} (h : Admissible i j s) (u : j ≤ k) :
    imageFlag (cap k) s = s := by
  funext t
  exact (Set.image_congr (g := id) fun a ha =>
    min_eq_left (((h.2 t).2.2 ha).2.trans u)).trans (Set.image_id _)

lemma cap_agree (q : Marked T H d) (x : N Mark.{u} n) (p : n ⟶ ⦋1⦌)
    (z : T.obj (op n)) {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) (u : j ≤ k) :
    HEq (q.val (sub x (cap k)) (cap k ≫ p) (T.map (cap k).op z) h
      (capZero p e k) (capOne p v u)) (q.val x p z h e v) := by
  rw [q.pre]
  have aux {a b : Index n} {t : Mot.Flag n m} (g : Admissible a b t)
      (l : p.toOrderHom a = 0) (w : p.toOrderHom b = 1) (ha : a = i) (hb : b = j)
      (ht : t = s) : HEq (q.val x p z g l w) (q.val x p z h e v) := by subst a b t;rfl
  exact aux _ _ _ (min_eq_left ((admit_le h).trans u)) (min_eq_left u) (unchanged h u)

lemma cap_ob (H : nerve Input.{u+1} ⟶ Categories.{u}) (x : N Input.{u+1} n)
    (u : i ≤ j) (c : Fin (x.obj j).size) :
    Ob (unmark ≫ H) ((markAt x j c).obj i) = Ob H (x.obj i) := by
  have e : unmark.app (op ⦋0⦌) (nerveEquiv.symm ((markAt x j c).obj i)) =
      nerveEquiv.symm (x.obj i) := by
    apply nerveEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact congrArg x.obj (min_eq_left u)
  exact congrArg (fun a : Vertex (nerve Input.{u+1}) => (H.app _ a).ob 0) e

def take (q : Marked T H d) (x : N Input.{u+1} n) (p : n ⟶ ⦋1⦌)
    (z : T.obj (op n)) {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) (c : Fin (x.obj j).size) :
    Fam H d (x.obj i) m :=
  cast (congrArg (fun A : InfinityCategory => Family m A.val (d.ob 0).val)
    (cap_ob H x (admit_le h) c))
    (q.val (markAt x j c) (cap j ≫ p) (T.map (cap j).op z) h (capZero p e j) (capOne p v le_rfl))

lemma take_spec (q : Marked T H d) (x : N Input.{u+1} n) (p : n ⟶ ⦋1⦌)
    (z : T.obj (op n)) {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) (c : Fin (x.obj j).size) :
    HEq (take q x p z h e v c) (q.val (markAt x j c) (cap j ≫ p) (T.map (cap j).op z) h
      (capZero p e j) (capOne p v le_rfl)) := cast_heq _ _

lemma take_orig (q : Marked T H d) (x : N Mark.{u} n) (p : n ⟶ ⦋1⦌)
    (z : T.obj (op n)) {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    HEq (take q (lower x) p z h e v (coord x j)) (q.val x p z h e v) := by
  apply (take_spec q _ p z h e v _).trans
  rw [mark_orig]
  exact cap_agree q x p z h e v le_rfl

lemma take_pre (q : Marked T H d) (x : N Input.{u+1} n) (p : n ⟶ ⦋1⦌)
    (z : T.obj (op n)) (a : l ⟶ n) {i j : Index l} {s : Mot.Flag l m} (h : Admissible i j s)
    (e : (a ≫ p).toOrderHom i = 0) (v : (a ≫ p).toOrderHom j = 1)
    (c : Fin (x.obj (a.toOrderHom j)).size) :
    take q (sub x a) (a ≫ p) (T.map a.op z) h e v c =
      take q x p z (admissible_image a h) e v c := by
  apply eq_of_heq
  apply (take_spec q (sub x a) (a ≫ p) (T.map a.op z) h e v c).trans
  apply HEq.trans _ (take_spec q x p z (admissible_image a h) e v c).symm
  have t : (cap j ≫ a) ≫ cap (a.toOrderHom j) = cap j ≫ a := by
    ext b : 3
    exact min_eq_left (a.toOrderHom.monotone (min_le_right b j))
  have lq : (cap j ≫ a) ≫ (cap (a.toOrderHom j) ≫ p) = cap j ≫ (a ≫ p) := by
    rw [← Category.assoc,t,Category.assoc]
  have r : T.map (cap j ≫ a).op (T.map (cap (a.toOrderHom j)).op z) =
      T.map (cap j).op (T.map a.op z) := by
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,← op_comp,t,op_comp,
      CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]
  have h1 := cap_agree q (sub (markAt x (a.toOrderHom j) c) a) (a ≫ cap (a.toOrderHom j) ≫ p)
    (T.map a.op (T.map (cap (a.toOrderHom j)).op z)) h (capZero p e _) (capOne p v le_rfl) le_rfl
  have aux := q.pre (markAt x (a.toOrderHom j) c) (cap (a.toOrderHom j) ≫ p)
    (T.map (cap (a.toOrderHom j)).op z) a h (capZero p e _) (capOne p v le_rfl)
  apply HEq.trans _ (h1.trans (heq_of_eq aux))
  rw [mark_pre]
  have r' : T.map (cap j).op (T.map a.op (T.map (cap (a.toOrderHom j)).op z)) =
      T.map (cap j).op (T.map a.op z) := by
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,← op_comp]; exact r
  rw [r']
  have aux2 (a₀ b : l ⟶ ⦋1⦌) (t : a₀ = b) (y : N Mark.{u} l) (ea : _) (va : _) (eb : _) (vb : _) :
      HEq (q.val y a₀ (T.map (cap j).op (T.map a.op z)) h ea va) (q.val y b (T.map (cap j).op (T.map a.op z)) h eb vb) := by subst b; rfl
  exact aux2 _ _ lq.symm _ _ _ _ _

lemma take_later (q : Marked T H d) (x : N Input.{u+1} n) (p : n ⟶ ⦋1⦌)
    (z : T.obj (op n)) {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1)
    (u : j ≤ k) (c : Fin (x.obj k).size) :
    HEq (take q x p z h e v (x.map (homOfLE u) c))
      (q.val (markAt x k c) (cap k ≫ p) (T.map (cap k).op z) h (capZero p e k) (capOne p v u)) := by
  apply (take_spec q x p z h e v _).trans
  apply HEq.trans _ (cap_agree q (markAt x k c) (cap k ≫ p) (T.map (cap k).op z) h
    (capZero p e k) (capOne p v u) le_rfl)
  have t : cap j ≫ cap k = cap j := by
    ext a : 3;exact min_eq_left ((min_le_right a j).trans u)
  have r : T.map (cap j).op (T.map (cap k).op z) = T.map (cap j).op z := by
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,← op_comp,t]
  have aux (a b : n ⟶ ⦋1⦌) (t : a = b) (y : N Mark.{u} n) (ea : _) (va : _) (eb : _) (vb : _) :
      HEq (q.val y a (T.map (cap j).op z) h ea va) (q.val y b (T.map (cap j).op z) h eb vb) := by
    subst b; rfl
  rw [mark_above,r]
  exact aux _ _ (by rw [← Category.assoc,t]) _ _ _ _ _

lemma take_inv (q : Marked T H d) (x : N Input.{u+1} n) (p : n ⟶ ⦋1⦌)
    (z : T.obj (op n)) {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) (c : Fin (x.obj j).size) :
    CoreFamily (take q x p z h e v c) := by
  have t {a b : InfinityCategory.{u}} (e : a = b)
      {f : Family m a.val (d.ob 0).val} {g : Family m b.val (d.ob 0).val} :
      HEq f g → CoreFamily g → CoreFamily f := by subst b;intro u;rw [eq_of_heq u];exact id
  exact t (cap_ob H x (admit_le h) c).symm (take_spec q x p z h e v c) (q.inv _ _ _ _ _ _)

lemma take_nat (q : Marked T H d) (x : N Input.{u+1} n) (p : n ⟶ ⦋1⦌)
    (z : T.obj (op n)) {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) (c : Fin (x.obj j).size)
    (a : l ⟶ m) (g : Admissible i j (s ∘ a.toOrderHom)) :
    take q x p z g e v c = (stdSimplex.map a ▷ _) ≫ take q x p z h e v c := by
  have t {A B : InfinityCategory.{u}} (e : A = B)
      {f : Family m A.val (d.ob 0).val} {f' : Family m B.val (d.ob 0).val}
      {r : Family l A.val (d.ob 0).val} {r' : Family l B.val (d.ob 0).val} :
      HEq f f' → HEq r r' → r' = (stdSimplex.map a ▷ _) ≫ f' → r = (stdSimplex.map a ▷ _) ≫ f := by
    subst B;intro u w;rw [eq_of_heq u,eq_of_heq w];exact id
  exact t (cap_ob H x (admit_le h) c).symm (take_spec q x p z h e v c)
    (take_spec q x p z g e v c) (q.nat _ _ _ _ _ _ a g)

lemma row_cap (x : N Input.{u+1} n) {s : Mot.Flag n m} (h : Admissible i j s)
    (u : j ≤ k) : HEq (row H x h) (row H (sub x (cap k)) h) := by
  rw [row_nat]
  have aux {a b : Index n} {t : Mot.Flag n m} (g : Admissible a b t)
      (ha : a = i) (hb : b = j) (ht : t = s) : HEq (row H x h) (row H x g) := by subst a b t;rfl
  exact aux _ (min_eq_left ((admit_le h).trans u)) (min_eq_left u) (unchanged h u)

lemma take_left (q : Marked T H d) (x : N Input.{u+1} n) (p : n ⟶ ⦋1⦌)
    (z : T.obj (op n)) {s t r : Mot.Flag n m} (h : Admissible i j s) (g : Admissible j k t)
    (f : Admissible i k r) (u : ∀ b, r b = s b ∪ t b) (e : p.toOrderHom i = 0)
    (v : p.toOrderHom j = 0) (w : p.toOrderHom k = 1) (c : Fin (x.obj k).size) :
    ∀ y, run (take q x p z f e w c) y = run (take q x p z g v w c) (run (row H x h) y) := by
  have aux {A B A' B' : InfinityCategory.{u}} (e : A = A') (v : B = B')
      {a : Family m A.val B.val} {b : Family m B.val (d.ob 0).val} {l : Family m A.val (d.ob 0).val}
      {a' : Family m A'.val B'.val} {b' : Family m B'.val (d.ob 0).val} {l' : Family m A'.val (d.ob 0).val} :
      HEq a a' → HEq b b' → HEq l l' → (∀ y, run l' y = run b' (run a' y)) →
        ∀ y, run l y = run b (run a y) := by
    subst A' B';intro u v w;rw [eq_of_heq u,eq_of_heq v,eq_of_heq w];exact id
  apply aux (cap_ob H x (admit_le f) c).symm (cap_ob H x (admit_le g) c).symm
    (a' := row (unmark ≫ H) (markAt x k c) h)
    _ (take_spec q x p z g v w c) (take_spec q x p z f e w c)
  · exact q.left _ _ _ h g f u _ _ _
  · apply HEq.trans (row_cap (H:=H) x h (admit_le g))
    exact Strict.row_eq (sub x (cap k)) (markAt x k c) (F:=H) (F':=unmark ≫ H) rfl h

lemma take_right (q : Marked T H d) (x : N Input.{u+1} n) (p : n ⟶ ⦋1⦌)
    (z : T.obj (op n)) {s t r : Mot.Flag n m} (h : Admissible i j s) (g : Admissible j k t)
    (f : Admissible i k r) (u : ∀ b, r b = s b ∪ t b) (e : p.toOrderHom i = 0)
    (v : p.toOrderHom j = 1) (w : p.toOrderHom k = 1) (c : Fin (x.obj k).size) :
    ∀ y, run (take q x p z f e w c) y = run (take q x p z h e v (x.map (homOfLE (admit_le g)) c)) y := by
  have h' := q.right (markAt x k c) (cap k ≫ p) (T.map (cap k).op z) h g f u
    (capZero p e k) (capOne p v (admit_le g)) (capOne p w le_rfl)
  rw [row_const] at h'
  have aux {A B : InfinityCategory.{u}} (e : A = B)
      {a b : Family m A.val (d.ob 0).val} {a' b' : Family m B.val (d.ob 0).val} :
      HEq a a' → HEq b b' → (∀ y, run a' y = run b' y) → ∀ y, run a y = run b y := by
    subst B;intro u v;rw [eq_of_heq u,eq_of_heq v];exact id
  exact aux (cap_ob H x (admit_le f) c).symm (take_spec q x p z f e w c)
    (take_later q x p z h e v (admit_le g) c) h'

abbrev P (d : Vertex Categories.{u}) := powers (d.ob 0).val (d.ob 0).property
abbrev Whole (T : SSet.{u+1}) (H : nerve Input.{u+1} ⟶ Categories.{u})
    (d : Vertex Categories.{u}) := Cross T H (P d)

lemma row_power (d : Vertex Categories.{u}) (x : N Input.{u+1} n)
    {s : Mot.Flag n m} (h : Admissible i j s) :
    row (P d) x h = snd _ _ ≫ project (d.ob 0).val (x.map (homOfLE (admit_le h))) := by
  exact eq_of_heq (reframe_heq _ _ (ob_eq (P d) x) _ _ _ _ h)

def gather {A K : SSet.{u}} {a : ℕ} (f : Fin a → (A ⟶ K)) : A ⟶ power K a where
  app m := ↾fun z c => (f c).app _ z
  naturality := by intro n l i; ext z; funext c;exact NatTrans.naturality_apply (f c) i z

def join (q : Marked T H d) : Whole T H d where
  val x p z _ _ _ _ h e v := gather (take q x p z h e v)
  inv := by
    intro n x p z i j m s h e v a y
    have : (d.ob 0).val.Quasicategory := (d.ob 0).property
    apply powerGood (K:=(d.ob 0).val)
    exact fun c => take_inv q x p z h e v c a y
  nat := by
    intro n x p z i j m s h e v l a g
    ext k y;funext c
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (take_nat q x p z h e v c a g) k) y
  pre := by
    intro n x p z l a i j m s h e v
    exact congrArg gather (funext fun c => take_pre q x p z a h e v c)
  left := by
    intro n x p z i j k m s t r h g f u e v w y
    funext c
    exact take_left q x p z h g f u e v w c y
  right := by
    intro n x p z i j k m s t r h g f u e v w y
    rw [row_power]
    funext c
    exact take_right q x p z h g f u e v w c y

def split (q : Whole T H d) : Marked T H d where
  val x p z _ j _ _ h e v := q.val (lower x) p z h e v ≫ TestEdge.coordinate _ (coord x j)
  inv := by
    intro n x p z i j m s h e v a y
    exact good_map (TestEdge.coordinate _ (coord x j)) (q.inv (lower x) p z h e v a y)
  nat := by
    intro n x p z i j m s h e v l a g
    rw [q.nat _ _ _ h e v a g];rfl
  pre := by
    intro n x p z l a i j m s h e v
    exact congrArg (· ≫ TestEdge.coordinate _ (coord (sub x a) j)) (q.pre (lower x) p z a h e v)
  left := by
    intro n x p z i j k m s t r h g f u e v w y
    have eq : row (unmark ≫ H) x h = row H (lower x) h :=
      eq_of_heq (Strict.row_eq x (lower x) (F:=unmark ≫ H) (F':=H) rfl h)
    rw [eq]
    exact congrFun (q.left (lower x) p z h g f u e v w y) (coord x k)
  right := by
    intro n x p z i j k m s t r h g f u e v w y
    rw [row_const]
    have eq := q.right (lower x) p z h g f u e v w y
    rw [row_power] at eq
    have l : (lower x).map (homOfLE (admit_le g)) (coord x k) = coord x j :=
      congrArg (fun r : (x.obj j).left ⟶ (⟨1⟩ : Input.{u+1}) => r 0) (Over.w (x.map (homOfLE (admit_le g))))
    have a := congrFun eq (coord x k)
    change _ = run (q.val (lower x) p z h e v) y
      ((lower x).map (homOfLE (admit_le g)) (coord x k)) at a
    rw [l] at a
    exact a

lemma cross_ext {B : Type (u+1)} [Category.{0} B] {F G : nerve B ⟶ Categories.{u}}
    {q w : Cross T F G}
    (k : ∀ {n} (x : N B n) p z {i j m} {s : Mot.Flag n m} (h : Admissible i j s) e v,
      q.val x p z h e v = w.val x p z h e v) : q = w := by
  cases q; cases w;congr 1
  funext n x p z i j m s h e v;exact k x p z h e v

lemma read_write {B : Type (u+1)} [Category.{0} B] {F G : nerve B ⟶ Categories.{u}}
    (q : Cross T F G) : read (write q) = q := by
  apply cross_ext;intro n x p z i j m s h e v; exact extract_write q x p z h e v

lemma split_join (q : Marked T H d) : split (join q) = q := by
  apply cross_ext;intro n x p z i j m s h e v
  exact eq_of_heq (take_orig q x p z h e v)

lemma split_inj {q w : Whole T H d} (b : split q = split w) : q = w := by
  apply cross_ext;intro n x p z i j m s h e v
  ext l y; funext c
  have t := congrArg (fun a : Marked T H d => a.val (markAt x j c) (cap j ≫ p)
    (T.map (cap j).op z) h (capZero p e j) (capOne p v le_rfl)) b
  change q.val (sub x (cap j)) _ _ h _ _ ≫ TestEdge.coordinate _ (coord (markAt x j c) j) =
    w.val (sub x (cap j)) _ _ h _ _ ≫ TestEdge.coordinate _ (coord (markAt x j c) j) at t
  rw [q.pre,w.pre] at t
  have help (a b : Index n) (r : Mot.Flag n m) (f : b ⟶ j)
      (g : Admissible a b r) (ea : p.toOrderHom a = 0) (eb : p.toOrderHom b = 1)
      (l : a = i) (m : b = j) (t : r = s)
      (eq : q.val x p z g ea eb ≫ TestEdge.coordinate _ (x.map f c) =
        w.val x p z g ea eb ≫ TestEdge.coordinate _ (x.map f c)) :
      q.val x p z h e v ≫ TestEdge.coordinate _ c = w.val x p z h e v ≫ TestEdge.coordinate _ c := by
    subst a b r
    have : f = 𝟙 j := Subsingleton.elim _ _
    rw [this,x.map_id] at eq
    exact eq
  have lq := help _ _ _ (homOfLE (min_le_right j j)) (admissible_image (cap j) h)
    (capZero p e j) (capOne p v le_rfl) (min_eq_left (admit_le h)) (min_eq_left le_rfl)
    (unchanged h le_rfl) t
  exact ConcreteCategory.congr_hom (NatTrans.congr_app lq l) y

lemma join_split (q : Whole T H d) : join (split q) = q := split_inj (split_join (split q))

abbrev Maps {B : Type (u+1)} [Category.{0} B] (F G : nerve B ⟶ Categories.{u}) :=
  mappingSpace (Named F) (Named G)
variable {B : Type (u+1)} [Category.{0} B] {F G : nerve B ⟶ Categories.{u}} {U : SSet.{u+1}}

def cells (a : T ⟶ Maps F G) := read (prismEquiv T F G a)
def ofCells (q : Cross T F G) := (prismEquiv T F G).symm (write q)
lemma cells_ofCells (q : Cross T F G) : cells (ofCells q) = q := by
  rw [cells,ofCells,Equiv.apply_symm_apply,read_write]
lemma ofCells_cells (a : T ⟶ Maps F G) : ofCells (cells a) = a := by
  rw [cells,ofCells,write_read,Equiv.symm_apply_apply]

lemma cells_inj {a b : T ⟶ Maps F G} (e : cells a = cells b) : a = b := by
  rw [← ofCells_cells a,← ofCells_cells b,e]

lemma cells_nat (a : T ⟶ Maps F G) (b : U ⟶ T) (x : N B n) (p : n ⟶ ⦋1⦌)
    (z : U.obj (op n)) {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    (cells (b ≫ a)).val x p z h e v = (cells a).val x p (b.app _ z) h e v := by
  have t : (prismEquiv U F G (b ≫ a)).val =
      (nerve B ◁ (Δ[1] ◁ b)) ≫ (prismEquiv T F G a).val := by
    change uncurry (uncurry (b ≫ (a ≫ second _ _))) = _ ≫ uncurry (uncurry (a ≫ second _ _))
    rw [uncurry_natural_left,uncurry_natural_left]
  apply eq_of_heq
  apply (jump_heq (prismEquiv U F G (b ≫ a)) x p z h e v).trans
  apply HEq.trans _ (jump_heq (prismEquiv T F G a) x p (b.app _ z) h e v).symm
  unfold sample
  rw [t]
  rfl

abbrev Target (H : nerve Input.{u+1} ⟶ Categories.{u}) (d : Vertex Categories.{u}) :=
  Maps (unmark ≫ H) (SSet.const d)

def forward (H : nerve Input.{u+1} ⟶ Categories.{u}) (d : Vertex Categories.{u}) :
    Maps H (P d) ⟶ Target H d := ofCells (split (d:=d) (cells (𝟙 _)))

lemma forward_nat (a : T ⟶ Maps H (P d)) : cells (a ≫ forward H d) = split (d:=d) (cells a) := by
  apply cross_ext
  intro n x p z i j m s h e v
  rw [cells_nat,forward,cells_ofCells]
  change (cells (𝟙 (Maps H (P d)))).val (lower x) p (a.app _ z) h e v ≫
    TestEdge.coordinate _ (coord x j) = _
  rw [← cells_nat,Category.comp_id];rfl

def coreIso (H : nerve Input.{u+1} ⟶ Categories.{u}) (d : Vertex Categories.{u}) :
    Maps H (P d) ≅ Target H d where
  hom := forward H d
  inv := ofCells (join (d:=d) (H:=H) (cells (𝟙 _)))
  inv_hom_id := by
    apply cells_inj
    rw [forward_nat,cells_ofCells,split_join]
  hom_inv_id := by
    apply cells_inj
    apply split_inj (d:=d)
    have he : ofCells (join (d:=d) (H:=H) (cells (𝟙 (Target H d)))) ≫ forward H d = 𝟙 _ := by
      apply cells_inj
      rw [forward_nat,cells_ofCells,split_join]
    rw [← forward_nat,← forward_nat,Category.assoc,he,Category.comp_id,Category.id_comp]

lemma inv_cells (a : T ⟶ Target H d) :
    split (d:=d) (cells (a ≫ (coreIso H d).inv)) = cells a := by
  rw [← forward_nat]
  change cells ((a ≫ (coreIso H d).inv) ≫ (coreIso H d).hom) = _
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]

end Split

abbrev splitIso (H : nerve Input.{u+1} ⟶ Categories.{u}) (d : Vertex Categories.{u}) :
    mappingSpace (Named H) (Named (powers (d.ob 0).val (d.ob 0).property)) ≅
      mappingSpace (Named (unmark ≫ H)) (Named (SSet.const d)) := Split.coreIso H d

open Split
lemma split_component {T : SSet.{u+1}} {H : nerve Input.{u+1} ⟶ Categories.{u}} {d : Vertex Categories.{u}}
    (a : T ⟶ Target H d) {n : SimplexCategory} (x : N Mark.{u} n) (p : n ⟶ ⦋1⦌)
    (z : T.obj (op n)) {i j : Index n} {m : SimplexCategory} {s : Mot.Flag n m}
    (h : Admissible i j s) (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    extract (prismEquiv _ _ _ (a ≫ (splitIso H d).inv)) (lower x) p z h e v ≫
      TestEdge.coordinate _ (coord x j) = extract (prismEquiv _ _ _ a) x p z h e v :=
  congrArg (fun q : Marked T H d => q.val x p z h e v) (inv_cells a)

end GeoVolumeTwo.MotMonoidal.Input

end

/-!
## Comma categories and their active subcategories

The category of elements agrees with the nerve of an ordinary comma
category. Removing inputs mapped to the basepoint gives a deformation
retraction that is stationary on the full subcategory of active maps.
-/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Input
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.MotYonedaFree Transport MappingUniversal Pointwise.Comparison

namespace ArrowNerve
variable {A D : Type u} [Category.{0} A] [Category.{0} D] {F : A ⥤ D} {q : D} {X : SSet.{u}}

def endObj (a : CostructuredArrow F q) : Fin 2 → D
  | 0 => F.obj a.left
  | 1 => q

def step {a b : CostructuredArrow F q} (f : a ⟶ b) (i j : Fin 2) (h : i ≤ j) :
    endObj a i ⟶ endObj b j :=
  match i,j with
  | 0,0 => F.map f.left
  | 0,1 => a.hom
  | 1,1 => 𝟙 q
  | 1,0 => False.elim (by revert h; decide)

lemma step_id (a : CostructuredArrow F q) (i : Fin 2) : step (𝟙 a) i i le_rfl = 𝟙 _ := by
  fin_cases i
  · exact F.map_id _
  · rfl

lemma step_comp {a b c : CostructuredArrow F q} (f : a ⟶ b) (g : b ⟶ c)
    (i j k : Fin 2) (h : i ≤ j) (u : j ≤ k) :
    step (f ≫ g) i k (h.trans u) = step f i j h ≫ step g j k u := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | contradiction
    | exact F.map_comp _ _
    | exact (CostructuredArrow.w f).symm
    | exact (Category.comp_id _).symm

def path {m : SimplexCategory} (t : m ⟶ ⦋1⦌) (p : ComposableArrows (CostructuredArrow F q) m.len) :
    ComposableArrows D m.len where
  obj i := endObj (p.obj i) (t.toOrderHom i)
  map {i j} f := step (p.map f) _ _ (t.toOrderHom.monotone (leOfHom f))
  map_id i := by rw [p.map_id,step_id]
  map_comp f g := by rw [p.map_comp,step_comp]

def prism (F : A ⥤ D) (q : D) : Δ[1] ⊗ nerve (CostructuredArrow F q) ⟶ nerve D where
  app n := ↾fun z => path (m := n.unop) (stdSimplex.objEquiv z.1) z.2
  naturality _ _ _ := rfl

abbrev forget (F : A ⥤ D) (q : D) := nerveMap (CostructuredArrow.proj F q)

def send (F : A ⥤ D) (x : Vertex (nerve D)) :
    nerve (CostructuredArrow F (nerveEquiv x)) ⟶ elements (nerveMap F) x :=
  pack (forget F _) (curry (prism F _)) (by rw [src,← end_uncurry,uncurry_curry]; rfl)
    (by
      rw [tgt,← end_uncurry,uncurry_curry,comp_const]
      obtain ⟨q,rfl⟩ := nerveEquiv.symm.surjective x
      rfl)

abbrev I := (Δ[1] : SSet.{u})
abbrev jump : I _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
abbrev atTime (r : Fin 2) (m : SimplexCategoryᵒᵖ) := stdSimplex.const.{u} 1 r m

section
variable {f : X ⟶ nerve D} {L : I ⊗ X ⟶ nerve D} {x : Vertex (nerve D)}
  (s : MappingCore.atEnd 0 X ≫ L = f) (t : MappingCore.atEnd 1 X ≫ L = SSet.const x)

lemma line_face {n : ℕ} (i : Fin (n+2)) {C : SSet.{u}} (g : I ⊗ X ⟶ C) (a : I _⦋n+1⦌) (b : X _⦋n+1⦌)
    (d : I _⦋n⦌) (hd : I.δ i a = d) :
    C.δ i (g.app _ (a,b)) = g.app _ (d,X.δ i b) := by
  erw [← SSet.δ_naturality_apply g]
  exact congrArg (fun z => g.app _ (z,X.δ i b)) hd

def cross (s : MappingCore.atEnd 0 X ≫ L = f) (t : MappingCore.atEnd 1 X ≫ L = SSet.const x)
    (a : X _⦋1⦌) : SSet.Edge (f.app _ (X.δ 1 a)) x :=
  .mk (L.app _ (jump,a))
    (by
      erw [line_face (n := 0) 1 L _ _ (atTime 0 _) (by apply stdSimplex.objEquiv.injective; decide)]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app s _) (X.δ 1 a))
    (by
      erw [line_face (n := 0) 0 L _ _ (atTime 1 _) (by apply stdSimplex.objEquiv.injective; decide)]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app t _) (X.δ 0 a)).trans (constVertex _ _))

def vertical (s : MappingCore.atEnd 0 X ≫ L = f) (t : MappingCore.atEnd 1 X ≫ L = SSet.const x)
    (a : Vertex X) : SSet.Edge (f.app _ a) x :=
  .mk (L.app _ (jump,X.σ 0 a))
    (by
      erw [line_face (n := 0) 1 L _ _ (atTime 0 _) (by apply stdSimplex.objEquiv.injective; decide)]

      erw [δ_comp_σ_succ_apply 0]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app s _) a)
    (by
      erw [line_face (n := 0) 0 L _ _ (atTime 1 _) (by apply stdSimplex.objEquiv.injective; decide)]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app t _) (X.δ 0 (X.σ 0 a))).trans (constVertex _ _))

include s t in
lemma cross_eq (a : X _⦋1⦌) : cross s t a = vertical s t (X.δ 1 a) := by
  have e : (vertical s t (X.δ 1 a)).CompStruct (SSet.Edge.id x) (cross s t a) := by
    refine .mk (L.app _ (I.σ 1 jump,X.σ 0 a)) ?_ ?_ ?_
    · erw [line_face (n := 1) 2 L _ _ (jump) (by apply stdSimplex.objEquiv.injective; decide)]
      have d : X.δ 2 (X.σ 0 a) = X.σ 0 (X.δ 1 a) :=
        δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) a

      rw [d]; rfl
    · erw [line_face (n := 1) 0 L _ _ (atTime 1 _) (by apply stdSimplex.objEquiv.injective; decide)]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app t _) (X.δ 0 (X.σ 0 a))).trans ?_
      exact congrArg (fun u : ⦋1⦌ ⟶ ⦋0⦌ => (nerve D).map u.op x)
        (show SimplexCategory.const _ _ 0 = SimplexCategory.σ 0 by decide)
    · erw [line_face (n := 1) 1 L _ _ (jump) (by apply stdSimplex.objEquiv.injective; decide)]
      have d : X.δ 1 (X.σ 0 a) = a := δ_comp_σ_succ_apply 0 a

      rw [d]; rfl
  apply nerve.homEquiv.injective
  erw [← nerve.homEquiv_comp e,nerve.homEquiv_id,Category.comp_id]

include s t in
lemma commutes (a : X _⦋1⦌) :
    nerve.homEquiv ((SSet.Edge.mk' a).map f) ≫ nerve.homEquiv (vertical s t (X.δ 0 a)) =
      nerve.homEquiv (vertical s t (X.δ 1 a)) := by
  rw [← cross_eq s t a]
  apply nerve.homEquiv_comp
  refine .mk (L.app _ (I.σ 0 jump,X.σ 1 a)) ?_ ?_ ?_
  · erw [line_face (n := 1) 2 L _ _ (atTime 0 _) (by apply stdSimplex.objEquiv.injective; decide)]
    have d : X.δ 2 (X.σ 1 a) = a := δ_comp_σ_succ_apply 1 a

    rw [d]; exact ConcreteCategory.congr_hom (NatTrans.congr_app s _) a
  · erw [line_face (n := 1) 0 L _ _ (jump) (by apply stdSimplex.objEquiv.injective; decide)]
    have d : X.δ 0 (X.σ 1 a) = X.σ 0 (X.δ 0 a) :=
      δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) a

    rw [d]; rfl
  · erw [line_face (n := 1) 1 L _ _ (jump) (by apply stdSimplex.objEquiv.injective; decide)]
    have d : X.δ 1 (X.σ 1 a) = a := δ_comp_σ_self_apply 1 a

    rw [d]; rfl

end

/-- Restriction to vertices and edges detects a map into an ordinary nerve. -/
lemma nerve_ext {f g : X ⟶ nerve D} (h : ∀ y : X _⦋1⦌, f.app _ y = g.app _ y) : f = g := by
  have p (x : Vertex X) : f.app _ x = g.app _ x := by
    have e := congrArg ((nerve D).δ 0) (h (X.σ 0 x))
    rw [← δ_naturality_apply,← δ_naturality_apply] at e
    have w : X.δ 0 (X.σ 0 x) = x := δ_comp_σ_self_apply 0 x
    rw [w] at e
    exact e
  have edge {U V : ComposableArrows D 1} (e : U = V)
      (a : U.left = V.left) (b : V.right = U.right) :
      U.hom = eqToHom a ≫ V.hom ≫ eqToHom b := by subst V; simp
  ext m y
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro i
    let u := SimplexCategory.const ⦋0⦌ m.unop i
    exact congrArg (fun z : ComposableArrows D 0 => z.obj 0)
      (((NatTrans.naturality_apply f u.op y).symm.trans (p _)).trans (NatTrans.naturality_apply g u.op y))
  · intro i j u
    let v := SimplexCategory.mkOfLe i j (leOfHom u)
    have e := ((NatTrans.naturality_apply f v.op y).symm.trans (h _)).trans
      (NatTrans.naturality_apply g v.op y)
    apply edge e

lemma three (z : I _⦋1⦌) : z = atTime 0 _ ∨ z = jump ∨ z = atTime 1 _ := by
  have p := (stdSimplex.asOrderHom z).monotone (show (0 : Fin 2) ≤ 1 by decide)
  generalize h : stdSimplex.asOrderHom z 0 = i at p
  generalize k : stdSimplex.asOrderHom z 1 = j at p
  fin_cases i <;> fin_cases j
  · left; apply stdSimplex.ext; intro i; fin_cases i <;> assumption
  · right; left; apply stdSimplex.ext; intro i; fin_cases i <;> assumption
  · contradiction
  · right; right; apply stdSimplex.ext; intro i; fin_cases i <;> assumption

lemma line_ext {f : X ⟶ nerve D} {L L' : I ⊗ X ⟶ nerve D} {x : Vertex (nerve D)}
    (s : MappingCore.atEnd 0 X ≫ L = f) (t : MappingCore.atEnd 1 X ≫ L = SSet.const x)
    (s' : MappingCore.atEnd 0 X ≫ L' = f) (t' : MappingCore.atEnd 1 X ≫ L' = SSet.const x)
    (w : ∀ y : Vertex X, L.app _ (jump,X.σ 0 y) = L'.app _ (jump,X.σ 0 y)) :
    L = L' := by
  apply nerve_ext
  rintro ⟨z,a⟩
  rcases three z with rfl|rfl|rfl
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (s.trans s'.symm) _) a
  · change (cross s t a).edge = (cross s' t' a).edge
    rw [cross_eq,cross_eq]
    exact w _
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (t.trans t'.symm) _) a

section
variable {n : ℕ} {x : Vertex (nerve D)} (p : ComposableArrows A n) {L : I ⊗ Δ[n] ⟶ nerve D}
  (s : MappingCore.atEnd 0 Δ[n] ≫ L = SSet.yonedaEquiv.symm p ≫ nerveMap F)
  (t : MappingCore.atEnd 1 Δ[n] ≫ L = SSet.const x)

abbrev vertex (i : Fin (n+1)) : Vertex (Δ[n] : SSet.{u}) := stdSimplex.objEquiv.symm (SimplexCategory.const _ _ i)

include s t in
def component (i : Fin (n+1)) : F.obj (p.obj i) ⟶ nerveEquiv x :=
  nerve.homEquiv (vertical s t (vertex i))

include s t in
lemma compat {i j : Fin (n+1)} (u : i ⟶ j) : F.map (p.map u) ≫ component p s t j = component p s t i := by
  let a : (Δ[n] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe i j (leOfHom u))
  have e := commutes s t a
  have a₀ : (Δ[n] : SSet.{u}).δ 0 a = vertex j := by
    apply stdSimplex.ext; intro k; fin_cases k; rfl
  have a₁ : (Δ[n] : SSet.{u}).δ 1 a = vertex i := by
    apply stdSimplex.ext; intro k; fin_cases k; rfl
  have P : ∀ y z : Vertex (Δ[n] : SSet.{u}), (Δ[n] : SSet.{u}).δ 1 a = y →
      (Δ[n] : SSet.{u}).δ 0 a = z →
      ∀ w : SSet.Edge ((SSet.yonedaEquiv.symm p ≫ nerveMap F).app _ y)
        ((SSet.yonedaEquiv.symm p ≫ nerveMap F).app _ z),
      w.edge = (SSet.yonedaEquiv.symm p ≫ nerveMap F).app _ a →
      nerve.homEquiv w ≫ nerve.homEquiv (vertical s t z) = nerve.homEquiv (vertical s t y) := by
    rintro y z rfl rfl w hw
    rw [show w = ((SSet.Edge.mk' a).map (SSet.yonedaEquiv.symm p ≫ nerveMap F)) from Edge.ext hw]
    exact e
  let w : SSet.Edge ((SSet.yonedaEquiv.symm p ≫ nerveMap F).app _ (vertex i))
        ((SSet.yonedaEquiv.symm p ≫ nerveMap F).app _ (vertex j)) := .mk
    (ComposableArrows.mk₁ (F.map (p.map u))) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  have e' := P _ _ a₁ a₀ w (ComposableArrows.mk₁_hom ((SSet.yonedaEquiv.symm p ≫ nerveMap F).app _ a))
  have d : nerve.homEquiv w = F.map (p.map u) := by
    change eqToHom (show F.obj (p.obj i) = F.obj (p.obj i) from rfl) ≫ F.map (p.map u) ≫ eqToHom rfl = _
    simp
  rw [d] at e'
  exact e'

end

section
variable {n : ℕ} {x : Vertex (nerve D)} (p : ComposableArrows A n) {L : I ⊗ Δ[n] ⟶ nerve D}
  (s : MappingCore.atEnd 0 Δ[n] ≫ L = SSet.yonedaEquiv.symm p ≫ nerveMap F)
  (t : MappingCore.atEnd 1 Δ[n] ≫ L = SSet.const x)

include s t in
def liftSimplex : ComposableArrows (CostructuredArrow F (nerveEquiv x)) n where
  obj i := CostructuredArrow.mk (component p s t i)
  map f := CostructuredArrow.homMk (p.map f) (compat p s t f)
  map_id i := CostructuredArrow.hom_ext _ _ (p.map_id i)
  map_comp f g := CostructuredArrow.hom_ext _ _ (p.map_comp f g)

def along (p : ComposableArrows (CostructuredArrow F q) n) :=
  (I ◁ SSet.yonedaEquiv.symm p) ≫ prism F q

lemma along_vertical (p : ComposableArrows (CostructuredArrow F q) n) (i : Fin (n+1)) :
    (along p).app _ (jump,(Δ[n] : SSet.{u}).σ 0 (vertex i)) =
      ComposableArrows.mk₁ (p.obj i).hom :=
  (ComposableArrows.mk₁_hom ((along p).app _ (jump,(Δ[n] : SSet.{u}).σ 0 (vertex i)))).symm

include s t in
lemma along_lift : along (liftSimplex p s t) = L := by
  have u : MappingCore.atEnd 0 Δ[n] ≫ along (liftSimplex p s t) =
      SSet.yonedaEquiv.symm p ≫ nerveMap F := rfl
  have v : MappingCore.atEnd 1 Δ[n] ≫ along (liftSimplex p s t) = SSet.const x := by
    ext m y
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro i; rfl
    · intro i j g
      change 𝟙 _ = eqToHom (show nerveEquiv x = nerveEquiv x from rfl) ≫
        x.map (𝟙 0) ≫ eqToHom rfl
      erw [CategoryTheory.Functor.map_id,eqToHom_refl,Category.comp_id,Category.id_comp]
      rfl
  apply line_ext u v s t
  intro y
  obtain ⟨i,rfl⟩ : ∃ i, y = vertex i :=
    ⟨stdSimplex.obj₀Equiv y,stdSimplex.obj₀Equiv.injective rfl⟩
  rw [along_vertical]
  exact (nerve.mk₁_homEquiv_apply (vertical s t (vertex i))).trans (ComposableArrows.mk₁_hom _)

lemma surjective (F : A ⥤ D) (x : Vertex (nerve D)) (n : ℕ) :
    Function.Surjective ((send F x).app (op ⦋n⦌)) := by
  intro y
  let z := SSet.yonedaEquiv.symm y
  let a := z ≫ objects (nerveMap F) x
  let L := uncurry (z ≫ arrows (nerveMap F) x)
  let p := SSet.yonedaEquiv a
  have s : MappingCore.atEnd 0 Δ[n] ≫ L = SSet.yonedaEquiv.symm p ≫ nerveMap F := by
    unfold p; rw [Equiv.symm_apply_apply]; exact (condition z).1
  have t : MappingCore.atEnd 1 Δ[n] ≫ L = SSet.const x :=
    (condition z).2.trans (comp_const _ _)
  let r : (nerve (CostructuredArrow F (nerveEquiv x))) _⦋n⦌ := liftSimplex p s t
  have k : SSet.yonedaEquiv.symm r ≫ send F x = z := by
    apply over_ext
    · change (_ ≫ send _ _) ≫ objects _ _ = a
      erw [Category.assoc (SSet.yonedaEquiv.symm r),show send F x ≫ objects _ _ = forget _ _ from rfl,
        SSet.yonedaEquiv_symm_comp]
      exact SSet.yonedaEquiv.symm_apply_apply a
    · change (_ ≫ send _ _) ≫ arrows _ _ = _
      erw [Category.assoc (SSet.yonedaEquiv.symm r),show send F x ≫ arrows _ _ = curry (prism _ _) from rfl]
      apply uncurry_injective
      rw [uncurry_natural_left,uncurry_curry]
      exact along_lift p s t
  exact ⟨r,SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp r (send F x)).symm.trans k)⟩

end

lemma obj_ext {a b : CostructuredArrow F q} (h : a.left = b.left)
    (e : ComposableArrows.mk₁ a.hom = ComposableArrows.mk₁ b.hom) : a = b := by
  obtain ⟨u,f,rfl⟩ := CostructuredArrow.mk_surjective a
  obtain ⟨v,g,rfl⟩ := CostructuredArrow.mk_surjective b
  change u = v at h
  subst v
  have w : nerve.edgeMk f = nerve.edgeMk g := SSet.Edge.ext e
  have z := congrArg nerve.homEquiv w
  rw [nerve.homEquiv_edgeMk,nerve.homEquiv_edgeMk] at z
  subst g; rfl

lemma uncurry_along {x : Vertex (nerve D)} {n : ℕ}
    (a : (nerve (CostructuredArrow F (nerveEquiv x))) _⦋n⦌) :
    uncurry ((SSet.yonedaEquiv.symm a ≫ send F x) ≫ arrows (nerveMap F) x) = along a := by
  rw [Category.assoc (SSet.yonedaEquiv.symm a)]
  change uncurry (SSet.yonedaEquiv.symm a ≫ curry (prism F (nerveEquiv x))) = _
  rw [uncurry_natural_left,uncurry_curry]
  rfl

lemma injective (F : A ⥤ D) (x : Vertex (nerve D)) (n : ℕ) :
    Function.Injective ((send F x).app (op ⦋n⦌)) := by
  intro a b e
  have k : SSet.yonedaEquiv.symm a ≫ send F x = SSet.yonedaEquiv.symm b ≫ send F x := by
    rw [SSet.yonedaEquiv_symm_comp,SSet.yonedaEquiv_symm_comp,e]
  have g : a ⋙ CostructuredArrow.proj F (nerveEquiv x) = b ⋙ CostructuredArrow.proj F (nerveEquiv x) :=
    congrArg ((objects _ _).app _) e
  have v : along a = along b := by
    exact (uncurry_along a).symm.trans ((congrArg (fun r => uncurry (r ≫ arrows (nerveMap F) x)) k).trans
      (uncurry_along b))
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro j
    apply obj_ext (CategoryTheory.Functor.congr_obj g j)
    erw [← along_vertical a j,← along_vertical b j,v]
  · intro i j h
    apply CostructuredArrow.hom_ext
    rw [CostructuredArrow.comp_left,CostructuredArrow.comp_left,CostructuredArrow.eqToHom_left,
      CostructuredArrow.eqToHom_left]
    exact CategoryTheory.Functor.congr_hom g h

def iso (F : A ⥤ D) (x : Vertex (nerve D)) :
    nerve (CostructuredArrow F (nerveEquiv x)) ≅ elements (nerveMap F) x :=
  NatIso.ofComponents
    (fun m => (Equiv.ofBijective ((send F x).app m)
      ⟨injective F x m.unop.len, surjective F x m.unop.len⟩).toIso)
    (fun f => (send F x).naturality f)

lemma iso_objects (F : A ⥤ D) (x : Vertex (nerve D)) :
    (iso F x).hom ≫ objects (nerveMap F) x = forget F (nerveEquiv x) := rfl

lemma iso_arrows (F : A ⥤ D) (x : Vertex (nerve D)) :
    (iso F x).hom ≫ arrows (nerveMap F) x = curry (prism F (nerveEquiv x)) := rfl

end ArrowNerve

lemma small_nerve_levels (D : Type (u+1)) [Category.{0} D] [Small.{u} D] :
    FunctorToTypes.Small.{u} (nerve D) := by
  intro m
  let J := Fin (m.unop.len+1)
  let data := fun a : J → D => ∀ i j : J, (i ⟶ j) → (a i ⟶ a j)
  have h : Small.{u} (Σ a, data a) := by unfold data; infer_instance
  let enc : (J ⥤ D) → Σ a, data a := fun f => ⟨f.obj,@f.map⟩
  change Small.{u} (J ⥤ D)
  apply small_of_injective (f := enc)
  rintro ⟨a,f,_,_⟩ ⟨b,g,_,_⟩ e
  change (Sigma.mk (β := data) a (@f)) = ⟨b,@g⟩ at e
  cases e
  rfl

def commaIso (x : Vertex (nerve PointedArity.{u+1})) :
    nerve (CostructuredArrow incl (nerveEquiv x)) ≅ elements Input.base x :=
  ArrowNerve.iso incl x

theorem small_elements (x : Vertex (nerve PointedArity.{u+1})) : Small.{u} (elements Input.base x).N := by
  have h : Small.{u} Input.{u+1} :=
    small_of_injective (f := Input.size) (by rintro ⟨i⟩ ⟨j⟩ rfl; rfl)
  have hc : Small.{u} (CostructuredArrow incl (nerveEquiv x)) := by
    apply small_of_surjective (f := fun a : Σ y : Input.{u+1}, incl.obj y ⟶ nerveEquiv x =>
      CostructuredArrow.mk a.2)
    intro a
    obtain ⟨y,f,rfl⟩ := CostructuredArrow.mk_surjective a
    exact ⟨⟨y,f⟩,rfl⟩
  let c : Change (nerve (CostructuredArrow incl (nerveEquiv x))) (elements Input.base x) :=
    ⟨fun m => ((commaIso x).app m).toEquiv, fun f z => NatTrans.naturality_apply (commaIso x).hom f z⟩
  exact c.smallN (small_nerve_levels _)

lemma comma_objects (x : Vertex (nerve PointedArity.{u+1})) :
    (commaIso x).hom ≫ objects Input.base x = ArrowNerve.forget incl (nerveEquiv x) := rfl

lemma comma_arrows (x : Vertex (nerve PointedArity.{u+1})) :
    (commaIso x).hom ≫ arrows Input.base x = curry (ArrowNerve.prism incl (nerveEquiv x)) := rfl

/-- A colimit on the ordinary comma category gives the required fiber cone,
including its specified legs before restriction. -/
theorem coneAt_of_comma {E : SSet.{u+1}} [E.Quasicategory]
    (x : Vertex (nerve PointedArity.{u+1})) (b : nerve Input.{u+1} ⟶ E)
    (z : Vertex E) (L : elements Input.base x ⟶ Arr E)
    (s : L ≫ src E = objects Input.base x ≫ b) (t : L ≫ tgt E = SSet.const z)
    (h : ∃ d : Vertex (Mot.cocones (ArrowNerve.forget incl (nerveEquiv x) ≫ b)),
      d.val.1 = z ∧ Mot.legs _ d = (commaIso x).hom ≫ L ∧ IsColimit _ d) :
    ∃ c : Vertex (Mot.cocones (objects Input.base x ≫ b)),
      c.val.1 = z ∧ Mot.legs _ c = L ∧ IsColimit _ c := by
  obtain ⟨c,cy,cl⟩ := realizeCocone _ z L s t
  obtain ⟨d,dy,dl,hc⟩ := h
  refine ⟨c,cy,cl,reflectLegs (Change.isoCategorical (commaIso x)) _ c d
    (dy.trans cy.symm) ?_ hc⟩
  rw [cl]
  exact dl

end GeoVolumeTwo.MotMonoidal.Input

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet
open GeoVolumeTwo.MotMappingPointwise.Border MappingUniversal Pointwise.Comparison

abbrev All (b : PointedArity.{u+1}) := CostructuredArrow Input.incl b
abbrev Live (b : PointedArity.{u+1}) :=
  {a : CostructuredArrow Input.incl b // ∀ j, ∃ k, a.hom j = some k}

variable {b : PointedArity.{u+1}}
instance : Category.{0} (Live b) where
  Hom x y := x.val ⟶ y.val
  id x := 𝟙 x.val
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

def inclusion (b : PointedArity.{u+1}) : Live b ⥤ All b where
  obj x := x.val
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

end GeoVolumeTwo.MotMonoidal.Active

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet
open GeoVolumeTwo.MotMappingPointwise.Border MappingUniversal Pointwise.Comparison

variable {b : PointedArity.{u+1}}

/-- A projection discards precisely the inputs mapped to the basepoint. -/
structure Trim (x : All b) where
  obj : Live b
  proj : x ⟶ obj.val
  onto : ∀ i, (∃ k, x.hom i = some k) → ∃ j, proj.left j = i

abbrev Support (x : All b) := {i : Fin x.left.size // ∃ k, x.hom i = some k}

lemma label {x y : All b} (f : x ⟶ y) (j : Fin y.left.size) : x.hom (f.left j) = y.hom j := by
  have e := congrFun (CostructuredArrow.w f) (f.left j)
  change (Input.partialMap f.left (f.left j)).bind y.hom = _ at e
  rw [(Input.partial_some _ _ _).mpr rfl] at e
  exact e.symm

lemma exists_trim (x : All b) : Nonempty (Trim x) := by
  classical
  let S := Support x
  have : Fintype S := Fintype.ofFinite S
  let Y : Input.{u+1} := ⟨Fintype.card S⟩
  let h : Fin Y.size ≃ S := (Fintype.equivFin S).symm
  let p : x.left ⟶ Y := (h.toEmbedding.trans (Function.Embedding.subtype _))
  let f : Input.incl.obj Y ⟶ b := fun j => x.hom (p j)
  have v : Input.incl.map p ≫ f = x.hom := by
    funext i
    change (Input.partialMap p i).bind f = x.hom i
    cases w : Input.partialMap p i with
    | some j =>
      exact congrArg x.hom ((Input.partial_some p i j).mp w)
    | none =>
      cases k : x.hom i with
      | none => rfl
      | some l =>
        obtain ⟨j,d⟩ := h.surjective ⟨i,l,k⟩
        have t := (Input.partial_some p i j).mpr (congrArg Subtype.val d)
        rw [w] at t
        contradiction
  let y : Live b := ⟨CostructuredArrow.mk f,fun j => (h j).property⟩
  refine ⟨⟨y,CostructuredArrow.homMk p v,fun i e => ?_⟩⟩
  obtain ⟨j,d⟩ := h.surjective ⟨i,e⟩
  exact ⟨j,congrArg Subtype.val d⟩

def trim (x : All b) : Trim x := by
  classical
  exact if h : ∀ i, ∃ k, x.hom i = some k then
    ⟨⟨x,h⟩,𝟙 x,fun i _ => ⟨i,rfl⟩⟩ else (exists_trim x).some

lemma fixed_trim (x : Live b) :
    trim x.val = ⟨x,𝟙 x.val,fun i _ => ⟨i,rfl⟩⟩ := by
  unfold trim
  rw [dite_eq_left x.property]

lemma cancel {x y z : All b} (a : x ⟶ y) (f g : y ⟶ z)
    (h : a ≫ f = a ≫ g) : f = g := by
  apply CostructuredArrow.hom_ext
  apply Function.Embedding.ext
  intro j
  apply Input.inj a.left
  exact congrArg (fun m : x ⟶ z => m.left j) h

lemma lift_exists {x : All b} (w : Trim x) (y : Live b) (f : x ⟶ y.val) :
    ∃ g : w.obj.val ⟶ y.val, w.proj ≫ g = f := by
  have s (j : Fin y.val.left.size) : ∃ i, w.proj.left i = f.left j :=
    w.onto _ (by rw [label f j]; exact y.property j)
  choose g hg using s
  have gi : Function.Injective g := by
    intro i j e
    exact Input.inj f.left ((hg i).symm.trans ((congrArg (fun k => w.proj.left k) e).trans (hg j)))
  let p : w.obj.val.left ⟶ y.val.left := (⟨g,gi⟩ : Fin y.val.left.size ↪ Fin w.obj.val.left.size)
  have e : w.proj.left ≫ p = f.left := Function.Embedding.ext hg
  have k : Input.incl.map p ≫ y.val.hom = w.obj.val.hom := by
    have l : Input.incl.map w.proj.left ≫ Input.incl.map p ≫ y.val.hom =
        Input.incl.map w.proj.left ≫ w.obj.val.hom := by
      rw [← Category.assoc,← Input.incl.map_comp,e,CostructuredArrow.w,CostructuredArrow.w]
    funext j
    let a := Input.incl.map p ≫ y.val.hom
    have c := congrFun l (w.proj.left j)
    change (Input.partialMap w.proj.left (w.proj.left j)).bind a =
      (Input.partialMap w.proj.left (w.proj.left j)).bind w.obj.val.hom at c
    rw [(Input.partial_some w.proj.left _ j).mpr rfl] at c
    exact c
  exact ⟨CostructuredArrow.homMk p k,CostructuredArrow.hom_ext _ _ e⟩

def retract (b : PointedArity.{u+1}) : All b ⥤ Live b where
  obj x := (trim x).obj
  map {x y} f := (lift_exists (trim x) (trim y).obj (f ≫ (trim y).proj)).choose
  map_id := by
    intro x
    apply cancel (trim x).proj
    exact (lift_exists _ _ _).choose_spec.trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  map_comp := by
    intro x y z f g
    apply cancel (trim x).proj
    change (_ ≫ (lift_exists _ _ _).choose) = _ ≫ (lift_exists _ _ _).choose ≫ (lift_exists _ _ _).choose
    rw [← Category.assoc,(lift_exists _ _ _).choose_spec,(lift_exists _ _ _).choose_spec,
      Category.assoc f (trim y).proj,(lift_exists _ _ _).choose_spec,Category.assoc]

abbrev reflect (b : PointedArity.{u+1}) := retract b ⋙ inclusion b

def unit (b : PointedArity.{u+1}) : 𝟭 (All b) ⟶ reflect b where
  app x := (trim x).proj
  naturality {x y} f := (lift_exists (trim x) (trim y).obj (f ≫ (trim y).proj)).choose_spec.symm

lemma obj_fixed (x : Live b) : (retract b).obj x.val = x := congrArg Trim.obj (fixed_trim x)
lemma at_fixed (x : Live b) : (unit b).app x.val =
    eqToHom (congrArg Subtype.val (obj_fixed x)).symm := by
  have h (t : Trim x.val) (e : t.obj = x) (v : t = ⟨x,𝟙 x.val,fun i _ => ⟨i,rfl⟩⟩) :
      t.proj = eqToHom (congrArg Subtype.val e).symm := by
    subst t
    rfl
  exact h _ (obj_fixed x) (fixed_trim x)

lemma map_fixed {x y : Live b} (f : x.val ⟶ y.val) :
    (reflect b).map f = eqToHom (congrArg Subtype.val (obj_fixed x)) ≫ f ≫
      eqToHom (congrArg Subtype.val (obj_fixed y)).symm := by
  have h := (unit b).naturality f
  rw [at_fixed,at_fixed] at h
  erw [← cancel_epi (eqToHom (congrArg Subtype.val (obj_fixed x)).symm),← h]
  erw [← Category.assoc,eqToHom_trans,eqToHom_refl,Category.id_comp]; rfl

lemma identity (b : PointedArity.{u+1}) : inclusion b ⋙ retract b = 𝟭 (Live b) := by
  refine CategoryTheory.Functor.ext obj_fixed ?_
  intro x y f
  have e := map_fixed (x := x) (y := y) f
  change (inclusion b).map ((inclusion b ⋙ retract b).map f) = _ at e
  apply (show Function.Injective (fun m => (inclusion b).map
      (show (inclusion b ⋙ retract b).obj x ⟶ (inclusion b ⋙ retract b).obj y from m)) from
    fun _ _ h => h)
  dsimp only
  erw [e,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,eqToHom_map,eqToHom_map]
  rfl

def stage (x : All b) : Fin 2 → All b
  | 0 => x
  | 1 => (reflect b).obj x

def move {x y : All b} (f : x ⟶ y) (i j : Fin 2) (h : i ≤ j) :
    stage x i ⟶ stage y j :=
  match i,j with
  | 0,0 => f
  | 0,1 => f ≫ (unit b).app y
  | 1,0 => False.elim (by revert h; decide)
  | 1,1 => (reflect b).map f

lemma move_id (x : All b) (i : Fin 2) : move (𝟙 x) i i le_rfl = 𝟙 _ := by
  fin_cases i
  · rfl
  · exact (reflect b).map_id _

lemma move_comp {x y z : All b} (f : x ⟶ y) (g : y ⟶ z) (i j k : Fin 2)
    (h : i ≤ j) (u : j ≤ k) :
    move (f ≫ g) i k (h.trans u) = move f i j h ≫ move g j k u := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try first | contradiction | rfl | exact (reflect b).map_comp _ _
  change (f ≫ g) ≫ (unit b).app z = (f ≫ (unit b).app y) ≫ (reflect b).map g
  rw [Category.assoc,Category.assoc,← (unit b).naturality]
  rfl

lemma stage_fixed (x : Live b) (i : Fin 2) : stage x.val i = x.val := by
  fin_cases i
  · rfl
  · exact congrArg Subtype.val (obj_fixed x)

lemma move_fixed {x y : Live b} (f : x.val ⟶ y.val) (i j : Fin 2) (h : i ≤ j) :
    move f i j h = eqToHom (stage_fixed x i) ≫ f ≫ eqToHom (stage_fixed y j).symm := by
  fin_cases i <;> fin_cases j
  · change f = 𝟙 _ ≫ f ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]
  · change f ≫ (unit b).app y.val = 𝟙 _ ≫ f ≫ eqToHom (congrArg Subtype.val (obj_fixed y)).symm
    rw [Category.id_comp,at_fixed]; rfl
  · contradiction
  · exact map_fixed f

def path {m : SimplexCategory} (p : m ⟶ ⦋1⦌) (x : ComposableArrows (All b) m.len) :
    ComposableArrows (All b) m.len where
  obj i := stage (x.obj i) (p.toOrderHom i)
  map {i j} f := move (x.map f) _ _ (p.toOrderHom.monotone (leOfHom f))
  map_id i := by rw [x.map_id,move_id]
  map_comp f g := by rw [x.map_comp,move_comp]

def prism (b : PointedArity.{u+1}) : Δ[1] ⊗ nerve (All b) ⟶ nerve (All b) where
  app m := ↾fun z => path (m := m.unop) (stdSimplex.objEquiv z.1) z.2
  naturality _ _ _ := rfl

lemma fixed (b : PointedArity.{u+1}) :
    nerveMap (inclusion b) ≫ curry (prism b) = still (nerveMap (inclusion b)) := by
  apply uncurry_injective
  rw [uncurry_natural_left,uncurry_curry,still,uncurry_curry]
  ext m z
  let p := stdSimplex.objEquiv z.1
  let x : ComposableArrows (Live b) m.unop.len := z.2
  refine CategoryTheory.Functor.ext (fun j => stage_fixed (x.obj j) (p.toOrderHom j)) ?_
  intro i j f
  exact move_fixed (x := x.obj i) (y := x.obj j) (x.map f) _ _ (p.toOrderHom.monotone (leOfHom f))

/-- Discarding the inputs sent to the distinguished point retracts the
whole comma category onto the active arrows, by a homotopy stationary there. -/
theorem on_arrows (b : PointedArity.{u+1}) :
    ∃ (r : nerve (All b) ⟶ nerve (Live b)) (η : nerve (All b) ⟶ Arr (nerve (All b))),
      η ≫ src _ = 𝟙 _ ∧ η ≫ tgt _ = r ≫ nerveMap (inclusion b) ∧
      nerveMap (inclusion b) ≫ r = 𝟙 _ ∧
      nerveMap (inclusion b) ≫ η = still (nerveMap (inclusion b)) := by
  refine ⟨nerveMap (retract b),curry (prism b),?_,?_,?_,fixed b⟩
  · rw [src,← end_uncurry,uncurry_curry]
    rfl
  · rw [tgt,← end_uncurry,uncurry_curry]
    rfl
  · change nerveMap (inclusion b ⋙ retract b) = _
    rw [identity]
    rfl

end GeoVolumeTwo.MotMonoidal.Active

end

/-!
## The diagram of labelled vectors

Each row initially contains just one entry. The natural transformation
`unitMap` regards that row as a singleton tuple. Its component at one,
after `insert`, realizes the specified generator.
-/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Input.Label
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.Mot.Monoidal
open GeoVolumeTwo.Mot.MappingUniversal
open GeoVolumeTwo.MotMappingCore.Pointwise.Comparison
open GeoVolumeTwo.MotMappingPointwise.Border
open Slots (corner corner_map)
variable (K : SSet.{u}) (n : ℕ)

abbrev Stamp (n : ℕ) := Fin n ↪ ℕ

/-- Distinct labels at each vertex, with no ordering imposed. -/
def vectors : SSet.{u} where
  obj m := (Index m.unop → Stamp n) × (Fin n → K.obj m)
  map a := ↾fun x => (x.1 ∘ a.unop.toOrderHom,fun j => K.map a (x.2 j))
  map_id := by
    intro m; apply ConcreteCategory.hom_ext; intro x; refine Prod.ext rfl ?_; funext j; simp
  map_comp := by
    intro m l k a b; apply ConcreteCategory.hom_ext; intro x; refine Prod.ext rfl ?_; funext j; simp

def forget : vectors K n ⟶ power K n where
  app _ := ↾Prod.snd
  naturality _ _ _ := rfl

def defaults : Stamp n := ⟨Fin.val,Fin.val_injective⟩

lemma trivial : Kan.Trivial (forget K n) := by
  classical
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  have ex (v : Vertex B) : ∃ w : Stamp n, ∀ u : Vertex A, i.app _ u = v →
      w = (a.app _ u).1 0 := by
    by_cases h : ∃ u, i.app _ u = v
    · obtain ⟨u,rfl⟩ := h
      refine ⟨(a.app _ u).1 0,fun w e => ?_⟩
      obtain rfl := injective_of_mono (i.app _) e
      rfl
    · exact ⟨defaults n,fun u e => (h ⟨u,e⟩).elim⟩
  choose s hs using ex
  let l : B ⟶ vectors K n :=
    { app := fun m => ↾fun x => (fun j => s (corner (X := B) x j),b.app m x)
      naturality := by
        intro m k f; ext x
        refine Prod.ext ?_ ?_
        case refine_2 => exact NatTrans.naturality_apply b f x
        funext j
        exact congrArg s (corner_map f x j) }
  refine ⟨⟨l,?_,rfl⟩⟩
  ext m x
  refine Prod.ext ?_ ?_
  case refine_2 => exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w.symm m) x
  funext j
  have e := hs _ (corner (X := A) x j)
    (NatTrans.naturality_apply i (SimplexCategory.const ⦋0⦌ m.unop j).op x)
  exact e.trans (congrArg (fun z : Vertex (vectors K n) => z.1 0)
    (NatTrans.naturality_apply a (SimplexCategory.const ⦋0⦌ m.unop j).op x))

lemma quasi (hK : K.Quasicategory) : (vectors K n).Quasicategory := by
  have := TestEdge.powerQuasi hK n
  constructor
  intro m i H hi hl
  obtain ⟨y,hy⟩ := Quasicategory.hornFilling hi hl (H ≫ forget K n)
  have : HasLiftingProperty Λ[m+2,i].ι (forget K n) := trivial K n _ (by infer_instance)
  let sq : CommSq H Λ[m+2,i].ι (forget K n) y := ⟨hy⟩
  exact ⟨sq.lift,sq.fac_left.symm⟩

def insert : K ⟶ vectors K 1 where
  app _ := ↾fun x => (fun _ => defaults _, fun _ => x)
  naturality _ _ _ := rfl

lemma equiv : CategoricalEquivalence (insert K) := by
  let p := forget K 1 ≫ TestEdge.coordinate K 0
  refine ⟨p,⟨Iso.refl _⟩,equivalentOver (forget K 1) (trivial K 1) _ _ ?_⟩
  ext m x; funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rfl

def row {m : SimplexCategoryᵒᵖ} (x : (vectors K n).obj m) (j : Fin n) : Slots.Row K m.unop :=
  ⟨(singleton K).app m (x.2 j),fun i _ => x.1 i j,fun _ a b h => (lt_irrefl (a : Fin 1) (by
    change (_ : Fin 1) < _ at h
    exact (Subsingleton.elim (α := Fin 1) b a ▸ h))).elim⟩

def useSlots : vectors K n ⟶ Slots.space K n where
  app _ := ↾fun x => ⟨row K n x,fun i _ _ _ _ e => (x.1 i).injective e⟩
  naturality _ _ _ := rfl

lemma insert_useSlots : insert K ≫ useSlots K 1 = singleton K ≫ Slots.embed K := by
  ext m x
  apply Slots.Multi.ext
  intro j
  change (row K 1 ((insert K).app m x) j).tracks = _
  apply congrArg Slots.Row.tracks
  have w : j = 0 := Subsingleton.elim _ _
  subst j
  unfold row
  change Slots.Row.mk _ _ _ = Slots.interval _ 0
  unfold Slots.interval
  congr 1
  funext i a
  change Fin 1 at a
  obtain rfl : a = 0 := Subsingleton.elim _ _
  rfl

variable {a b c : Input.{u+1}}

def select (f : a ⟶ b) : vectors K a.size ⟶ vectors K b.size where
  app _ := ↾fun x => (fun i => (f : Fin b.size ↪ Fin a.size).trans (x.1 i), fun j => x.2 (f j))
  naturality _ _ _ := rfl

lemma merge (f : a ⟶ b) :
    useSlots K a.size ≫ Slots.send K (incl.map f) = select K f ≫ useSlots K b.size := by
  ext m x
  apply Slots.Multi.ext
  intro j
  change (((Slots.send K (partialMap f)).app m ((useSlots K a.size).app m x)).row j).tracks = _
  erw [Slots.send_tracks (m := m.unop)]
  ext z
  constructor
  · rintro ⟨l,h,w⟩
    obtain rfl := (partial_some _ _ _).mp h
    exact w
  · intro h
    exact ⟨f j,(partial_some _ _ _).mpr rfl,h⟩

end GeoVolumeTwo.MotMonoidal.Input.Label

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Input.Label
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.Mot.Monoidal
open GeoVolumeTwo.Mot.MappingUniversal GeoVolumeTwo.MotMappingCore.Pointwise.Comparison
open GeoVolumeTwo.MotMappingPointwise.Border
variable (K : SSet.{u}) (hK : K.Quasicategory) {a b c : Input.{u+1}}

def side (a : Input.{u+1}) : Fin 2 → InfinityCategory.{u}
  | 0 => ⟨vectors K a.size, quasi K a.size hK⟩
  | 1 => ⟨Slots.space K a.size, Slots.quasi K hK a.size⟩

def step (f : a ⟶ b) (i j : Fin 2) (h : i ≤ j) :
    (side K hK a i).val ⟶ (side K hK b j).val :=
  match i,j with
  | 0,0 => select K f
  | 0,1 => select K f ≫ useSlots K b.size
  | 1,1 => Slots.send K (incl.map f)
  | 1,0 => False.elim (by revert h; decide)

lemma step_id (a : Input.{u+1}) (i : Fin 2) : step K hK (𝟙 a) i i le_rfl = 𝟙 _ := by
  fin_cases i
  · rfl
  · change Slots.send K (incl.map (𝟙 a)) = _
    rw [incl.map_id]; exact Slots.send_id K _

lemma step_comp (f : a ⟶ b) (g : b ⟶ c) (i j k : Fin 2) (h : i ≤ j) (l : j ≤ k) :
    step K hK (f ≫ g) i k (h.trans l) = step K hK f i j h ≫ step K hK g j k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> (try contradiction) <;> (try rfl)
  · change _ = (select K f ≫ useSlots K b.size) ≫ Slots.send K (incl.map g)
    rw [Category.assoc,merge]; rfl
  · change Slots.send K (incl.map (f ≫ g)) = _
    rw [incl.map_comp]; exact Slots.send_comp K _ _

def cell {l : SimplexCategory} (x : ComposableArrows Input.{u+1} l.len)
    (p : l ⟶ ⦋1⦌) : CoherentSimplex Quasicategory true l where
  ob i := side K hK (x.obj i) (p.toOrderHom i)
  act i j _ _ h := snd _ _ ≫ step K hK
    (x.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2))) _ _
    (p.toOrderHom.monotone (((h.2 0).2.2 (h.2 0).1).2))
  inv _ _ _ _ h _ _ y := good_map (step K hK
    (x.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2))) _ _
    (p.toOrderHom.monotone (((h.2 0).2.2 (h.2 0).1).2))) (goodConstant _ y)
  natural _ _ _ _ _ _ _ _ := rfl
  unit i m _ _ _ y := by
    have w : step K hK (x.map (𝟙 i)) (p.toOrderHom i) _ le_rfl = 𝟙 _ :=
      by rw [x.map_id,step_id]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w (op m)) y
  comp i j k m _ _ _ h g _ _ y := by
    let f : i ⟶ j := homOfLE (((h.2 0).2.2 (h.2 0).1).2)
    let q : j ⟶ k := homOfLE (((g.2 0).2.2 (g.2 0).1).2)
    let s := p.toOrderHom.monotone (leOfHom f)
    let t := p.toOrderHom.monotone (leOfHom q)
    have w : step K hK (x.map (f ≫ q)) _ _ (s.trans t) =
        step K hK (x.map f) _ _ s ≫ step K hK (x.map q) _ _ t :=
      by rw [x.map_comp,step_comp]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w (op m)) y

def prism : Δ[1] ⊗ nerve Input.{u+1} ⟶ Categories.{u} where
  app _ := ↾fun x => cell K hK x.2 (stdSimplex.objEquiv x.1)
  naturality _ _ _ := rfl

def diagram : nerve Input.{u+1} ⟶ Categories.{u} where
  app m := ↾fun x => cell K hK x (SimplexCategory.const m.unop ⦋1⦌ 0)
  naturality _ _ _ := rfl

def unitMap : nerve Input.{u+1} ⟶ Arr Categories.{u} := curry (prism K hK)

lemma unitSrc : unitMap K hK ≫ src Categories = diagram K hK := by
  rw [unitMap,src,← end_uncurry,uncurry_curry]; rfl

lemma unitTgt : unitMap K hK ≫ tgt Categories = base ≫ Slots.diagram K hK := by
  rw [unitMap,tgt,← end_uncurry,uncurry_curry]; rfl

abbrev singleObj : InfinityCategory.{u} := ⟨vectors K 1,quasi K 1 hK⟩
abbrev entry : Relations.Arrow Categories.{u} :=
  TestEdge.edge (X := ⟨K,hK⟩) (Y := singleObj K hK) (insert K)
abbrev pack : Relations.Arrow Categories.{u} :=
  TestEdge.edge (X := singleObj K hK) (Y := ⟨Slots.space K 1,Slots.quasi K hK _⟩)
    (useSlots K 1)

lemma entry_target :
    Categories.δ 0 (entry K hK) = (Diagram.evaluate Categories one).app _ (Named (diagram K hK)) := by
  rw [evalNamed]; exact Slots.catVertex rfl

lemma unit_component : (unitMap K hK).app _ one = Named (yonedaEquiv.symm (pack K hK)) := by
  rw [← MotRelationsCells.Families.named_raw ((unitMap K hK).app _ one)]
  apply congrArg Named
  apply congrArg yonedaEquiv.symm
  unfold MotRelationsCells.Transport.rawEdge
  rw [← const_comp,unitMap,uncurry_natural_left,uncurry_curry]
  change cell K hK ((SSet.const (X := 𝟙_ SSet) one).app (op ⦋1⦌) PUnit.unit)
    (𝟙 ⦋1⦌) = pack K hK
  have ext (x y : Relations.Arrow Categories.{u}) (e : x.ob = y.ob)
      (h : ∀ i j m s u, HEq (x.act i j m s u) (y.act i j m s u)) : x = y := by
    cases x; cases y; cases e
    exact CoherentSimplex.ext_act rfl (heq_of_eq (by funext i j m s u; exact eq_of_heq (h i j m s u)))
  refine ext _ _ ?_ ?_
  · funext i; fin_cases i <;> rfl
  · have e : ∀ i j m s h, HEq
        ((cell K hK ((SSet.const (X := 𝟙_ SSet) one).app (op ⦋1⦌) PUnit.unit)
          (𝟙 ⦋1⦌)).act i j m s h) ((pack K hK).act i j m s h) := by
      intro i j m s h
      have u : i ≤ j := ((h.2 0).2.2 (h.2 0).1).2
      fin_cases i <;> fin_cases j <;> try rfl
      apply heq_of_eq
      change snd _ _ ≫ step K hK (𝟙 (⟨1⟩ : Input.{u+1})) 1 1 le_rfl = _
      rw [step_id]; rfl
    exact e

end GeoVolumeTwo.MotMonoidal.Input.Label

end

/-!
## Reduction to evaluation and the active colimits

The compatibility triangles in `extension` keep track of the actual
restriction map as we combine the two universal properties.
-/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u v
namespace GeoVolumeTwo.MotMonoidal
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.Mot.MappingUniversal GeoVolumeTwo.MotMappingCore.Pointwise.Comparison
open GeoVolumeTwo.MotMappingPointwise Border Family
open Coherence (over root ConeAt)
variable {J A B E : SSet.{u}}

lemma deg_end (e : J ⟶ Arr E) :
    deg 1 e ≫ edgeRestriction E 0 = still (e ≫ tgt E) := by
  apply uncurry_injective
  have w : stdSimplex.δ 0 ≫ stdSimplex.σ.{u} (1 : Fin 2) =
      SSet.const (stdSimplex.const 1 1 _) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective; decide
  rw [degFace,w,still,uncurry_curry,tgt,← end_uncurry]
  rfl

lemma assemble_cone [E.Quasicategory] {i : A ⟶ B} {o : A ⟶ Coherence.Comma i}
    (_oproj : o ≫ Frame.proj = i) (ot : o ≫ Frame.tip = 𝟙 A)
    (ol : o ≫ Frame.line = still i) (b : A ⟶ E) (F : B ⟶ E)
    (a : A ⟶ Arr E) (s : a ≫ src E = b) (t : a ≫ tgt E = i ≫ F) :
    ∃ H : Coherence.Comma i ⟶ Arr E, H ≫ src E = root i ≫ b ∧ H ≫ tgt E = over i ≫ F ∧
      o ≫ H = a ∧ ∃ W : Coherence.Comma i ⟶ Tri E,
        W ≫ edgeRestriction E 2 = root i ≫ a ∧
        W ≫ edgeRestriction E 0 = Frame.line ≫ act F ∧ W ≫ edgeRestriction E 1 = H := by
  have : Mono o := mono_of_mono_fac (show o ≫ Coherence.root i = 𝟙 A from ot)
  have h : Frame.line (i := 1) (g := i) ≫ src B = root i ≫ i :=
    (Frame.sides (𝟙 (Coherence.Comma i))).2
  have g : Frame.line (i := 1) (g := i) ≫ tgt B = over i :=
    (Frame.sides (𝟙 (Coherence.Comma i))).1
  obtain ⟨W,l,r,k⟩ := liftSpine o (root i ≫ a) (Frame.line ≫ act F) (deg 1 a)
    (by rw [Category.assoc,t,src,ev,h,Category.assoc]; rfl)
    (by rw [degId 1 a 2 (.inr rfl),← Category.assoc,show o ≫ root i = _ from ot,Category.id_comp])
    (by rw [deg_end,t,← Category.assoc,ol,stillPost])
  refine ⟨_,?_,?_,?_,W,l,r,rfl⟩
  · rw [(faceEnds W).1,l,Category.assoc,s]
  · rw [(faceEnds W).2.1,r,tgt,ev,g]
  · rw [← Category.assoc,k,degId 1 a 1 (.inl rfl)]

/-- Pointwise colimit test for the extension along an arbitrary indexing map.
The compatibility is asked for a whole triangle over the category of elements. -/
def FiberColimits (i : A ⟶ B) (b : A ⟶ E) (F : B ⟶ E) (a : A ⟶ Arr E) : Prop :=
  ∀ (x : Vertex B) (W : elements i x ⟶ Tri E),
    W ≫ edgeRestriction E 2 = objects i x ≫ a →
    W ≫ edgeRestriction E 0 = arrows i x ≫ act F →
    ConeAt (objects i x ≫ b) (F.app _ x) (W ≫ edgeRestriction E 1)

theorem extension [B.Quasicategory] [E.Quasicategory]
    {i : A ⟶ B} (hs : ∀ x : Vertex B, Small.{v} (elements i x).N)
    (he : HasSmallColimits.{u,v} E)
    (b : A ⟶ E) (F G : B ⟶ E) (a : A ⟶ Arr E) (s : a ≫ src E = b) (t : a ≫ tgt E = i ≫ F)
    (c : FiberColimits i b F a)
    (j : Vertex A) (z : Vertex E) (e d : Vertex (Arr E))
    (r : Assemble.Test (Diagram.evaluate E j) (Named b) (Named (i ≫ G)) z e)
    (w : Vertex (Tri E)) (w₂ : (edgeRestriction E 2).app _ w = e)
    (w₀ : (edgeRestriction E 0).app _ w = a.app _ j)
    (w₁ : (edgeRestriction E 1).app _ w = d) :
    Assemble.Test (Diagram.evaluate E (i.app _ j)) (Named F) (Named G) z d := by
  obtain ⟨o,u,v,k⟩ := Coherence.origin i
  obtain ⟨H,l,m,y,W,p,q,rfl⟩ := assemble_cone u v k b F a s t
  refine Assemble.combine u v k b F G (W ≫ edgeRestriction E 1) j ?_ r w w₂ ?_ w₁
  · refine Left.comparison hs he b F _ l m ?_ (Named G)
    intro x g _ h d
    rw [← Category.assoc]
    exact c x (g ≫ W) (by rw [Category.assoc,p,← Category.assoc,h])
      (by rw [Category.assoc,q,← Category.assoc,d])
  · rw [w₀,← y]; rfl

lemma restriction_good [A.Quasicategory] [B.Quasicategory] (q : A ⟶ B) (x y : Vertex A)
    (a : B _⦋1⦌) (t : B.δ 0 a = q.app _ x) (ha : Good a)
    (hq : WeakEquivalence (onMaps q x y)) :
    Assemble.Test q x y (B.δ 1 a) (Named (yonedaEquiv.symm a)) := by
  have h := (MotRelationsCells.Transport.good_iff_orthogonal a).mp ha (q.app _ y)
  unfold CellTests.Orthogonal at h
  rw [t] at h
  obtain ⟨p,⟨v,l,r,w⟩,hp⟩ := h
  have := mappingKan x y
  have := mappingKan (q.app _ x) (q.app _ y)
  have := mappingKan (B.δ 1 a) (q.app _ y)
  refine ⟨onMaps q _ _ ≫ p,onMaps q _ _ ≫ v,Change.weak_comp hq hp,?_,?_,?_⟩
  · rw [Category.assoc,l,comp_const]
  · rw [Category.assoc,r,onMaps_eq]
  · rw [Category.assoc,w,Category.assoc]

end GeoVolumeTwo.MotMonoidal

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u v
namespace GeoVolumeTwo.MotMonoidal.TestEdge
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore SSet Pointwise
variable {X Y Z : InfinityCategory.{u}}

def stage (X Y Z : InfinityCategory.{u}) : Fin 3 → InfinityCategory.{u}
  | 0 => X
  | 1 => Y
  | 2 => Z

def path (f : X.val ⟶ Y.val) (g : Y.val ⟶ Z.val) (i j : Fin 3) (h : i ≤ j) :
    (stage X Y Z i).val ⟶ (stage X Y Z j).val :=
  match i,j with
  | 0,0 => 𝟙 _
  | 0,1 => f
  | 0,2 => f ≫ g
  | 1,1 => 𝟙 _
  | 1,2 => g
  | 2,2 => 𝟙 _
  | 1,0 | 2,0 | 2,1 => False.elim (by revert h; decide)

lemma path_comp (f : X.val ⟶ Y.val) (g : Y.val ⟶ Z.val) (i j k : Fin 3) (h : i ≤ j) (d : j ≤ k) :
    path (X := X) (Y := Y) (Z := Z) f g i j h ≫ path f g j k d = path f g i k (h.trans d) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | contradiction

def triangle (f : X.val ⟶ Y.val) (g : Y.val ⟶ Z.val) : Categories.{u} _⦋2⦌ where
  ob := stage X Y Z
  act i j _ _ h := snd _ _ ≫ path f g i j (((h.2 0).2.2 (h.2 0).1).2)
  inv i j _ _ h _ _ x := good_map (path f g i j (((h.2 0).2.2 (h.2 0).1).2)) (goodConstant _ x)
  natural _ _ _ _ _ _ _ _ := rfl
  unit i _ _ _ _ x := by fin_cases i <;> rfl
  comp i j k m _ _ _ h d _ _ x := by
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (path_comp (X := X) (Y := Y) (Z := Z) f g i j k (((h.2 0).2.2 (h.2 0).1).2)
        (((d.2 0).2.2 (d.2 0).1).2)) (op m)) x).symm

lemma triangle_left (f : X.val ⟶ Y.val) (g : Y.val ⟶ Z.val) :
    Categories.δ 2 (triangle (X := X) (Y := Y) (Z := Z) f g) = edge (X := X) (Y := Y) f := by
  apply Input.Split.smp_ext
  · funext i; fin_cases i <;> rfl
  intro i j m s h
  fin_cases i <;> fin_cases j <;> rfl

lemma triangle_right (f : X.val ⟶ Y.val) (g : Y.val ⟶ Z.val) :
    Categories.δ 0 (triangle (X := X) (Y := Y) (Z := Z) f g) = edge (X := Y) (Y := Z) g := by
  apply Input.Split.smp_ext
  · funext i; fin_cases i <;> rfl
  intro i j m s h
  fin_cases i <;> fin_cases j <;> rfl

lemma triangle_diag (f : X.val ⟶ Y.val) (g : Y.val ⟶ Z.val) :
    Categories.δ 1 (triangle (X := X) (Y := Y) (Z := Z) f g) = edge (X := X) (Y := Z) (f ≫ g) := by
  apply Input.Split.smp_ext
  · funext i; fin_cases i <;> rfl
  intro i j m s h
  fin_cases i <;> fin_cases j <;> rfl

end GeoVolumeTwo.MotMonoidal.TestEdge

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Input.Label
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.Mot.Monoidal
open GeoVolumeTwo.Mot.MappingUniversal GeoVolumeTwo.MotMappingCore.Pointwise.Comparison
variable (K : SSet.{u}) (hK : K.Quasicategory)

abbrev triangle := TestEdge.triangle (X := ⟨K,hK⟩) (Y := singleObj K hK)
    (Z := ⟨Slots.space K 1,Slots.quasi K hK _⟩) (insert K) (useSlots K 1)

lemma triangle_gen : Categories.δ 1 (triangle K hK) = Slots.generator K hK := by
  unfold triangle
  rw [TestEdge.triangle_diag]
  exact congrArg (TestEdge.edge (X := ⟨K,hK⟩) (Y := ⟨Slots.space K 1,Slots.quasi K hK _⟩))
    (insert_useSlots K)

lemma entry_good (det : SmallCategories.Expected.detection.{u})
    (tests : InertMappingTests.Expected.comparisons.{u}) : Good (entry K hK) := by
  obtain ⟨_,d,hd,_⟩ := tests
  exact (det d hd (entry K hK)).2.mpr (equiv K)

/-- The only remaining pointwise colimit is the category of decorated
vectors over a finite pointed set. -/
def Colimits : Prop :=
  FiberColimits base (diagram K hK) (Slots.diagram K hK) (unitMap K hK)

def Eval (G : SymmetricMonoidal.{u}) : Prop :=
  WeakEquivalence (onMaps (Diagram.evaluate Categories one) (Named (diagram K hK))
    (Named (base ≫ G.val)))

lemma base_one : base.{u}.app _ one = nerveEquiv.symm (⟨1⟩ : PointedArity.{u+1}) :=
  nerveEquiv.injective rfl

theorem restriction_weak (pres : SmallCategories.Expected.presentable.{u})
    (det : SmallCategories.Expected.detection.{u})
    (tests : InertMappingTests.Expected.comparisons.{u})
    (sm : ∀ x, Small.{u} (elements base.{u} x).N)
    (hc : Colimits K hK) (G : SymmetricMonoidal.{u}) (he : Eval K hK G) :
    WeakEquivalence (Slots.restriction pres K hK G) := by
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  have := exponentials.2 (nerve Input.{u+1}) Categories.{u}
  have := ambientQuasi pres
  have r := restriction_good (Diagram.evaluate Categories one)
    (Named (diagram K hK)) (Named (base ≫ G.val)) (entry K hK) (entry_target K hK)
    (entry_good K hK det tests) he
  have v := extension sm pres.2 (diagram K hK) (Slots.diagram K hK) G.val (unitMap K hK)
    (unitSrc K hK) (unitTgt K hK) hc one _ _ (Named (yonedaEquiv.symm (Slots.generator K hK))) r
    (Named (yonedaEquiv.symm (triangle K hK)))
    (by rw [Assemble.faceNamed,triangle,TestEdge.triangle_left])
    (by rw [Assemble.faceNamed,triangle,TestEdge.triangle_right,unit_component])
    (by rw [Assemble.faceNamed,triangle_gen])
  rw [base_one] at v
  obtain ⟨p,t,hp,l,m,d⟩ := v
  have w := (Slots.restriction_exists Monoidal.ev (Named (Slots.diagram K hK)) (Named G.val)
    (Slots.generator K hK) (Slots.generator_target K hK)).choose_spec
  obtain ⟨k,k₂,k₀,k₁⟩ := w
  have := mappingKan (Named (Slots.diagram K hK)) (Named G.val)
  exact comparisonWeak hp t k d k₁ (l.trans k₂.symm) (m.trans k₀.symm)

end GeoVolumeTwo.MotMonoidal.Input.Label

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.Mot.MappingUniversal GeoVolumeTwo.MotMappingCore.Pointwise.Comparison
open GeoVolumeTwo.MotMappingPointwise.Border
open Coherence (ConeAt)
open Input
variable {E A J : SSet.{u}}

lemma on_retract [E.Quasicategory] (i : A ⟶ J)
    (h : ∃ (r : J ⟶ A) (η : J ⟶ Arr J),
      η ≫ src _ = 𝟙 _ ∧ η ≫ tgt _ = r ≫ i ∧ i ≫ r = 𝟙 _ ∧ i ≫ η = still i)
    (F : J ⟶ E) (z : Vertex E) (L : J ⟶ Arr E)
    (s : L ≫ src E = F) (t : L ≫ tgt E = SSet.const z)
    (k : ConeAt (i ≫ F) z (i ≫ L)) : ConeAt F z L := by
  obtain ⟨r,η,l,q,a,d⟩ := h
  obtain ⟨c,hc,ec⟩ := realizeCocone F z L s t
  obtain ⟨g,hg,eg,v⟩ := k
  exact ⟨c,hc,ec,colimit r i η l q a d F c g (hg.trans hc.symm) (by rw [ec,eg]) v⟩

abbrev index (b : PointedArity.{u+1}) : nerve (Live b) ⟶ nerve Input.{u+1} :=
  nerveMap (inclusion b) ≫ ArrowNerve.forget incl b
abbrev project (b : PointedArity.{u+1}) :
    nerve (Live b) ⟶ Arr (nerve PointedArity.{u+1}) :=
  nerveMap (inclusion b) ≫ curry (ArrowNerve.prism incl b)

variable (K : SSet.{u}) (hK : K.Quasicategory)

def Orbits : Prop :=
  ∀ (b : PointedArity.{u+1}) (W : nerve (Live b) ⟶ Tri Categories.{u}),
    W ≫ edgeRestriction Categories 2 = index b ≫ Label.unitMap K hK →
    W ≫ edgeRestriction Categories 0 = project b ≫ act (Slots.diagram K hK) →
    ConeAt (index b ≫ Label.diagram K hK)
      ((Slots.diagram K hK).app _ (nerveEquiv.symm b)) (W ≫ edgeRestriction Categories 1)

theorem reduce [Categories.{u}.Quasicategory]
    (orb : Orbits K hK) : Label.Colimits K hK := by
  intro x W l r
  let e := W ≫ edgeRestriction Categories 1
  have s : e ≫ src Categories = objects base x ≫ Label.diagram K hK := by
    unfold e; rw [(faceEnds W).1,l,Category.assoc,Label.unitSrc]
  have t : e ≫ tgt Categories = SSet.const ((Slots.diagram K hK).app _ x) := by
    have d : arrows base x ≫ tgt _ = SSet.const x :=
      (endsOf (𝟙 (elements base x))).2.trans (comp_const _ _)
    unfold e
    rw [(faceEnds W).2.1,r,tgt,ev,d,const_comp]
  refine coneAt_of_comma x (Label.diagram K hK) _ e s t ?_
  let j := (commaIso x).hom
  let i := nerveMap (inclusion (nerveEquiv x))
  have g : j ≫ e ≫ src Categories =
      ArrowNerve.forget incl (nerveEquiv x) ≫ Label.diagram K hK := by
    rw [s,← Category.assoc]; rfl
  apply on_retract i (on_arrows _) _ _ (j ≫ e)
    (by rw [Category.assoc]; exact g) (by rw [Category.assoc,t,comp_const])
  have k := orb (nerveEquiv x) (i ≫ j ≫ W)
    (by rw [Category.assoc,Category.assoc,l]; rfl)
    (by rw [Category.assoc,Category.assoc,r]; rfl)
  erw [nerveEquiv.symm_apply_apply x] at k
  exact k

end GeoVolumeTwo.MotMonoidal.Active

end

/-!
## Evaluation on the inert category

The marked category computes transformations into a diagram of powers.
For a general symmetric monoidal target the comparison to powers has
the given inert projections as components, hence is an equivalence.
-/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Input
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.Mot.MappingCore
open GeoVolumeTwo.MotYonedaFree Transport Contraction

namespace Split
set_option maxHeartbeats 500000
variable {n l m : SimplexCategory} {i j k : Index n}
  {T : SSet.{u+1}} {H : nerve Input.{u+1} ⟶ Categories.{u}} {d w : Vertex Categories.{u}}

def changeTarget (q : Marked T H d) (f : (d.ob 0).val ⟶ (w.ob 0).val) : Marked T H w where
  val x p z _ _ _ _ h e v := q.val x p z h e v ≫ f
  inv := by
    intro n x p z i j m s h e v a y
    exact good_map f (q.inv x p z h e v a y)
  nat := by
    intro n x p z i j m s h e v l a g
    rw [q.nat _ _ _ h e v a g];rfl
  pre := by
    intro n x p z l a i j m s h e v
    rw [q.pre];rfl
  left := by
    intro n x p z i j k m s t r h g u l e v w' y
    exact congrArg (f.app (op m)) (q.left x p z h g u l e v w' y)
  right := by
    intro n x p z i j k m s t r h g u l e v w' y
    rw [row_const]
    have l' := q.right x p z h g u l e v w' y
    rw [row_const] at l'
    exact congrArg (f.app (op m)) l'

def adjust (H : nerve Input.{u+1} ⟶ Categories.{u}) {d w : Vertex Categories.{u}}
    (f : (d.ob 0).val ⟶ (w.ob 0).val) : Target H d ⟶ Target H w :=
  ofCells (changeTarget (d:=d) (w:=w) (H:=H) (cells (𝟙 _)) f)

lemma adjust_nat (a : T ⟶ Target H d) (f : (d.ob 0).val ⟶ (w.ob 0).val) :
    cells (a ≫ adjust H (d:=d) (w:=w) f) = changeTarget (d:=d) (H:=H) (w:=w) (cells a) f := by
  apply cross_ext
  intro n x p z i j m s h e v
  rw [cells_nat,adjust,cells_ofCells]
  change (cells (𝟙 (Target H d))).val x p (a.app _ z) h e v ≫ f = _
  rw [← cells_nat,Category.comp_id];rfl

lemma adjust_comp (H : nerve Input.{u+1} ⟶ Categories.{u})
    (f : (d.ob 0).val ⟶ (w.ob 0).val) (g : (w.ob 0).val ⟶ (d.ob 0).val) (k : f ≫ g = 𝟙 _) :
    adjust H (d:=d) (w:=w) f ≫ adjust H (w:=d) (d:=w) g = 𝟙 _ := by
  apply cells_inj
  rw [adjust_nat,adjust,cells_ofCells]
  apply cross_ext
  intro n x p z i j m s h e v
  exact (Category.assoc _ f g).trans ((congrArg (_ ≫ ·) k).trans (Category.comp_id _))

abbrev wide (d : Vertex Categories.{u}) := (P d).app _ one

def repeatOnce (d : Vertex Categories.{u}) : (d.ob 0).val ⟶ ((wide d).ob 0).val :=
  gather (fun _ : Fin 1 => 𝟙 _)

def narrow (d : Vertex Categories.{u}) : ((wide d).ob 0).val ⟶ (d.ob 0).val :=
  TestEdge.coordinate _ (0 : Fin 1)

def widened (H : nerve Input.{u+1} ⟶ Categories.{u}) (d : Vertex Categories.{u}) :
    Target H d ≅ Target H (wide d) where
  hom := adjust H (d:=d) (w:=wide d) (repeatOnce d)
  inv := adjust H (d:=wide d) (w:=d) (narrow d)
  hom_inv_id := adjust_comp _ _ _ rfl
  inv_hom_id := adjust_comp _ _ _ (by
    ext n x; funext i;obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _;rfl)

theorem evaluate [Categories.{u}.Quasicategory] (H : nerve Input.{u+1} ⟶ Categories.{u})
    (d : Vertex Categories.{u}) :
    WeakEquivalence (onMaps (Diagram.evaluate Categories one) (Named H) (Named (P d))) := by
  apply Strict.evaluate H (P d) (splitIso H d ≪≫ widened H d)
  intro n p z i j m s h l r
  change HEq ((cells (𝟙 (Maps H (P d)))).val (Strict.atOne n) p z h l r)
    ((cells (forward H d ≫ adjust H (d:=d) (w:=wide d) (repeatOnce d))).val (Strict.atTip n) p z h l r)
  rw [adjust_nat,forward,cells_ofCells]
  apply heq_of_eq
  ext t y;funext b;obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _;rfl

end Split

theorem strict_evaluation (H : nerve Input.{u+1} ⟶ Categories.{u}) (K : SSet.{u})
    (hK : K.Quasicategory) [Categories.{u}.Quasicategory] :
    WeakEquivalence (onMaps (Diagram.evaluate Categories one) (Named H) (Named (powers K hK))) :=
  Split.evaluate H (Categories.δ 1 (TestEdge.edge (X:=⟨K,hK⟩) (Y:=⟨K,hK⟩) (𝟙 _)))

end GeoVolumeTwo.MotMonoidal.Input

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Input
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.Mot.MappingCore
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.Mot.MappingUniversal GeoVolumeTwo.MotMappingPointwise.Family
open GeoVolumeTwo.Mot.Monoidal

namespace Select
open Split
set_option maxHeartbeats 500000

abbrev center (G : SymmetricMonoidal.{u}) : 𝟙_ SSet ⟶ Target (H G) (unitObj G) :=
  (prismEquiv _ _ _).symm (atOne G)
abbrev expand (G : SymmetricMonoidal.{u}) : 𝟙_ SSet ⟶ Maps (H G) (P (unitObj G)) :=
  center G ≫ (splitIso (H G) (unitObj G)).inv
abbrev bigPrism (G : SymmetricMonoidal.{u}) : Prism (𝟙_ SSet) (H G) (P (unitObj G)) :=
  prismEquiv _ _ _ (expand G)

abbrev diagrams := Mapping (nerve Input.{u+1}) Categories.{u}
def comparison (G : SymmetricMonoidal.{u}) : diagrams _⦋1⦌ :=
  yonedaEquiv ((ρ_ _).inv ≫ uncurry (expand G ≫ forgetEndpoints _ _))

lemma source (G : SymmetricMonoidal.{u}) :
    diagrams.δ 1 (comparison G) = Named (H G) := by
  unfold comparison
  erw [yonedaEquiv_naturality (SimplexCategory.δ 1)]
  have h : stdSimplex.map (SimplexCategory.δ 1) ≫ (ρ_ _).inv = toUnit Δ[0] ≫ atEnd 0 (𝟙_ SSet.{u+1}) := by
    ext n z
    apply stdSimplex.ext;intro j
    have hz : (stdSimplex.objEquiv z).toOrderHom j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (SimplexCategory.δ 1).toOrderHom hz
    rfl
  rw [← Category.assoc,h,Category.assoc,end_uncurry]
  have e := (MappingUniversal.mem (expand G)).1
  rw [show evalAt _ 1 0 = Comparison.src diagrams from rfl,e,comp_const]
  rw [← yonedaEquiv_symm_zero,Equiv.apply_symm_apply]

lemma target (G : SymmetricMonoidal.{u}) :
    diagrams.δ 0 (comparison G) = Named (P (unitObj G)) := by
  unfold comparison
  erw [yonedaEquiv_naturality (SimplexCategory.δ 0)]
  have h : stdSimplex.map (SimplexCategory.δ 0) ≫ (ρ_ _).inv = toUnit Δ[0] ≫ atEnd 1 (𝟙_ SSet.{u+1}) := by
    ext n z
    apply stdSimplex.ext;intro j
    have hz : (stdSimplex.objEquiv z).toOrderHom j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (SimplexCategory.δ 0).toOrderHom hz
    rfl
  rw [← Category.assoc,h,Category.assoc,end_uncurry]
  have e := (MappingUniversal.mem (expand G)).2
  rw [show evalAt _ 1 1 = Comparison.tgt diagrams from rfl,e,comp_const]
  rw [← yonedaEquiv_symm_zero,Equiv.apply_symm_apply]

abbrev witness (G : SymmetricMonoidal.{u}) (n : ℕ) : Relations.Arrow Categories.{u} :=
  (Diagram.evaluate Categories (arity n)).app (op ⦋1⦌) (comparison G)

abbrev cArity (n : ℕ) : N Input.{u+1} ⦋1⦌ := (nerve Input.{u+1}).σ 0 (arity n)
abbrev cMark (n : ℕ) (j : Fin n) : N Mark.{u} ⦋1⦌ := (nerve Mark.{u}).σ 0 (marked n j)

lemma witness_eq (G : SymmetricMonoidal.{u}) (n : ℕ) :
    witness G n = sample (bigPrism G) (cArity n) (𝟙 ⦋1⦌) PUnit.unit := by
  unfold witness comparison
  rw [← yonedaEquiv_comp,Category.assoc,← atK]
  rfl

lemma arity_ob (G : SymmetricMonoidal.{u}) (n : ℕ) :
    (Ob (H G) (⟨n⟩ : Input.{u+1})).val = value G.val n := by
  have w : base.app _ (arity.{u} n) = nerveEquiv.symm (⟨n⟩ : PointedArity.{u+1}) := by
    apply nerveEquiv.injective
    rw [Equiv.apply_symm_apply];rfl
  exact congrArg (fun a : Vertex (nerve PointedArity.{u+1}) => (G.val.app _ a).ob 0 |>.val) w

lemma W_source (G : SymmetricMonoidal.{u}) (n : ℕ) :
    ((witness G n).ob 0).val = value G.val n := by
  rw [witness_eq,sample_ob,frame]
  exact arity_ob G n

lemma W_target (G : SymmetricMonoidal.{u}) (n : ℕ) :
    ((witness G n).ob 1).val = power (value G.val 1) n := by
  rw [witness_eq,sample_ob,frame]
  rfl

abbrev crossing : Admissible (n := ⦋1⦌) (m := ⦋0⦌) 0 1 (fun _ => Set.univ) := by
  refine ⟨monotone_const, fun t => ⟨Set.mem_univ _, Set.mem_univ _, ?_⟩⟩
  intro x _
  exact ⟨Fin.zero_le _, Fin.le_last _⟩

def unwrap {X Y : SSet.{u}} (f : Mot.Family ⦋0⦌ X Y) : X ⟶ Y :=
  lift (SSet.const (stdSimplex.const 0 0 _)) (𝟙 _) ≫ f

lemma realize_acts {X Y : SSet.{u}} {a : Relations.Arrow Categories.{u}}
    {f : Mot.Family ⦋0⦌ X Y} (w : HEq f (a.act _ _ _ _ crossing))
    (s : (a.ob 0).val = X) (t : (a.ob 1).val = Y) :
    eqToHom s.symm ≫ edgeFunctor a ≫ eqToHom t = unwrap f := by
  subst X Y
  rw [eq_of_heq w]
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id];rfl

abbrev bigAct (G : SymmetricMonoidal.{u}) (n : ℕ) :=
  extract (bigPrism G) (cArity n) (𝟙 ⦋1⦌) PUnit.unit crossing rfl rfl

abbrev smallAct (G : SymmetricMonoidal.{u}) (n : ℕ) (j : Fin n) :=
  extract (atOne G) (cMark n j) (𝟙 ⦋1⦌) PUnit.unit crossing rfl rfl

lemma component_eq (G : SymmetricMonoidal.{u}) (n : ℕ) (j : Fin n) :
    bigAct G n ≫ TestEdge.coordinate _ j = smallAct G n j := by
  have e := split_component (center G) (cMark n j) (𝟙 ⦋1⦌) PUnit.unit crossing rfl rfl
  have w : prismEquiv _ _ _ (center G) = atOne G := Equiv.apply_symm_apply _ _
  rw [w] at e
  exact e

lemma small_eq (G : SymmetricMonoidal.{u}) (n : ℕ) (j : Fin n) :
    eqToHom (arity_ob G n).symm ≫ unwrap (smallAct G n j) = projection G.val n j := by
  let a := (nerve.edgeMk (inert n j)).map G.val
  have s : ((arrow G.val n j).ob 0).val = value G.val n := congrArg underlying a.src_eq
  have t : ((arrow G.val n j).ob 1).val = value G.val 1 := congrArg underlying a.tgt_eq
  have w : HEq (smallAct G n j) ((arrow G.val n j).act _ _ _ _ crossing) := by
    apply (jump_heq (atOne G) (cMark n j) (𝟙 ⦋1⦌) PUnit.unit crossing rfl rfl).trans
    have h : sample (atOne G) (cMark n j) (𝟙 ⦋1⦌) PUnit.unit = arrow G.val n j := component G n j
    rw [h]
  have f := realize_acts w (s.trans (arity_ob G n).symm) t
  erw [← f]
  erw [← Category.assoc,eqToHom_trans]
  rfl

lemma realize (G : SymmetricMonoidal.{u}) (n : ℕ) :
    Realizes (witness G n) (segalMap G.val n) := by
  refine ⟨W_source G n,W_target G n,?_⟩
  have w : HEq (bigAct G n) ((witness G n).act _ _ _ _ crossing) := by
    rw [witness_eq]
    exact jump_heq _ _ _ _ _ _ _
  have f := realize_acts w ((W_source G n).trans (arity_ob G n).symm) (W_target G n)
  have a : eqToHom (W_source G n).symm ≫ edgeFunctor (witness G n) ≫ eqToHom (W_target G n) =
      eqToHom (arity_ob G n).symm ≫ unwrap (bigAct G n) := by
    erw [← f]
    rfl
  rw [a]
  ext m x; funext j
  have e := small_eq G n j
  erw [← component_eq] at e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e m) x

lemma good [Categories.{u}.Quasicategory] (det : SmallCategories.Expected.detection.{u})
    (cmp : InertMappingTests.Expected.comparisons.{u}) (G : SymmetricMonoidal.{u}) :
    Good (comparison G) := by
  obtain ⟨_,d,hd,_⟩ := cmp
  apply Pointwise.detect
  intro x
  obtain ⟨⟨n⟩,rfl⟩ := nerveEquiv.symm.surjective x
  exact (det d hd (witness G n)).2.mpr ((realizes_iff (realize G n)).mpr (G.property n))

theorem evaluation [Categories.{u}.Quasicategory] (det : SmallCategories.Expected.detection.{u})
    (cmp : InertMappingTests.Expected.comparisons.{u}) (G : SymmetricMonoidal.{u})
    (f : nerve Input.{u+1} ⟶ Categories.{u}) :
    WeakEquivalence (onMaps (Diagram.evaluate Categories one) (Named f) (Named (H G))) := by
  have : diagrams.{u}.Quasicategory := exponentials.2 _ _
  exact Change.target _ _ _ _ (comparison G) (source G) (target G) (good det cmp G)
    (Split.evaluate f (unitObj G))

end Select
end GeoVolumeTwo.MotMonoidal.Input

end

noncomputable section
open CategoryTheory
universe u
namespace GeoVolumeTwo.MotMonoidal.Input.Label
open GeoVolumeTwo.Mot

theorem evaluation [Categories.{u}.Quasicategory] (det : SmallCategories.Expected.detection.{u})
    (cmp : InertMappingTests.Expected.comparisons.{u})
    (K : SSet.{u}) (hK : K.Quasicategory) (G : SymmetricMonoidal.{u}) :
    Eval K hK G := Select.evaluation det cmp G (diagram K hK)

end GeoVolumeTwo.MotMonoidal.Input.Label

end

/-!
## The groupoid of active maps

The fibers of the map from enumerated vectors to tuples are torsors
for reindexing. In particular this holds when some or all rows are empty.
-/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet

theorem free_of_orbits (pres : SmallCategories.Expected.presentable.{u})
    (det : SmallCategories.Expected.detection.{u})
    (tests : InertMappingTests.Expected.comparisons.{u})
    (orb : ∀ (K : SSet.{u}) (hK : K.Quasicategory), Active.Orbits K hK) :
    Monoidal.Expected.free.{u} := by
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  apply Slots.free_of_restriction pres
  intro K hK G
  exact Input.Label.restriction_weak K hK pres det tests Input.small_elements
    (Active.reduce K hK (orb K hK)) G (Input.Label.evaluation det tests K hK G)

namespace Active
variable {b : PointedArity.{u+1}} {x y z : Live b}

lemma onto (f : x ⟶ y) : Function.Surjective (fun j => f.left j) := by
  intro i
  obtain ⟨k,h⟩ := x.property i
  have e := congrFun (CostructuredArrow.w f) i
  change (Input.partialMap f.left i).bind y.val.hom = x.val.hom i at e
  rw [h] at e
  cases w : Input.partialMap f.left i with
  | none => rw [w] at e; contradiction
  | some j => exact ⟨j,(Input.partial_some _ _ _).mp w⟩

def fromEquiv (p : Fin y.val.left.size ≃ Fin x.val.left.size)
    (e : ∀ j, x.val.hom (p j) = y.val.hom j) : x ⟶ y := by
  let f : x.val.left ⟶ y.val.left := p.toEmbedding
  refine CostructuredArrow.homMk f ?_
  funext i
  obtain ⟨j,rfl⟩ := p.surjective i
  change (Input.partialMap f (p j)).bind y.val.hom = x.val.hom (p j)
  rw [(Input.partial_some _ _ j).mpr rfl,e]; rfl

instance (f : x ⟶ y) : IsIso f := by
  let p := Equiv.ofBijective (fun i => f.left i) ⟨Input.inj f.left,onto f⟩
  let g : y ⟶ x := fromEquiv p.symm (by
    intro j
    rw [← label f]
    exact congrArg x.val.hom (p.apply_symm_apply j))
  refine ⟨g,?_,?_⟩
  · apply CostructuredArrow.hom_ext; apply Function.Embedding.ext; exact p.apply_symm_apply
  · apply CostructuredArrow.hom_ext; apply Function.Embedding.ext; exact p.symm_apply_apply

variable (K : SSet.{u})

abbrev X (x : Live b) := Input.Label.vectors K x.val.left.size
abbrev push (f : x ⟶ y) : X K x ⟶ X K y := Input.Label.select K f.left
abbrev q (x : Live b) : X K x ⟶ Slots.space K b.size :=
  Input.Label.useSlots K _ ≫ Slots.send K x.val.hom

lemma push_q (f : x ⟶ y) : push K f ≫ q K y = q K x := by
  unfold push q
  rw [← Category.assoc,← Input.Label.merge]
  erw [Category.assoc,← Slots.send_comp]
  have e := CostructuredArrow.w f
  exact congrArg (fun v : Input.incl.obj x.val.left ⟶ b =>
    Input.Label.useSlots K x.val.left.size ≫ Slots.send K v) e

end Active
end GeoVolumeTwo.MotMonoidal

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open Slots
variable {K : SSet.{u}} {m : SimplexCategoryᵒᵖ} {b : PointedArity.{u+1}} {x y : Live b}

def track (u : (X K x).obj m) (j : Fin x.val.left.size) : Strand K m.unop :=
  (fun i => u.1 i j, u.2 j)

lemma has (u : (X K x).obj m) (k : Fin b.size) (z : Strand K m.unop) :
    z ∈ (((q K x).app m u).row k).tracks ↔
      ∃ j, x.val.hom j = some k ∧ track u j = z := by
  change z ∈ (((send K x.val.hom).app m ((Input.Label.useSlots K _).app m u)).row k).tracks ↔ _
  erw [send_tracks (m := m.unop)]
  constructor
  · rintro ⟨j,e,⟨a,rfl⟩⟩
    exact ⟨j,e,rfl⟩
  · rintro ⟨j,e,rfl⟩
    exact ⟨j,e,⟨(0 : Fin 1),rfl⟩⟩

lemma track_inj (u : (X K x).obj m) : Function.Injective (track u) :=
  fun _ _ h => (u.1 0).injective (congrArg (fun z => z.1 0) h)

/-- A lift amounts to an enumeration of the disjoint union of the finite
sets of strands in all output rows. -/
lemma enumerate (v : (space K b.size).obj m) : ∃ (x : Live b) (u : (X K x).obj m),
    (q K x).app m u = v := by
  classical
  let S := {p : Fin b.size × Strand K m.unop // p.2 ∈ (v.row p.1).tracks}
  have : Finite S := by
    let A := Σ k, Fin (v.row k).data.len
    let f : A → S := fun ⟨k,j⟩ => ⟨(k,(v.row k).strand 0 j),j,rfl⟩
    apply Finite.of_surjective f
    rintro ⟨⟨k,z⟩,j,e⟩
    exact ⟨⟨k,j⟩,Subtype.ext (Prod.ext rfl e)⟩
  let : Fintype S := Fintype.ofFinite S
  let A : Input.{u+1} := ⟨Fintype.card S⟩
  let p : Fin A.size ≃ S := (Fintype.equivFin _).symm
  let f : Input.incl.obj A ⟶ b := fun i => some (p i).val.1
  let x : Live b := ⟨CostructuredArrow.mk f,fun i => ⟨_,rfl⟩⟩
  let u : (X K x).obj m :=
    (fun a => ⟨fun i => (p i).val.2.1 a,by
      intro i j h
      obtain ⟨s,t⟩ := v.separate a (p i).property (p j).property h
      exact p.injective (Subtype.ext (Prod.ext s t))⟩,fun i => (p i).val.2.2)
  refine ⟨x,u,Multi.ext fun k => ?_⟩
  ext z
  rw [has]
  constructor
  · rintro ⟨j,e,rfl⟩
    have a : (p j).val.1 = k := Option.some.inj e
    subst k
    exact (p j).property
  · intro e
    obtain ⟨i,h⟩ := p.surjective ⟨(k,z),e⟩
    exact ⟨i,congrArg (fun s : S => some s.val.1) h,congrArg (fun s : S => s.val.2) h⟩

lemma unique_push (u : (X K x).obj m) {f g : x ⟶ y}
    (e : (push K f).app m u = (push K g).app m u) : f = g := by
  apply CostructuredArrow.hom_ext
  apply Function.Embedding.ext
  intro j
  exact (u.1 0).injective (congrArg (fun v => v.1 0 j) e)

/-- In each simplicial degree, the groupoid of enumerations of a fixed
output is nonempty and has exactly one arrow between any two objects. -/
theorem reindex {u : (X K x).obj m} {v : (X K y).obj m}
    (e : (q K x).app m u = (q K y).app m v) :
    ∃! f : x ⟶ y, (push K f).app m u = v := by
  have w (i : Fin y.val.left.size) : ∃ j, x.val.hom j = y.val.hom i ∧ track u j = track v i := by
    obtain ⟨k,h⟩ := y.property i
    rw [h,← has,e,has]
    exact ⟨i,h,rfl⟩
  choose g hg ht using w
  have gi : Function.Injective g := fun i j d =>
    track_inj v ((ht i).symm.trans ((congrArg (track u) d).trans (ht j)))
  have gs : Function.Surjective g := by
    intro j
    obtain ⟨k,h⟩ := x.property j
    have a := (has u k (track u j)).mpr ⟨j,h,rfl⟩
    rw [e,has] at a
    obtain ⟨i,_,d⟩ := a
    exact ⟨i,track_inj u ((ht i).trans d)⟩
  let f : x ⟶ y := fromEquiv (Equiv.ofBijective g ⟨gi,gs⟩) hg
  have t : (push K f).app m u = v := by
    apply Prod.ext
    · funext a; apply Function.Embedding.ext; intro i
      exact congrArg (fun z => z.1 a) (ht i)
    · funext i; exact congrArg Prod.snd (ht i)
  exact ⟨f,t,fun _ s => unique_push u (s.trans t.symm)⟩

end GeoVolumeTwo.MotMonoidal.Active

end

/-!
## Mapping spaces in the coherent nerve of categories

Currying a crossing action gives a simplex in the core of the functor
category. The mapping-space comparison for spaces applied to that core
gives `Hom.reverse`. The formula on mixed flags will identify its composite
with the restriction along the specific cocone.
-/

noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Hom
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet SSet.HomotopyCategory
open SmallCategories
variable {C : SSet.{u}}

private lemma diagonal (z : C _⦋2⦌) (a : Good (C.δ 2 z)) (b : Good (C.δ 0 z)) :
    Good (C.δ 1 z) := by
  let f := Edge.mk' (C.δ 2 z)
  let g := Edge.mk (C.δ 0 z) (x₀ := C.δ 0 (C.δ 2 z)) (x₁ := C.δ 0 (C.δ 0 z))
    (δ_comp_δ_apply (i := 0) (j := 1) (by decide) z).symm rfl
  let k := Edge.mk (C.δ 1 z) (x₀ := C.δ 1 (C.δ 2 z)) (x₁ := C.δ 0 (C.δ 0 z))
    (δ_comp_δ_apply (i := 1) (j := 1) (by decide) z).symm
    (δ_comp_δ_apply (i := 0) (j := 0) (by decide) z)
  have : IsIso (homMk f) := (good_iff f).mp a
  have : IsIso (homMk g) := (good_iff g).mp b
  apply (good_iff k).mpr
  rw [← homMk_comp_homMk (show f.CompStruct g k from ⟨z,rfl,rfl,rfl⟩)]
  infer_instance

private lemma coreTriangle (z : C _⦋2⦌) (a : Good (C.δ 2 z)) (b : Good (C.δ 0 z)) :
    z ∈ (core C).obj (op ⦋2⦌) := by
  intro w
  change Good (C.map w.op z)
  by_cases h : Mono w
  · obtain ⟨i,rfl⟩ := SimplexCategory.eq_δ_of_mono w
    fin_cases i
    · exact b
    · exact diagonal z a b
    · exact a
  · obtain ⟨i,v,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective w
      (mt SimplexCategory.mono_iff_injective.mpr h)
    rw [op_comp,CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]
    fin_cases i
    apply (good_iff (Edge.id (C.map v.op z))).mpr
    rw [homMk_id]
    infer_instance

private lemma isGood {e : C _⦋1⦌} (h : e ∈ (core C).obj _) : Good e := by
  have t := h (𝟙 ⦋1⦌)
  rw [op_id,CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at t
  exact t

private lemma coreQuasi (C : SSet.{u}) [C.Quasicategory] :
    (core C).toSSet.Quasicategory where
  hornFilling' n i f l r := by
    obtain ⟨g,h⟩ := Quasicategory.hornFilling l r (f ≫ (core C).ι)
    obtain ⟨z,rfl⟩ := SSet.yonedaEquiv.symm.surjective g
    have v (j : Fin (n+3)) (hj : j ≠ i) :
        C.δ j z ∈ (core C).obj (op ⦋n+1⦌) := by
      have t := congrArg (fun a => SSet.yonedaEquiv (horn.ι i j hj ≫ a)) h
      rw [← Category.assoc,← Category.assoc,horn.ι_ι,stdSimplex.δ_comp_yonedaEquiv_symm,
        Equiv.apply_symm_apply] at t
      rw [← t]
      exact (SSet.yonedaEquiv (horn.ι i j hj ≫ f)).property
    have hz : z ∈ (core C).obj (op ⦋n+2⦌) := by
      cases n with
      | zero => exact coreTriangle z (isGood (v 2 (Ne.symm r.ne))) (isGood (v 0 l.ne))
      | succ n =>
        intro a
        let w : Fin 2 ⊕ Unit → Fin (n+4) := Sum.elim a.toOrderHom (fun _ => i)
        have nw : ¬ Function.Surjective w := by
          intro hw
          have t := Fintype.card_le_of_surjective w hw
          simp at t
        obtain ⟨j,hj⟩ := not_forall.mp nw
        obtain ⟨b,rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' a j
          (fun x hx => hj ⟨.inl x,hx⟩)
        rw [op_comp,CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]
        exact v j (fun e => hj ⟨.inr (),e.symm⟩) b
    refine ⟨SSet.yonedaEquiv.symm ⟨z,hz⟩,?_⟩
    apply (cancel_mono (core C).ι).mp
    rw [Category.assoc,yonedaEquiv_symm_comp]
    exact h

theorem coreKan (C : SSet.{u}) [C.Quasicategory] : (core C).toSSet.KanComplex := by
  have := coreQuasi C
  apply kanOfGood
  apply all_of_split
  intro e
  have he := isGood e.property
  unfold Good at he
  obtain ⟨d,hd⟩ := representative (inv (homMk (Edge.mk' e.val)))
  obtain ⟨t⟩ := triangle (Edge.mk' e.val) d (.id _) (by erw [hd,IsIso.hom_inv_id,homMk_id])
  have a : Good (C.δ 2 t.simplex) := by rw [t.d₂]; exact he
  have b : Good (C.δ 0 t.simplex) := by
    rw [t.d₀]
    apply (good_iff d).mpr
    erw [hd]
    exact inferInstanceAs (IsIso (inv (homMk (Edge.mk' e.val))))
  exact ⟨⟨t.simplex,coreTriangle t.simplex a b⟩,Subtype.ext t.d₂,Subtype.ext t.d₁⟩

end GeoVolumeTwo.MotMonoidal.Hom

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Hom
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.Mot.MappingCore GeoVolumeTwo.MotMappingExistence.Crossing
open Input.Split
set_option maxHeartbeats 135000

variable {n m l : SimplexCategory} {X Y : SSet.{u}}
def fam (z : (Mapping X Y).obj (op n)) : Family n X Y :=
  (β_ _ _).hom ≫ uncurry (SSet.yonedaEquiv.symm z)

lemma fam_nat (z : (Mapping X Y).obj (op n)) (f : l ⟶ n) :
    fam ((Mapping X Y).map f.op z) = (stdSimplex.map f ▷ _) ≫ fam z := by
  unfold fam
  rw [← yonedaEquiv_symm_naturality_left, uncurry_natural_left]
  rfl

lemma fam_inj {z w : (Mapping X Y).obj (op n)} (e : fam z = fam w) : z = w :=
  SSet.yonedaEquiv.symm.injective (uncurry_injective ((cancel_epi (β_ _ _).hom).mp e))

lemma fam_core [Y.Quasicategory] (z : (Mapping X Y).obj (op n)) :
    CoreFamily (fam z) ↔ z ∈ (SmallCategories.core (Mapping X Y)).obj (op n) := by
  have he (e : ⦋1⦌ ⟶ n) (x : Vertex X) :
      (evaluate Y x).app _ ((Mapping X Y).map e.op z) =
      (fam z).app _ (stdSimplex.objEquiv.symm e, X.σ 0 x) := by
    have k := congrArg SSet.yonedaEquiv (Pointwise.Prism.evaluate_un ((Mapping X Y).map e.op z) x)
    rw [Equiv.apply_symm_apply,Pointwise.Prism.un,← yonedaEquiv_symm_naturality_left,uncurry_natural_left] at k
    refine k.trans ?_
    have a : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by ext k : 3; exact Subsingleton.elim (α:=Fin 1) _ _
    change _ = (fam z).app _ (stdSimplex.objEquiv.symm e, X.map (SimplexCategory.σ 0).op x)
    rw [a]
    change (fam z).app _ (stdSimplex.objEquiv.symm (𝟙 _ ≫ e), X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) = _
    rw [Category.id_comp]
  constructor
  · intro h e
    apply Pointwise.detect
    intro x
    rw [he]; exact h e x
  · intro h e x
    rw [← he]
    exact good_map (evaluate Y x) (h e)

def pack (q : Family n X Y) : (Mapping X Y).obj (op n) :=
  SSet.yonedaEquiv (curry ((β_ _ _).inv ≫ q))

lemma fam_pack (q : Family n X Y) : fam (pack q) = q := by
  rw [pack,fam,Equiv.symm_apply_apply,uncurry_curry,Iso.hom_inv_id_assoc]

lemma run_at (f : Family n X Y) (a : l ⟶ n) (x : X.obj (op l)) :
    f.app _ (stdSimplex.objEquiv.symm a,x) = run ((stdSimplex.map a ▷ X) ≫ f) x := by
  have aq : (stdSimplex.map a).app (op l) (stdSimplex.objEquiv.symm (𝟙 l)) = stdSimplex.objEquiv.symm a := by
    apply stdSimplex.objEquiv.injective
    exact (Category.id_comp a).trans (stdSimplex.objEquiv.{u}.apply_symm_apply a).symm
  rw [← aq];rfl

structure Dot : Type (u+1)
instance : Category.{0} Dot.{u} where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

abbrev J := nerve Dot.{u}
abbrev dot : Vertex J.{u} := nerveEquiv.symm ⟨⟩
lemma dot_ext (a b : J.{u}.obj (op n)) : a = b := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro i; cases a.obj i; cases b.obj i; rfl
  · intro i j f; exact Subsingleton.elim (α := Unit) _ _

variable {C T U : SSet.{u+1}} {x y : Vertex C}
def asPrism (a : T ⟶ mappingSpace x y) :
    MappingCore.Prism T (SSet.const (X:=J.{u}) x) (SSet.const y) := by
  refine ⟨snd _ _ ≫ uncurry (a ≫ forgetEndpoints _ _),?_,?_⟩
  · change snd J T ≫ (atEnd 0 T ≫ uncurry _) = _
    erw [(condition a).1]
    rfl
  · change snd J T ≫ (atEnd 1 T ≫ uncurry _) = _
    erw [(condition a).2]
    rfl

def asMap (q : MappingCore.Prism T (SSet.const (X:=J.{u}) x) (SSet.const y)) :
    T ⟶ mappingSpace x y := by
  refine makePath (toUnit _) (lift (SSet.const dot) (𝟙 _) ≫ q.val) ⟨?_,?_⟩
  · change lift (SSet.const dot) (𝟙 _) ≫ ((J ◁ atEnd 0 T) ≫ q.val) = _
    rw [q.property.1]; rfl
  · change lift (SSet.const dot) (𝟙 _) ≫ ((J ◁ atEnd 1 T) ≫ q.val) = _
    rw [q.property.2]; rfl

lemma asPrism_inj {a b : T ⟶ mappingSpace x y} (e : asPrism a = asPrism b) : a = b := by
  apply over_ext
  · ext; rfl
  apply uncurry_injective
  exact congrArg (fun q => lift (SSet.const dot) (𝟙 _) ≫ q.val) e

lemma asPrism_map (q : MappingCore.Prism T (SSet.const (X:=J.{u}) x) (SSet.const y)) :
    asPrism (asMap q) = q := by
  apply Subtype.ext
  change snd _ _ ≫ uncurry (curry (lift (SSet.const dot) (𝟙 _) ≫ q.val)) = _
  rw [uncurry_curry]
  ext n z
  exact congrArg (fun a => q.val.app n (a,z.2)) (dot_ext _ _)

lemma asPrism_pre (f : U ⟶ T) (a : T ⟶ mappingSpace x y) :
    (asPrism (f ≫ a)).val = (J ◁ Δ[1] ◁ f) ≫ (asPrism a).val := by
  change snd _ _ ≫ uncurry ((f ≫ a) ≫ forgetEndpoints _ _) = _
  rw [Category.assoc,uncurry_natural_left]; rfl

section
variable {x y : Vertex Categories.{u}}
abbrev core (x y : Vertex Categories.{u}) :=
  (SmallCategories.core (Mapping (underlying x) (underlying y))).toSSet
abbrev lifted (x y : Vertex Categories.{u}) := up (core x y)
abbrev Rows (T : SSet.{u+1}) (x y : Vertex Categories.{u}) :=
  Cross T (SSet.const (X:=J) x) (SSet.const y)

def key (q : Rows T x y) (w : At J T n) {i j : Index n} {s : Mot.Flag n m}
    (h : Admissible i j s) (e : time w i = 0) (v : time w j = 1) :
    (core x y).obj (op m) := by
  have : (underlying y).Quasicategory := (y.ob 0).property
  refine ⟨pack (X:=underlying x) (Y:=underlying y) (q.val w.1 (label w) w.2.2 h e v), (fam_core _).mp ?_⟩
  erw [fam_pack]; exact q.inv _ _ _ h e v

lemma pack_nat (q : Family m X Y) (f : l ⟶ m) :
    pack ((stdSimplex.map f ▷ _) ≫ q) = (Mapping X Y).map f.op (pack q) := by
  apply fam_inj
  rw [fam_nat,fam_pack,fam_pack]

lemma key_nat (q : Rows T x y) (w : At J T n) {i j : Index n} {s : Mot.Flag n m}
    (h : Admissible i j s) (e : time w i = 0) (v : time w j = 1) (f : l ⟶ m) :
    key q w (preFlag h f) e v = (core x y).map f.op (key q w h e v) := by
  apply Subtype.ext
  refine Eq.trans ?_ (pack_nat (X:=underlying x) (Y:=underlying y) (q.val w.1 (label w) w.2.2 h e v) f)
  exact congrArg (pack (X:=underlying x) (Y:=underlying y) (n:=l)) (q.nat _ _ _ h e v f (preFlag h f))

lemma key_eq (q : Rows T x y) (w : At J T n) {i j i' j' : Index n} {s t : Mot.Flag n m}
    (h : Admissible i j s) (g : Admissible i' j' t)
    (e : time w i = 0) (v : time w j = 1) (e' : time w i' = 0) (v' : time w j' = 1)
    (p : ∀ {l} (f : l ⟶ m) z, run (q.val w.1 (label w) w.2.2 (preFlag h f) e v) z =
      run (q.val w.1 (label w) w.2.2 (preFlag g f) e' v') z) :
    key q w h e v = key q w g e' v' := by
  apply Subtype.ext
  dsimp only [key]
  apply congrArg (pack (X:=underlying x) (Y:=underlying y) (n:=m))
  ext l z
  obtain ⟨a,ha⟩ := stdSimplex.objEquiv.symm.surjective z.1
  change (q.val w.1 (label w) w.2.2 h e v).app l (z.1,z.2) = (q.val w.1 (label w) w.2.2 g e' v').app l (z.1,z.2)
  erw [← ha,run_at,run_at,← q.nat _ _ _ h e v a (preFlag h a),← q.nat _ _ _ g e' v' a (preFlag g a)]
  exact p _ _

variable [hn : (core x y).KanComplex]
abbrev pt : Space.{u} := ⟨𝟙_ SSet, unitKan⟩
abbrev kSpace (x y : Vertex Categories.{u}) [(core x y).KanComplex] : Space.{u} :=
  ⟨core x y, inferInstance⟩
abbrev Br (T : SSet.{u+1}) (x y : Vertex Categories.{u}) [(core x y).KanComplex] :=
  Bridge (fixed J pt) (fixed J (kSpace x y)) T

def expand (q : Rows T x y) : Br T x y where
  send w _ _ _ _ h e v _ := key q w h e v
  nat w _ _ _ _ h e v _ f _ := key_nat q w h e v f
  reindex := by
    intro n w l f i j m s h e v
    apply heq_of_eq
    funext z
    apply Subtype.ext
    exact congrArg (pack (X:=underlying x) (Y:=underlying y) (n:=m)) (q.pre w.1 (label w) w.2.2 f h e v)
  before := by
    intro n w i j k m s t r h g d u e v p z
    apply key_eq q w d g e p v p
    intro l a z
    have b := q.left w.1 (label w) w.2.2 (preFlag h a) (preFlag g a)
      (preFlag d a) (fun _ => u _) e v p z
    erw [row_const] at b
    exact b
  after := by
    intro n w i j k m s t r h g d u e v p z
    apply key_eq q w d h e p e v
    intro l a z
    have b := q.right w.1 (label w) w.2.2 (preFlag h a) (preFlag g a)
      (preFlag d a) (fun _ => u _) e v p z
    erw [row_const] at b
    exact b

abbrev point (x : N Dot.{u} n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n)) : At J T n :=
  (x,stdSimplex.objEquiv.symm p,z)

abbrev out (q : Br T x y) (w : At J T n) {i j : Index n} {s : Mot.Flag n m}
    (h : Admissible i j s) (e : time w i = 0) (v : time w j = 1) :
    (Mapping (underlying x) (underlying y)).obj (op m) :=
  (q.send w h e v PUnit.unit).val

lemma unpack_nat (q : Br T x y) (w : At J T n) {i j : Index n} {s : Mot.Flag n m}
    (h : Admissible i j s) (e : time w i = 0) (v : time w j = 1) (f : l ⟶ m) :
    fam (out q w (preFlag h f) e v) = (stdSimplex.map f ▷ _) ≫ fam (out q w h e v) := by
  have k : out q w (preFlag h f) e v =
      (Mapping (underlying x) (underlying y)).map f.op (out q w h e v) :=
    congrArg (fun z : (core x y).obj (op l) => z.val) (q.nat w h e v f PUnit.unit)
  exact (congrArg fam k).trans (fam_nat _ _)

lemma unpack_pre (q : Br T x y) (w : At J T n) (f : l ⟶ n) {i j : Index l} {s : Mot.Flag l m}
    (h : Admissible i j s) (e : time (pull w f) i = 0) (v : time (pull w f) j = 1) :
    fam (out q (pull w f) h e v) = fam (out q w (admissible_image f h) e v) := by
  have a : q.send (pull w f) h e v PUnit.unit = q.send w (admissible_image f h) e v PUnit.unit :=
    congrFun (eq_of_heq (q.reindex w f h e v)) PUnit.unit
  exact congrArg (fun z : (core x y).obj (op m) => fam z.val) a

def shrink (q : Br T x y) : Rows T x y where
  val a p z _ _ _ _ h e v := fam (out (x:=x) (y:=y) q (point (T:=T) a p z) h e v)
  inv := by
    intro n a p z i j m s h e v
    have : (underlying y).Quasicategory := (y.ob 0).property
    exact (fam_core (out (x:=x) (y:=y) q (point (T:=T) a p z) h e v)).mpr
      (q.send (point (T:=T) a p z) h e v PUnit.unit).property
  nat a p z _ _ _ _ h e v _ f _ := unpack_nat (x:=x) (y:=y) q (point (T:=T) a p z) h e v f
  pre a p z _ f _ _ _ _ h e v := unpack_pre (x:=x) (y:=y) q (point (T:=T) a p z) f h e v
  left := by
    intro n a p z i j k m s t r h g d u e v w y'
    erw [row_const]
    exact congrArg (fun z : (core x y).obj (op m) => run (fam z.val) y')
      (q.before (point (T:=T) a p z) h g d u e v w PUnit.unit)
  right := by
    intro n a p z i j k m s t r h g d u e v w y'
    erw [row_const]
    exact congrArg (fun z : (core x y).obj (op m) => run (fam z.val) y')
      (q.after (point (T:=T) a p z) h g d u e v w PUnit.unit)

lemma expand_shrink (q : Br T x y) : expand (shrink q) = q := by
  apply Bridge.ext
  intro n z a b m s h e v t
  apply Subtype.ext
  apply fam_inj (X:=underlying x) (Y:=underlying y) (n:=m)
  exact fam_pack (fam (out (x:=x) (y:=y) q z h e v))

lemma shrink_expand (q : Rows T x y) : shrink (expand q) = q := by
  have ext {u v : Rows T x y} (e : @u.val = @v.val) : u = v := by
    cases u; cases v; congr 1
  apply ext
  funext n a p z i j m s h e v
  exact fam_pack (X:=underlying x) (Y:=underlying y) (q.val a p z h e v)

omit hn in
lemma read_write (q : Rows T x y) : read (write q) = q := by
  have ext {u v : Rows T x y} (e : @u.val = @v.val) : u = v := by
    cases u; cases v; congr 1
  apply ext
  funext n a p z i j m s h e v
  exact extract_write q _ _ _ h e v

def via (a : T ⟶ mappingSpace x y) : Br T x y := expand (read (asPrism a))
def back (q : Br T x y) : T ⟶ mappingSpace x y := asMap (write (shrink q))
lemma via_back (q : Br T x y) : via (back q) = q := by
  rw [via,back,asPrism_map,read_write,expand_shrink]
lemma via_inj {a b : T ⟶ mappingSpace x y} (e : via a = via b) : a = b := by
  have k := congrArg (fun q => write (shrink q)) e
  rw [via,via,shrink_expand,shrink_expand,write_read,write_read] at k
  exact asPrism_inj k

lemma via_pre (f : U ⟶ T) (a : T ⟶ mappingSpace x y) :
    via (f ≫ a) = (via a).change f := by
  apply Bridge.ext
  intro n z i j m s h e v t
  apply Subtype.ext
  apply congrArg (pack (X:=underlying x) (Y:=underlying y) (n:=m))
  apply eq_of_heq
  refine (jump_heq (asPrism (f ≫ a)) z.1 (label z) z.2.2 h e v).trans (HEq.trans ?_
    (jump_heq (asPrism a) z.1 (label z) (f.app _ z.2.2) h e v).symm)
  unfold sample
  rw [asPrism_pre]
  rfl

abbrev HSpace (x y : Vertex Categories.{u}) [(core x y).KanComplex] :=
  mappingSpace (vertex pt) (vertex (kSpace x y))

def toSpace (a : T ⟶ mappingSpace x y) : T ⟶ HSpace x y := asMap (encode (via a))

lemma toSpace_inj {a b : T ⟶ mappingSpace x y} (e : toSpace a = toSpace b) : a = b := by
  have h := congrArg asPrism e
  rw [toSpace,toSpace,asPrism_map,asPrism_map] at h
  exact via_inj ((equivalence _ _ _).injective h)

lemma toSpace_surj (a : T ⟶ HSpace x y) : ∃ b, toSpace b = a := by
  refine ⟨back (x:=x) (y:=y) (decode (asPrism a)),asPrism_inj ?_⟩
  rw [toSpace,asPrism_map,via_back]
  exact encode_decode _

lemma toSpace_pre (f : U ⟶ T) (a : T ⟶ mappingSpace x y) :
    toSpace (f ≫ a) = f ≫ toSpace a := by
  apply asPrism_inj
  apply Subtype.ext
  rw [asPrism_pre,toSpace,toSpace,asPrism_map,asPrism_map,via_pre,encode_change]

def unitIso (A : SSet.{u}) : A ≅ Mapping (𝟙_ SSet) A where
  hom := curry (snd _ _)
  inv := (λ_ _).inv ≫ uncurry (𝟙 _)
  hom_inv_id := by
    have e := uncurry_natural_left (curry (snd (𝟙_ SSet.{u}) A)) (𝟙 _)
    rw [Category.comp_id,uncurry_curry] at e
    exact congrArg ((λ_ A).inv ≫ ·) e.symm
  inv_hom_id := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry]
    rfl
abbrev sourceIso (x y : Vertex Categories.{u}) [(core x y).KanComplex] :
    lifted x y ≅ MotMappingEnriched.lifted pt (kSpace x y) :=
  SSet.uliftFunctor.mapIso (unitIso _)
lemma unit_eval (A : SSet.{u}) (z : A.obj (op m)) :
    run (fam ((unitIso A).hom.app _ z)) PUnit.unit = z := by
  rw [fam, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left]
  change run (_ ≫ _ ≫ uncurry (curry (snd (𝟙_ SSet) A))) _ = _
  rw [uncurry_curry]
  exact SSet.yonedaEquiv.apply_symm_apply z

abbrev spaceRev (x y : Vertex Categories.{u}) [(core x y).KanComplex] :
    MotMappingEnriched.lifted pt (kSpace x y) ⟶ HSpace x y :=
  MotMappingEnriched.reverse (vertex pt) (vertex (kSpace x y))

def reverseAux (x y : Vertex Categories.{u}) [(core x y).KanComplex] :
    lifted x y ⟶ mappingSpace x y :=
  back (x:=x) (y:=y) (decode (asPrism ((sourceIso x y).hom ≫ spaceRev x y)))

lemma toSpace_reverse : toSpace (reverseAux x y) = (sourceIso x y).hom ≫ spaceRev x y := by
  apply asPrism_inj
  rw [toSpace,asPrism_map,reverseAux,via_back]
  exact encode_decode _

lemma space_test : Kan.WeakTest (spaceRev x y) :=
  MotMappingEnriched.Resolution.reverse_test (vertex pt) (vertex (kSpace x y))

lemma weakAux [Categories.{u}.Quasicategory] : Mot.WeakEquivalence (reverseAux x y) := by
  have : (lifted x y).KanComplex := MotMappingEnriched.liftKan _
  have := mappingKan x y
  apply MotMappingEnriched.weak_of_boundary
  intro n a b w
  have k : (a ≫ (sourceIso x y).hom) ≫ spaceRev x y = ∂Δ[n].ι ≫ toSpace b := by
    rw [Category.assoc,← toSpace_reverse,← toSpace_pre,w,toSpace_pre]
  obtain ⟨d,H,e,r,s,t⟩ := space_test (x:=x) (y:=y) n (a ≫ (sourceIso x y).hom) (toSpace b) k
  obtain ⟨p,hp⟩ := toSpace_surj H
  refine ⟨d ≫ (sourceIso x y).inv,p,?_,toSpace_inj ?_,toSpace_inj ?_,toSpace_inj ?_⟩
  · rw [← Category.assoc,e,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · rw [toSpace_pre,hp,r,toSpace_pre,toSpace_reverse,Category.assoc,Iso.inv_hom_id_assoc]
  · rw [toSpace_pre,hp,s]
  · rw [toSpace_pre,hp,t,toSpace_pre,toSpace_pre,toSpace_reverse,Category.assoc]

def special (x y : Vertex Categories.{u}) [(core x y).KanComplex] :=
  asPrism ((sourceIso x y).hom ≫ spaceRev x y)

lemma special_cell (w : At J (lifted x y) n) :
    (special x y).val.app (op n) w = MotMappingEnriched.coherent (label w) pt (kSpace x y)
      (fam ((unitIso (core x y)).hom.app _ w.2.2.down)) := by
  have d : (special x y).val = snd _ _ ≫ (Δ[1] ◁ (sourceIso x y).hom) ≫
      MotMappingEnriched.prism pt (kSpace x y) :=
    congrArg (snd _ _ ≫ ·) (MotMappingEnriched.Resolution.map_reverse (vertex pt)
      (vertex (kSpace x y)) (sourceIso x y).hom)
  rw [d]
  rfl

lemma special_out (w : At J (lifted x y) n) {i j : Index n} {s : Mot.Flag n m}
    (h : Admissible i j s) (e : time w i = 0) (v : time w j = 1) :
    out (x:=x) (y:=y) (decode (special x y)) w h e v =
      (Mapping (underlying x) (underlying y)).map
        (MotMappingEnriched.lastLower (label w) h e).op w.2.2.down.val := by
  let a := MotMappingEnriched.lastLower (label w) h e
  let z : (core x y).obj (op n) := w.2.2.down
  let F := fam ((unitIso (core x y)).hom.app _ z)
  have eq : HEq (readRow (special x y) w h) (run ((stdSimplex.map a ▷ _) ≫ F)) := by
    unfold readRow
    rw [special_cell]
    exact MotMappingEnriched.Resolution.select_cross pt (kSpace x y) _ _
      (MotMappingEnriched.ordered (label w) h)
      (fun i _ => (stdSimplex.map (MotMappingEnriched.lastLower (label w) h i) ▷ _) ≫ F) e v
  have E : (decode (special x y)).send w h e v PUnit.unit = (core x y).map a.op z := by
    refine (congrFun (eq_of_heq ((readCross_heq w (special x y) h e v).trans eq)) PUnit.unit).trans ?_
    have e' := unit_eval (core x y) ((core x y).map a.op z)
    rw [NatTrans.naturality_apply,fam_nat _ a] at e'
    exact e'
  exact congrArg (fun b : (core x y).obj (op m) => b.val) E

lemma extract_reverseAux (a : N Dot.{u} n) (p : n ⟶ ⦋1⦌) (z : (lifted x y).obj (op n))
    {i j : Index n} {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    extract (asPrism (reverseAux x y)) a p z h e v =
      (stdSimplex.map (MotMappingEnriched.lastLower p h e) ▷ _) ≫ fam z.down.val := by
  rw [reverseAux,back,asPrism_map,extract_write]
  exact (congrArg fam (special_out (x:=x) (y:=y) (point (T:=lifted x y) a p z) h e v)).trans
    (fam_nat z.down.val (MotMappingEnriched.lastLower p h e))

end

lemma coreCatKan (x y : Vertex Categories.{u}) : (core x y).KanComplex := by
  have : (underlying y).Quasicategory := (y.ob 0).property
  exact coreKan _

def reverse (x y : Vertex Categories.{u}) : lifted x y ⟶ mappingSpace x y :=
  @reverseAux _ _ (coreCatKan x y)
lemma weak [Categories.{u}.Quasicategory] (x y : Vertex Categories.{u}) :
    Mot.WeakEquivalence (reverse x y) := by
  have := coreCatKan x y
  exact weakAux

lemma mixed {x y : Vertex Categories.{u}} (p : n ⟶ ⦋1⦌) (z : (lifted x y).obj (op n))
    {i j : Index n} {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    HEq (((uncurry (reverse x y ≫ forgetEndpoints _ _)).app (op n)
      (stdSimplex.objEquiv.symm p,z)).act i j m s h)
      ((stdSimplex.map (MotMappingEnriched.lastLower p h e) ▷ _) ≫ fam z.down.val) := by
  have := coreCatKan x y
  let a : N Dot.{u} n := (SSet.const (X:=J) dot).app _ ((Functor.const _).obj (⟨⟩ : Dot.{u}))
  exact (jump_heq (asPrism (reverse x y)) a p z h e v).symm.trans
    (heq_of_eq (extract_reverseAux (x:=x) (y:=y) a p z h e v))
end GeoVolumeTwo.MotMonoidal.Hom

end

/-!
## The active cocone and its composition triangles

The choice of a composite does not affect the colimit property.
We construct a strict composite and compute its action in families.
-/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.Mot.MappingUniversal GeoVolumeTwo.MotMappingCore.Pointwise.Comparison
open GeoVolumeTwo.MotMappingPointwise.Border
open Coherence (ConeAt)
open Input
variable {E A J : SSet.{u}}

lemma replaceLeg [E.Quasicategory] (F : A ⟶ E) (z : Vertex E) (W W' : A ⟶ Tri E)
    (l : W ≫ edgeRestriction E 2 = W' ≫ edgeRestriction E 2)
    (r : W ≫ edgeRestriction E 0 = W' ≫ edgeRestriction E 0)
    (s : (W ≫ edgeRestriction E 1) ≫ src E = F)
    (t : (W ≫ edgeRestriction E 1) ≫ tgt E = SSet.const z)
    (hc : ConeAt F z (W' ≫ edgeRestriction E 1)) :
    ConeAt F z (W ≫ edgeRestriction E 1) := by
  obtain ⟨c,hc,ec,g⟩ := hc
  obtain ⟨d,hd,ed⟩ := realizeCocone F z _ s t
  let X := Mapping A E
  have : InnerFibration (toUnit X) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).mp inferInstance
  let u := deg 0 (W ≫ edgeRestriction E 2)
  let e := (Pointwise.flip A E 2).symm
  obtain ⟨m,h₀,h₁,h₃,_⟩ := lift32 (toUnit X) PUnit.unit (e W') (e W) (e u)
    (by unfold e; rw [face_flip,face_flip,r])
    (by unfold e u; rw [face_flip,face_flip,degId 0 _ 0 (.inl rfl),l])
    (by unfold e u; rw [face_flip,face_flip,degId 0 _ 1 (.inr rfl)]) rfl rfl rfl
  let v := Pointwise.flip A E 2 (X.δ 2 m)
  refine ⟨d,hd,ed,(Coherence.triangleTransfer F d c (hc.trans hd.symm) v ?_ ?_ ?_ ?_).mpr g⟩
  · have k : v ≫ edgeRestriction E 2 = u ≫ edgeRestriction E 2 := by
      apply (Pointwise.flip A E 1).symm.injective
      unfold v
      rw [← face_flip,← face_flip,Equiv.symm_apply_apply]
      exact (δ_comp_δ_apply (i := 2) (j := 2) (by decide) m).symm.trans (congrArg (X.δ 2) h₃)
    rw [k]
    unfold u
    rw [Coherence.degStart,← (faceEnds W).1,s]
  · rw [ec]
    apply (Pointwise.flip A E 1).symm.injective
    unfold v
    rw [← face_flip,← face_flip,Equiv.symm_apply_apply]
    exact (δ_comp_δ_apply (i := 0) (j := 1) (by decide) m).trans (congrArg (X.δ 1) h₀)
  · rw [ed]
    apply (Pointwise.flip A E 1).symm.injective
    unfold v
    rw [← face_flip,← face_flip,Equiv.symm_apply_apply]
    exact (δ_comp_δ_apply (i := 1) (j := 1) (by decide) m).trans (congrArg (X.δ 1) h₁)
  · rw [ed,t,hd]

end GeoVolumeTwo.MotMonoidal.Active

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.Mot.MappingUniversal GeoVolumeTwo.MotMappingCore.Pointwise.Comparison
open GeoVolumeTwo.MotMappingPointwise.Border
open Coherence (ConeAt)
open Input

variable (K : SSet.{u}) (hK : K.Quasicategory)
variable {b : PointedArity.{u+1}} {x y z : Live b}

def strictObj (x : Live b) : Fin 3 → InfinityCategory.{u}
  | 0 => ⟨X K x, Label.quasi K _ hK⟩
  | 1 => ⟨Slots.space K x.val.left.size, Slots.quasi K hK _⟩
  | 2 => ⟨Slots.space K b.size, Slots.quasi K hK _⟩

def strictArrow (f : x ⟶ y) (i j : Fin 3) (h : i ≤ j) :
    (strictObj K hK x i).val ⟶ (strictObj K hK y j).val :=
  match i,j with
  | 0,0 => push K f
  | 0,1 => push K f ≫ Label.useSlots K _
  | 0,2 => q K x
  | 1,1 => Slots.send K (incl.map f.left)
  | 1,2 => Slots.send K x.val.hom
  | 2,2 => 𝟙 _
  | 1,0 | 2,0 | 2,1 => False.elim (by revert h; decide)

lemma strictArrow_id (x : Live b) (i : Fin 3) : strictArrow K hK (𝟙 x) i i le_rfl = 𝟙 _ := by
  fin_cases i
  · rfl
  · change Slots.send K (incl.map (𝟙 x.val.left)) = _
    rw [incl.map_id]; exact Slots.send_id K _
  · rfl

lemma strictArrow_comp (f : x ⟶ y) (g : y ⟶ z) (i j k : Fin 3) (h : i ≤ j) (l : j ≤ k) :
    strictArrow K hK (f ≫ g) i k (h.trans l) = strictArrow K hK f i j h ≫ strictArrow K hK g j k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> (try first | contradiction | rfl)
  · exact (push_q K f).symm
  · exact Label.step_comp K hK f.left g.left 0 1 1 (by decide) le_rfl
  · exact (push_q K f).symm
  · exact Label.step_comp K hK f.left g.left 1 1 1 le_rfl le_rfl
  · change Slots.send K x.val.hom = Slots.send K (incl.map f.left) ≫ Slots.send K y.val.hom
    rw [← Slots.send_comp]
    exact congrArg (fun a : incl.obj x.val.left ⟶ b => Slots.send K a)
      (CostructuredArrow.w f).symm

def simplex {l : SimplexCategory} (x : ComposableArrows (Live b) l.len)
    (p : l ⟶ ⦋2⦌) : CoherentSimplex Quasicategory true l where
  ob i := strictObj K hK (x.obj i) (p.toOrderHom i)
  act i j _ _ h := snd _ _ ≫ strictArrow K hK
    (x.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2))) _ _
    (p.toOrderHom.monotone (((h.2 0).2.2 (h.2 0).1).2))
  inv _ _ _ _ h _ _ y := good_map (strictArrow K hK
    (x.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2))) _ _
    (p.toOrderHom.monotone (((h.2 0).2.2 (h.2 0).1).2))) (goodConstant _ y)
  natural _ _ _ _ _ _ _ _ := rfl
  unit i m _ _ _ y := by
    have w : strictArrow K hK (x.map (𝟙 i)) (p.toOrderHom i) _ le_rfl = 𝟙 _ :=
      by rw [x.map_id,strictArrow_id]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w (op m)) y
  comp i j k m _ _ _ h g _ _ y := by
    let f : i ⟶ j := homOfLE (((h.2 0).2.2 (h.2 0).1).2)
    let q : j ⟶ k := homOfLE (((g.2 0).2.2 (g.2 0).1).2)
    let s := p.toOrderHom.monotone (leOfHom f)
    let t := p.toOrderHom.monotone (leOfHom q)
    have w : strictArrow K hK (x.map (f ≫ q)) _ _ (s.trans t) =
        strictArrow K hK (x.map f) _ _ s ≫ strictArrow K hK (x.map q) _ _ t :=
      by rw [x.map_comp,strictArrow_comp]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w (op m)) y

def strictPrism (b : PointedArity.{u+1}) : Δ[2] ⊗ nerve (Live b) ⟶ Categories.{u} where
  app _ := ↾fun x => simplex K hK x.2 (stdSimplex.objEquiv x.1)
  naturality _ _ _ := rfl

def strict (b : PointedArity.{u+1}) : nerve (Live b) ⟶ Tri Categories.{u} :=
  curry (strictPrism K hK b)

lemma leftObj (x : Live b) (i : Fin 2) :
    strictObj K hK x ((SimplexCategory.δ 2).toOrderHom i) = Label.side K hK x.val.left i := by
  fin_cases i <;> rfl

lemma leftAct (m : SimplexCategory) (f : x ⟶ y) (i j : Fin 2) (h : i ≤ j) :
    HEq (snd (stdSimplex.obj m) _ ≫ strictArrow K hK f _ _ ((SimplexCategory.δ 2).toOrderHom.monotone h))
      (snd (stdSimplex.obj m) _ ≫ Label.step K hK f.left i j h) := by
  fin_cases i <;> fin_cases j <;> rfl

lemma strict_left (b : PointedArity.{u+1}) :
    strict K hK b ≫ edgeRestriction Categories 2 = index b ≫ Label.unitMap K hK := by
  apply uncurry_injective
  rw [edgeRestriction,uncurry_pre_app,strict,uncurry_curry,Label.unitMap,uncurry_natural_left,
    uncurry_curry]
  ext m z
  apply Split.smp_ext
  · funext i
    exact leftObj K hK (z.2.obj i) (stdSimplex.asOrderHom z.1 i)
  · intro i j l s h
    exact leftAct K hK l (z.2.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2))) _ _
      ((stdSimplex.asOrderHom z.1).monotone (((h.2 0).2.2 (h.2 0).1).2))

lemma rightObj (x : Live b) (i : Fin 2) :
    strictObj K hK x ((SimplexCategory.δ 0).toOrderHom i) =
    ⟨Slots.space K (ArrowNerve.endObj x.val i).size,Slots.quasi K hK _⟩ := by
  fin_cases i <;> rfl

lemma rightAct (m : SimplexCategory) (f : x ⟶ y) (i j : Fin 2) (h : i ≤ j) :
    HEq (snd (stdSimplex.obj m) _ ≫ strictArrow K hK f _ _ ((SimplexCategory.δ 0).toOrderHom.monotone h))
      (snd (stdSimplex.obj m) _ ≫ Slots.send K (ArrowNerve.step f i j h)) := by
  fin_cases i <;> fin_cases j <;> (try first | rfl | contradiction)
  apply heq_of_eq
  exact congrArg (snd (stdSimplex.obj m) _ ≫ ·) (Slots.send_id K b.size).symm

lemma strict_right (b : PointedArity.{u+1}) :
    strict K hK b ≫ edgeRestriction Categories 0 = project b ≫ act (Slots.diagram K hK) := by
  apply uncurry_injective
  rw [edgeRestriction,uncurry_pre_app,strict,uncurry_curry,act,uncurry_natural_right,
    project,uncurry_natural_left,uncurry_curry]
  ext m z
  apply Split.smp_ext
  · funext i
    exact rightObj K hK (z.2.obj i) (stdSimplex.asOrderHom z.1 i)
  · intro i j l s h
    exact rightAct K hK l (z.2.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2))) _ _
      ((stdSimplex.asOrderHom z.1).monotone (((h.2 0).2.2 (h.2 0).1).2))

abbrev leg (b : PointedArity.{u+1}) : nerve (Live b) ⟶ Arr Categories.{u} :=
  strict K hK b ≫ edgeRestriction Categories 1

lemma strict_action {n m : SimplexCategory} (x : ComposableArrows (Live b) n.len)
    (p : n ⟶ ⦋1⦌) {i j : Index n} {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    HEq (((uncurry (leg K hK b)).app (op n) (stdSimplex.objEquiv.symm p,x)).act i j m s h)
      (snd (stdSimplex.obj m) _ ≫ q K (x.obj i)) := by
  rw [leg,edgeRestriction,uncurry_pre_app,strict,uncurry_curry]
  have a (f : x.obj i ⟶ x.obj j) (u w : Fin 2) (k : u ≤ w) (eu : u = 0) (ew : w = 1) :
      HEq (snd (stdSimplex.obj m) _ ≫ strictArrow K hK f _ _
        ((SimplexCategory.δ 1).toOrderHom.monotone k))
        (snd (stdSimplex.obj m) _ ≫ q K (x.obj i)) := by
    subst u w; rfl
  exact a (x.map (homOfLE (((h.2 0).2.2 (h.2 0).1).2))) _ _
    (p.toOrderHom.monotone (((h.2 0).2.2 (h.2 0).1).2)) e v

lemma strict_src (b : PointedArity.{u+1}) :
    leg K hK b ≫ src _ = index b ≫ Label.diagram K hK := by
  rw [leg,(faceEnds _).1,strict_left,Category.assoc,Label.unitSrc]

lemma strict_tgt (b : PointedArity.{u+1}) :
    leg K hK b ≫ tgt _ = SSet.const ((Slots.diagram K hK).app _ (nerveEquiv.symm b)) := by
  have d : project b ≫ tgt _ = SSet.const (nerveEquiv.symm b) := by
    rw [project,Category.assoc,tgt,← end_uncurry,uncurry_curry]
    rfl
  rw [leg,(faceEnds _).2.1,strict_right,tgt,ev,d]
  exact SSet.const_comp _ _

lemma of_strict [Categories.{u}.Quasicategory]
    (h : ∀ b : PointedArity.{u+1}, ConeAt (index b ≫ Label.diagram K hK)
      ((Slots.diagram K hK).app _ (nerveEquiv.symm b)) (leg K hK b)) :
    Orbits K hK := by
  intro b W l r
  exact replaceLeg _ _ W (strict K hK b) (l.trans (strict_left K hK b).symm)
    (r.trans (strict_right K hK b).symm)
    (by rw [(faceEnds _).1,l,← strict_left,← (faceEnds _).1]; exact strict_src K hK b)
    (by rw [(faceEnds _).2.1,r,← strict_right,← (faceEnds _).2.1]; exact strict_tgt K hK b)
    (h b)

end GeoVolumeTwo.MotMonoidal.Active

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.MotYonedaFree Transport Contraction
open GeoVolumeTwo.Mot.MappingUniversal GeoVolumeTwo.MotMappingCore.Pointwise.Comparison
open GeoVolumeTwo.MotMappingPointwise.Border
open Input.Split

namespace Paste
variable (K : SSet.{u}) (hK : K.Quasicategory) {b : PointedArity.{u+1}}
variable {n m l : SimplexCategory} {i j k : Index n}
variable {T : SSet.{u+1}} {y : Vertex Categories.{u}}

abbrev apex (b : PointedArity.{u+1}) : Vertex Categories.{u} := (Slots.diagram K hK).app _ (nerveEquiv.symm b)
abbrev base (b : PointedArity.{u+1}) := index b ≫ Input.Label.diagram K hK
abbrev point (n : SimplexCategory) : N Hom.Dot.{u} n :=
  (CategoryTheory.Functor.const _).obj (⟨⟩ : Hom.Dot.{u})

abbrev lower (x : N (Live b) n) (u : n ⟶ ⦋1⦌) :=
  simplex K hK x (u ≫ SimplexCategory.δ 1)

def cone (x : Live b) (i : Fin 2) :
    (strictObj K hK x ((SimplexCategory.δ 1).toOrderHom i)).val ⟶ Slots.space K b.size :=
  match i with
  | 0 => q K x
  | 1 => 𝟙 _

lemma cone_nat {x x' : Live b} (f : x ⟶ x') (i j : Fin 2) (h : i ≤ j) :
    strictArrow K hK f _ _ ((SimplexCategory.δ 1).toOrderHom.monotone h) ≫ cone K hK x' j =
    cone K hK x i := by
  fin_cases i <;> fin_cases j
  · exact push_q K f
  · rfl
  · contradiction
  · rfl

variable (a : T ⟶ mappingSpace (apex K hK b) y)
abbrev data := read (Hom.asPrism a)

def mixed (x : N (Live b) n) (u p : n ⟶ ⦋1⦌) (z : T.obj (op n))
    {s : Mot.Flag n m} (h : Admissible i j s) (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    Family m ((lower K hK x u).ob i).val (y.ob 0).val :=
  (_ ◁ cone K hK (x.obj i) (u.toOrderHom i)) ≫ (data K hK a).val (point n) p z h e v

lemma mixed_inv (x : N (Live b) n) (u p : n ⟶ ⦋1⦌) (z : T.obj (op n))
    {s : Mot.Flag n m} (h : Admissible i j s) (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    CoreFamily (mixed K hK a x u p z h e v) := by
  intro w d
  have t := (data K hK a).inv (point n) p z h e v w ((cone K hK (x.obj i) (u.toOrderHom i)).app _ d)
  erw [← σ_naturality_apply] at t
  exact t

lemma mixed_left (x : N (Live b) n) (u p : n ⟶ ⦋1⦌) (z : T.obj (op n))
    {s t r : Mot.Flag n m} (h : Admissible i j s) (g : Admissible j k t) (d : Admissible i k r)
    (w : ∀ j, r j = s j ∪ t j) (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 0)
    (l : p.toOrderHom k = 1) (b : ((lower K hK x u).ob i).val.obj (op m)) :
    run (mixed K hK a x u p z d e l) b =
    run (mixed K hK a x u p z g v l) (run ((lower K hK x u).act i j m s h) b) := by
  have k := (data K hK a).left (point n) p z h g d w e v l
    ((cone K hK (x.obj i) (u.toOrderHom i)).app (op m) b)
  rw [row_const] at k
  refine k.trans ?_
  let f := x.map (homOfLE (admit_le h))
  have aq := ConcreteCategory.congr_hom (NatTrans.congr_app
    (cone_nat K hK f _ _ (u.toOrderHom.monotone (admit_le h))) (op m)) b
  exact congrArg (run ((data K hK a).val (point n) p z g v l)) aq.symm

lemma mixed_right (x : N (Live b) n) (u p : n ⟶ ⦋1⦌) (z : T.obj (op n))
    {s t r : Mot.Flag n m} (h : Admissible i j s) (g : Admissible j k t) (d : Admissible i k r)
    (w : ∀ j, r j = s j ∪ t j) (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1)
    (l : p.toOrderHom k = 1) (b : ((lower K hK x u).ob i).val.obj (op m)) :
    run (mixed K hK a x u p z d e l) b = run (mixed K hK a x u p z h e v) b := by
  have k := (data K hK a).right (point n) p z h g d w e v l
    ((cone K hK (x.obj i) (u.toOrderHom i)).app (op m) b)
  rw [row_const] at k
  exact k

def cell (x : N (Live b) n) (u p : n ⟶ ⦋1⦌) (z : T.obj (op n)) : Smp n where
  ob i := side ((lower K hK x u).ob i) (y.ob 0) (p.toOrderHom i)
  act i j m s h := chooseAct _ _ (p.toOrderHom.monotone (admit_le h))
    ((lower K hK x u).act i j m s h) (snd _ _) (mixed K hK a x u p z h)
  inv := by
    intro i j m s h _
    apply chooseInv
    · exact (lower K hK x u).inv i j m s h rfl
    · exact fun _ d => goodConstant _ d
    · exact mixed_inv K hK a x u p z h
  natural := by
    intro i j m s h l f g
    apply chooseNat
    · exact (lower K hK x u).natural i j m s h l f g
    · rfl
    · intro e v
      unfold mixed
      rw [(data K hK a).nat _ _ _ h e v f g]
      rfl
  unit := by
    intro i m s h d
    apply chooseUnit
    · exact (lower K hK x u).unit i m s h d
    · exact fun _ => rfl
  comp := by
    intro i j k m s t r h g d w
    apply chooseComp
    · exact (lower K hK x u).comp i j k m s t r h g d w
    · exact fun _ => rfl
    · exact mixed_left K hK a x u p z h g d w
    · exact mixed_right K hK a x u p z h g d w

lemma cell_nat (x : N (Live b) n) (u p : n ⟶ ⦋1⦌) (z : T.obj (op n)) (f : l ⟶ n) :
    cell K hK a (sub x f) (f ≫ u) (f ≫ p) (T.map f.op z) =
      CoherentSimplex.restrict f (cell K hK a x u p z) := by
  refine smp_ext _ _ rfl ?_
  intro i j m s h
  apply heq_of_eq
  dsimp only [cell,CoherentSimplex.restrict]
  congr 1
  funext e v
  unfold mixed
  have hn := (data K hK a).pre (point n) p z f h e v
  exact congrArg ((_ ◁ cone K hK _ _) ≫ ·) hn

def page : nerve (Live b) ⊗ (Δ[2] ⊗ T) ⟶ Categories.{u} where
  app m := ↾fun x =>
    cell K hK a (n := m.unop) x.1 (stdSimplex.objEquiv x.2.1 ≫ SimplexCategory.σ 1)
      (stdSimplex.objEquiv x.2.1 ≫ SimplexCategory.σ 0) x.2.2
  naturality := by
    intro n l f
    ext z
    exact cell_nat K hK a (n := n.unop) z.1
      (stdSimplex.objEquiv z.2.1 ≫ SimplexCategory.σ 1)
      (stdSimplex.objEquiv z.2.1 ≫ SimplexCategory.σ 0) z.2.2 f.unop

open GeoVolumeTwo.MotMappingPointwise.Family

def triangle : T ⟶ Tri (Mapping (nerve (Live b)) Categories.{u}) := curry (curry (page K hK a))

lemma face (r : Fin 3) (x : N (Live b) n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n)) :
    (uncurry (uncurry (triangle K hK a ≫ edgeRestriction _ r))).app (op n)
        (x,stdSimplex.objEquiv.symm p,z) =
    cell K hK a x (p ≫ SimplexCategory.δ r ≫ SimplexCategory.σ 1)
      (p ≫ SimplexCategory.δ r ≫ SimplexCategory.σ 0) z := by
  rw [triangle,edgeRestriction,uncurry_pre_app,uncurry_curry,uncurry_natural_left,uncurry_curry]
  rfl

lemma left :
    triangle K hK a ≫ edgeRestriction _ 2 = SSet.const (Named (turn (Active.leg K hK b))) := by
  apply uncurry_injective; apply uncurry_injective
  conv_rhs => rw [constName,uncurry_natural_left,name,uncurry_curry,uncurry_natural_left,
      uncurry_natural_left,turn,uncurry_curry,Active.leg,edgeRestriction,
      uncurry_pre_app,strict,uncurry_curry]
  ext m z
  obtain ⟨x,t,w⟩ := z
  obtain ⟨p,rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  refine (face K hK a 2 x p w).trans ?_
  have k : SimplexCategory.δ 2 ≫ SimplexCategory.σ 1 = 𝟙 ⦋1⦌ := by decide
  have l : SimplexCategory.δ 2 ≫ SimplexCategory.σ 0 = flat ⦋1⦌ 0 := by decide
  rw [k,l,Category.comp_id]
  rfl

lemma right_cell (x : N (Live b) n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n)) :
    cell K hK a x (flat n 1) p z = sample (Hom.asPrism a) (point n) p z := by
  conv_rhs => rw [← write_read (Hom.asPrism a),write_eq]
  refine smp_ext _ _ rfl ?_
  intro i j m s h
  apply heq_of_eq
  dsimp only [Input.Split.cell,cell]
  rw [row_const,row_const]
  rfl

lemma right :
    triangle K hK a ≫ edgeRestriction _ 0 =
    (a ≫ forgetEndpoints _ _) ≫ act (diagonal (nerve (Live b)) Categories) := by
  apply uncurry_injective; apply uncurry_injective
  conv_rhs => rw [act,uncurry_natural_right,diagonal,uncurry_natural_left,uncurry_curry]
  ext m z
  obtain ⟨x,t,w⟩ := z
  obtain ⟨p,rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  refine (face K hK a 0 x p w).trans ?_
  have k : SimplexCategory.δ 0 ≫ SimplexCategory.σ 1 = flat ⦋1⦌ 1 := by decide
  have l : SimplexCategory.δ 0 ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌ := by decide
  rw [k,l,Category.comp_id]
  exact right_cell K hK a x p w

def diag : T ⟶ Maps (base K hK b) (SSet.const y) := by
  refine restrictTo (triangle K hK a ≫ edgeRestriction _ 1) ?_ ?_
  · rw [(faceEnds _).1,left,const_comp,src,turnEndpoint]
    exact congrArg (fun f => SSet.const (Named f)) (strict_src K hK b)
  · rw [(faceEnds _).2.1,right,tgt,ev,(mem a).2,const_comp,diagonalNamed]

lemma diagonal_eq :
    triangle K hK a ≫ edgeRestriction _ 1 = diag K hK a ≫ forgetEndpoints _ _ := rfl

lemma mixed_eq (x : N (Live b) n) (w : N Hom.Dot.{u} n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n))
    {s : Mot.Flag n m} (h : Admissible i j s) (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    (cells (diag K hK a)).val x p z h e v =
      (stdSimplex.obj m ◁ q K (x.obj i)) ≫ (Input.Split.read (Hom.asPrism a)).val w p z h e v := by
  apply eq_of_heq
  apply HEq.trans (jump_heq (prismEquiv T _ _ (diag K hK a)) x p z h e v)
  have k : SimplexCategory.δ 1 ≫ SimplexCategory.σ 1 = 𝟙 ⦋1⦌ := by decide
  have l : SimplexCategory.δ 1 ≫ SimplexCategory.σ 0 = 𝟙 ⦋1⦌ := by decide
  have d : sample (prismEquiv T _ _ (diag K hK a)) x p z = cell K hK a x p p z := by
    have g := face K hK a 1 x p z
    rw [k,l,Category.comp_id] at g
    exact g
  rw [d]
  apply HEq.trans (chooseJump _ _ _ _ _ _ e v)
  unfold mixed
  have f : w = point n := Hom.dot_ext _ _
  rw [f]
  have aux (t : Fin 2) (ht : t = 0) :
      HEq ((stdSimplex.obj m ◁ cone K hK (x.obj i) t) ≫ (data K hK a).val (point n) p z h e v)
        ((stdSimplex.obj m ◁ q K (x.obj i)) ≫ (data K hK a).val (point n) p z h e v) := by
    subst t; rfl
  exact aux _ e

end Paste
end GeoVolumeTwo.MotMonoidal.Active

end

/-!
## Equivariant sections

For an object c of a groupoid, E(c) is the nerve of the chaotic groupoid
on all arrows out of c. Its action is free on vertices. This permits
relative lifts one orbit of nondegenerate simplices at a time. Applying
this to the two projections of a mapping path object proves invariance
of the section space under objectwise weak equivalence.
-/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Action
open GeoVolumeTwo.Mot SSet
variable {D : Type (u+1)} [Category.{0} D] {c d e : D}

abbrev Label (c : D) := Σ d : D, c ⟶ d

def E (c : D) : SSet.{u+1} where
  obj m := Index m.unop → Label c
  map a := ↾fun x => x ∘ a.unop.toOrderHom
  map_id := by intro m;rfl
  map_comp := by intros;rfl

def preE (f : c ⟶ d) : E d ⟶ E c where
  app _ := ↾fun x i => ⟨(x i).1, f ≫ (x i).2⟩
  naturality _ _ _ := rfl

@[simp] lemma preE_id (c : D) : preE (𝟙 c) = 𝟙 _ := by
  ext m x;funext i
  change (⟨(x i).1,𝟙 c ≫ (x i).2⟩ : Label c) = x i
  rw [Category.id_comp]

lemma preE_comp (f : c ⟶ d) (g : d ⟶ e) : preE (f ≫ g) = preE g ≫ preE f := by
  ext m x;funext i
  exact congrArg (Sigma.mk (x i).1) (Category.assoc f g (x i).2)

def Equivariant (T : SSet.{u+1}) (Y : Dᵒᵖ ⥤ SSet.{u+1}) :=
  {a : ∀ c : D, E c ⊗ T ⟶ Y.obj (op c) // ∀ {c d} (f : c ⟶ d),
    (preE f ▷ T) ≫ a c = a d ≫ Y.map f.op}

end GeoVolumeTwo.MotMonoidal.Action

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Action
open GeoVolumeTwo.Mot SSet
variable {D : Type (u+1)} [Category.{0} D] {c d e : D}
variable {X Y : Dᵒᵖ ⥤ SSet.{u+1}} {A T : SSet.{u+1}}

namespace Extension
abbrev Space (c : D) (T : SSet.{u+1}) := (E c ⊗ T : SSet)
abbrev shift (f : c ⟶ d) (T : SSet.{u+1}) : Space d T ⟶ Space c T := preE f ▷ T

lemma shift_id (c : D) (T : SSet.{u+1}) : shift (𝟙 c) T = 𝟙 _ := by
  rw [shift,preE_id];rfl

lemma shift_comp (f : c ⟶ d) (g : d ⟶ e) (T : SSet.{u+1}) :
    shift (f ≫ g) T = shift g T ≫ shift f T := by rw [shift,preE_comp];rfl

abbrev M := SimplexCategoryᵒᵖ

structure Part (p : X ⟶ Y) (b : Equivariant T Y) where
  rel : ∀ (c : D) {m : M}, (Space c T).obj m → (X.obj (op c)).obj m → Prop
  unique : ∀ (c : D) {m : M} (x : (Space c T).obj m) {v w}, rel c x v → rel c x w → v = w
  simp : ∀ (c : D) {m n : M} (i : m ⟶ n) {x y}, rel c x y →
      rel c ((Space c T).map i x) ((X.obj (op c)).map i y)
  move : ∀ {c d : D} (f : c ⟶ d) {m : M} {x : (Space d T).obj m} {y}, rel d x y →
      rel c ((shift f T).app m x) ((X.map f.op).app m y)
  proj : ∀ (c : D) {m : M} {x : (Space c T).obj m} {y}, rel c x y →
      (p.app (op c)).app m y = (b.val c).app m x

variable {p : X ⟶ Y} {b : Equivariant T Y}

namespace Part
instance : Preorder (Part p b) where
  le q r := ∀ (c : D) {m : M} {x : (Space c T).obj m} {y}, q.rel c x y → r.rel c x y
  le_refl _ := fun _ _ _ _ h => h
  le_trans _ _ _ h k := fun c _ _ _ a => k c (h c a)

lemma upper (s : Set (Part p b)) (chain : IsChain (· ≤ ·) s)
    (_q : Part p b) (_h : _q ∈ s) : ∃ r, ∀ z ∈ s, z ≤ r := by
  refine ⟨⟨fun c _ x y => ∃ q ∈ s, q.rel c x y,?_,?_,?_,?_⟩,?_⟩
  · rintro c m x v w ⟨z,hz,k⟩ ⟨a,ha,l⟩
    rcases chain.total hz ha with h|h
    · exact a.unique c _ (h c k) l
    · exact z.unique c _ k (h c l)
  · rintro c m n i x y ⟨a,ha,h⟩;exact ⟨a,ha,a.simp c i h⟩
  · rintro c d f m x y ⟨a,ha,h⟩;exact ⟨a,ha,a.move f h⟩
  · rintro c m x y ⟨a,_,h⟩;exact a.proj c h
  · exact fun z hz c _ _ _ h => ⟨z,hz,h⟩

def dom (q : Part p b) (c : D) : (Space c T).Subcomplex where
  obj m := {x | ∃ y, q.rel c x y}
  map := by rintro m n i x ⟨y,h⟩; exact ⟨_,q.simp c i h⟩

abbrev value (q : Part p b) (c : D) {m : M} (x : (Space c T).obj m)
    (h : x ∈ (q.dom c).obj m) := (show ∃ y, q.rel c x y from h).choose

lemma value_rel (q : Part p b) (c : D) {m : M} (x : (Space c T).obj m)
    (h : x ∈ (q.dom c).obj m) : q.rel c x (q.value c x h) :=
  (show ∃ y, q.rel c x y from h).choose_spec

def partialMap (q : Part p b) (c : D) : (q.dom c : SSet) ⟶ X.obj (op c) where
  app m := ↾fun x => q.value c x.val x.property
  naturality := by
    intro m n i;ext x
    exact q.unique c _ (q.value_rel c _ ((q.dom c).map i x.property)) (q.simp c i (q.value_rel c _ x.property))

lemma nat_eta (b : Equivariant T Y) (f : c ⟶ d) {m : M} (x : (Space d T).obj m) :
    (b.val c).app m ((shift f T).app m x) = (Y.map f.op).app m ((b.val d).app m x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (b.property f) m) x

def finish (q : Part p b) (h : ∀ c, ⊤ ≤ q.dom c) : Equivariant T X := by
  let a (c : D) : E c ⊗ T ⟶ X.obj (op c) :=
    { app m := ↾fun x => q.value c x (h c m (Set.mem_univ x))
      naturality := by
        intro m n i;ext x
        exact q.unique c _ (q.value_rel c _ (h c _ (Set.mem_univ _))) (q.simp c i (q.value_rel c _ (h c _ (Set.mem_univ _)))) }
  refine ⟨a,?_⟩
  intro c d f;ext m x
  exact q.unique c _ (q.value_rel c _ (h c _ (Set.mem_univ _))) (q.move f (q.value_rel d _ (h d _ (Set.mem_univ _))))

def start (p : X ⟶ Y) (i : A ⟶ T) [Mono i] (a : Equivariant A X) (b : Equivariant T Y)
    (w : ∀ c, a.val c ≫ p.app (op c) = (E c ◁ i) ≫ b.val c) : Part p b where
  rel c m x y := ∃ u : (Space c A).obj m, (E c ◁ i).app m u = x ∧ (a.val c).app m u = y
  unique := by
    rintro c m x v t ⟨u,rfl,rfl⟩ ⟨u',e,rfl⟩
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    have h : u' = u := Prod.ext e₁ ((mono_iff_injective (i.app m)).mp inferInstance e₂)
    rw [h]
  simp := by
    rintro c m n k x y ⟨u,rfl,rfl⟩
    exact ⟨(Space c A).map k u,NatTrans.naturality_apply (E c ◁ i) k u,NatTrans.naturality_apply (a.val c) k u⟩
  move := by
    rintro c d f m x y ⟨u,rfl,rfl⟩
    exact ⟨(shift f A).app m u,rfl,nat_eta a f u⟩
  proj := by
    rintro c m x y ⟨u,rfl,rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (w c) m) u

variable [all : ∀ (i j : D) (f : i ⟶ j), IsIso f]

lemma moved (q : Part p b) (f : d ⟶ c) {m : M} (x : (Space c T).obj m)
    (y : (X.obj (op d)).obj m) (h : q.rel d ((shift f T).app m x) y) :
    x ∈ (q.dom c).obj m := by
  have e := q.move (inv f) h
  rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,← shift_comp,IsIso.inv_hom_id,
    shift_id,NatTrans.id_app,ConcreteCategory.id_apply] at e
  exact ⟨_,e⟩

lemma distinguish {n : ℕ} (x : (Space c T).nonDegenerate n) {m : M}
    (f g : d ⟶ c) (a t : (Δ[n] : SSet.{u+1}).obj m)
    (ha : a ∉ (∂Δ[n]).obj m) (ht : t ∉ (∂Δ[n]).obj m)
    (h : (shift f T).app m ((yonedaEquiv.symm x.val).app m a) =
      (shift g T).app m ((yonedaEquiv.symm x.val).app m t)) : f = g ∧ a = t := by
  have fa := (not_not.mp ha : Function.Surjective (stdSimplex.objEquiv a).toOrderHom)
  have ft := (not_not.mp ht : Function.Surjective (stdSimplex.objEquiv t).toOrderHom)
  have az : (stdSimplex.objEquiv a).toOrderHom 0 = 0 := by
    obtain ⟨j,k⟩ := fa 0
    exact le_antisymm (((stdSimplex.objEquiv a).toOrderHom.monotone (Fin.zero_le j)).trans k.le) (Fin.zero_le _)
  have tz : (stdSimplex.objEquiv t).toOrderHom 0 = 0 := by
    obtain ⟨j,k⟩ := ft 0
    exact le_antisymm (((stdSimplex.objEquiv t).toOrderHom.monotone (Fin.zero_le j)).trans k.le) (Fin.zero_le _)
  rw [yonedaEquiv_symm_app,yonedaEquiv_symm_app] at h
  have e := congrArg (fun v : (Space d T).obj m => v.1 0) h
  let z := x.val.1
  change (⟨(z ((stdSimplex.objEquiv a).toOrderHom 0)).1,
      f ≫ (z ((stdSimplex.objEquiv a).toOrderHom 0)).2⟩ : Label d) =
      ⟨(z ((stdSimplex.objEquiv t).toOrderHom 0)).1,g ≫ (z ((stdSimplex.objEquiv t).toOrderHom 0)).2⟩ at e
  rw [az,tz] at e
  obtain rfl : f = g := (cancel_mono (z 0).2).mp (eq_of_heq (Sigma.mk.inj e).2)
  refine ⟨rfl,stdSimplex.objEquiv.injective ?_⟩
  have : Epi (stdSimplex.objEquiv a) := SimplexCategory.epi_iff_surjective.mpr fa
  have inj : Function.Injective ((shift f T).app m) := by
    intro v w k
    have eq := congrArg ((shift (inv f) T).app m) k
    simp only [← ConcreteCategory.comp_apply,← NatTrans.comp_app,← shift_comp,
      IsIso.inv_hom_id,shift_id,NatTrans.id_app,ConcreteCategory.id_apply] at eq
    exact eq
  have eq := inj h
  exact (Space c T).unique_nonDegenerate_map _ (stdSimplex.objEquiv a) x rfl (stdSimplex.objEquiv t) x eq

lemma enlarge (hp : ∀ c : D, Kan.Trivial (p.app (op c))) (q : Part p b) (c : D)
    (proper : ¬ ⊤ ≤ q.dom c) : ∃ r, q ≤ r ∧ ¬ r ≤ q := by
  obtain ⟨n,x,hx⟩ := MotYonedaFree.Coherence.Patch.Stage.missing (q.dom c) proper
  let v := yonedaEquiv.symm x.val
  have edge {m : M} (a : (Δ[n] : SSet.{u+1}).obj m) : v.app m a ∈ (q.dom c).obj m ↔
      a ∈ (∂Δ[n]).obj m := by rw [← hx];rfl
  let top : (∂Δ[n] : SSet) ⟶ X.obj (op c) :=
    { app m := ↾fun a => q.value c (v.app _ a.val) ((edge a.val).mpr a.property)
      naturality := by
        intro m t f
        ext a
        have s := q.simp c f (q.value_rel c _ ((edge a.val).mpr a.property))
        rw [← NatTrans.naturality_apply] at s
        exact q.unique c _ (q.value_rel c _ ((edge _).mpr ((∂Δ[n]).map f a.property))) s }
  have sq : CommSq top ∂Δ[n].ι (p.app (op c)) (v ≫ b.val c) := by
    constructor
    ext m a
    exact q.proj c (q.value_rel c _ ((edge a.val).mpr a.property))
  have : HasLiftingProperty ∂Δ[n].ι (p.app (op c)) := hp c _ (inferInstance : Mono _)
  let w := sq.lift
  have known {m : M} (a : (Δ[n] : SSet.{u+1}).obj m) (ha : a ∈ (∂Δ[n]).obj m) :
      q.rel c (v.app m a) (w.app m a) := by
    have u : w.app m a = top.app m ⟨a,ha⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m) ⟨a,ha⟩
    rw [u]
    exact q.value_rel c _ ((edge a).mpr ha)
  let added (d : D) {m : M} (z : (Space d T).obj m) (y : (X.obj (op d)).obj m) :=
    ∃ (f : d ⟶ c) (a : (Δ[n] : SSet.{u+1}).obj m),
      (shift f T).app m (v.app m a) = z ∧ (X.map f.op).app m (w.app m a) = y
  have meet {d : D} {m : M} {z : (Space d T).obj m} {y y' : (X.obj (op d)).obj m}
      (h : q.rel d z y) (k : added d z y') : y = y' := by
    obtain ⟨f,a,rfl,rfl⟩ := k
    exact q.unique d _ h (q.move f (known _ ((edge _).mp (q.moved f _ _ h))))
  have unique {d : D} {m : M} {z : (Space d T).obj m} {y y' : (X.obj (op d)).obj m}
      (h : q.rel d z y ∨ added d z y) (k : q.rel d z y' ∨ added d z y') : y = y' := by
    rcases h with h|h
    · exact k.elim (q.unique d _ h) (meet h)
    rcases k with k|k
    · exact (meet k h).symm
    obtain ⟨f,a,rfl,rfl⟩ := h
    by_cases ha : a ∈ (∂Δ[n]).obj m
    · exact meet (q.move f (known _ ha)) k
    obtain ⟨g,t,r,rfl⟩ := k
    by_cases ht : t ∈ (∂Δ[n]).obj m
    · have s := q.move g (known _ ht)
      rw [r] at s
      exact (meet s ⟨f,a,rfl,rfl⟩).symm
    obtain ⟨rfl,rfl⟩ := distinguish x f g a t ha ht r.symm
    rfl
  refine ⟨⟨fun d _ z y => q.rel d z y ∨ added d z y,fun _ _ _ _ _ => unique,?_,?_,?_⟩,
    fun _ _ _ _ h => Or.inl h,?_⟩
  · rintro d m l i z y (k|⟨f,a,rfl,rfl⟩)
    · exact .inl (q.simp d i k)
    right
    refine ⟨f,Δ[n].map i a,?_,?_⟩
    · rw [NatTrans.naturality_apply,NatTrans.naturality_apply]
    · rw [NatTrans.naturality_apply,NatTrans.naturality_apply]
  · rintro d e f m z y (k|⟨g,a,rfl,rfl⟩)
    · exact .inl (q.move f k)
    right
    refine ⟨f ≫ g,a,?_,?_⟩
    · rw [shift_comp,NatTrans.comp_app,ConcreteCategory.comp_apply]
    · rw [op_comp,X.map_comp,NatTrans.comp_app,ConcreteCategory.comp_apply]
  · rintro d m z y (k|⟨f,a,rfl,rfl⟩)
    · exact q.proj d k
    rw [nat_eta]
    have eq : (p.app (op d)).app m ((X.map f.op).app m (w.app m a)) =
        (Y.map f.op).app m ((p.app (op c)).app m (w.app m a)) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality f.op) m) _
    rw [eq]
    exact congrArg ((Y.map f.op).app m)
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right m) a)
  · intro h
    let z := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u+1}))
    have b' := h c (m := op ⦋n⦌) (x := v.app _ z) (y := w.app _ z)
      (Or.inr (show added c _ _ from ⟨𝟙 c,z,by rw [shift_id];rfl,by rw [op_id,X.map_id];rfl⟩))
    exact ((edge z).mp ⟨_,b'⟩) Function.surjective_id

end Part
end Extension

/-- Relative lifting on equivariant families over the free simplicial frame. -/
theorem lifting [∀ (i j : D) (f : i ⟶ j), IsIso f]
    (p : X ⟶ Y) (hp : ∀ c : D, Kan.Trivial (p.app (op c)))
    (i : A ⟶ T) [Mono i] (a : Equivariant A X) (b : Equivariant T Y)
    (w : ∀ c, a.val c ≫ p.app (op c) = (E c ◁ i) ≫ b.val c) :
    ∃ z : Equivariant T X, (∀ c, (E c ◁ i) ≫ z.val c = a.val c) ∧
      ∀ c, z.val c ≫ p.app (op c) = b.val c := by
  let start := Extension.Part.start p i a b w
  obtain ⟨q,hq,mq⟩ := zorn_le_nonempty_Ici₀ start
    (fun s _ => Extension.Part.upper s) start le_rfl
  have all : ∀ c, ⊤ ≤ q.dom c := by
    intro c
    by_contra h
    obtain ⟨_,l,k⟩ := Extension.Part.enlarge hp q c h
    exact k (mq l)
  refine ⟨q.finish all,?_,?_⟩
  · intro c;ext m z
    exact q.unique c _ (q.value_rel c _ (all c _ (Set.mem_univ _))) (hq c ⟨z,rfl,rfl⟩)
  · intro c;ext m z
    exact q.proj c (q.value_rel c _ (all c _ (Set.mem_univ _)))

end GeoVolumeTwo.MotMonoidal.Action

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Action
open GeoVolumeTwo.Mot SSet
variable {D : Type (u+1)} [Category.{0} D] {X Y : Dᵒᵖ ⥤ SSet.{u+1}} {T A : SSet.{u+1}}

def Sec (Y : Dᵒᵖ ⥤ SSet.{u+1}) : SSet.{u+1} where
  obj n := {a : ∀ c : D, (Mapping (E c) (Y.obj (op c))).obj n //
    ∀ {c d} (f : c ⟶ d), ((pre (preE f)).app (Y.obj (op c))).app n (a c) =
      ((ihom (E d)).map (Y.map f.op)).app n (a d)}
  map i := ↾fun a => ⟨fun c => (Mapping (E c) (Y.obj (op c))).map i (a.val c),by
    intro c d f
    rw [NatTrans.naturality_apply,NatTrans.naturality_apply,a.property f]⟩
  map_id := by intro n;apply ConcreteCategory.hom_ext;intro a;apply Subtype.ext;funext c;exact ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id (Mapping (E c) (Y.obj (op c))) _) (a.val c)
  map_comp := by intro n m l f g;apply ConcreteCategory.hom_ext;intro a;apply Subtype.ext;funext c;exact ConcreteCategory.congr_hom (CategoryTheory.Functor.map_comp (Mapping (E c) (Y.obj (op c))) f g) (a.val c)

def proj (Y : Dᵒᵖ ⥤ SSet.{u+1}) (c : D) : Sec Y ⟶ Mapping (E c) (Y.obj (op c)) where
  app _ := ↾fun a => a.val c
  naturality _ _ _ := rfl

lemma rule (Y : Dᵒᵖ ⥤ SSet.{u+1}) {c d : D} (f : c ⟶ d) :
    proj Y c ≫ (pre (preE f)).app (Y.obj (op c)) = proj Y d ≫ (ihom (E d)).map (Y.map f.op) := by
  ext n a; exact a.property f

lemma pack_rule (a : Equivariant T Y) {c d : D} (f : c ⟶ d) :
    curry (a.val c) ≫ (pre (preE f)).app (Y.obj (op c)) =
      curry (a.val d) ≫ (ihom (E d)).map (Y.map f.op) := by
  apply uncurry_injective
  rw [uncurry_pre_app,uncurry_natural_right,uncurry_curry,uncurry_curry,a.property f]

def packSmp (a : Equivariant T Y) (n : SimplexCategoryᵒᵖ) (t : T.obj n) : (Sec Y).obj n := by
  let w : ∀ c : D, (Mapping (E c) (Y.obj (op c))).obj n := fun c => (curry (a.val c)).app n t
  refine ⟨w,?_⟩
  intro c d f
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (pack_rule a f) n) t
  rw [NatTrans.comp_app,NatTrans.comp_app,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at e
  exact e

def pack (a : Equivariant T Y) : T ⟶ Sec Y where
  app n := ↾(packSmp a n)
  naturality := by
    intro n m i;apply ConcreteCategory.hom_ext;intro t;apply Subtype.ext;funext c
    exact NatTrans.naturality_apply (curry (a.val c)) i t

lemma sec_ext {a b : T ⟶ Sec Y} (e : ∀ c, a ≫ proj Y c = b ≫ proj Y c) : a = b := by
  apply NatTrans.ext;funext n;apply ConcreteCategory.hom_ext;intro t;apply Subtype.ext;funext c
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (e c) n) t

lemma pack_proj (a : Equivariant T Y) (c : D) :
    pack a ≫ proj Y c = curry (a.val c) := rfl

def toEqv (T : SSet.{u+1}) (Y : Dᵒᵖ ⥤ SSet.{u+1}) : (T ⟶ Sec Y) ≃ Equivariant T Y where
  toFun a := ⟨fun c => uncurry (a ≫ proj Y c),by
    intro c d f
    rw [← uncurry_pre_app,← uncurry_natural_right,Category.assoc,Category.assoc,rule]⟩
  invFun := pack
  left_inv a := by
    apply sec_ext
    intro c
    erw [pack_proj]
    exact curry_uncurry (a ≫ proj Y c)
  right_inv a := by
    apply Subtype.ext;funext c
    change uncurry (pack a ≫ proj Y c) = _
    rw [pack_proj,uncurry_curry]

lemma toEqv_pre (a : T ⟶ Sec Y) (i : A ⟶ T) (c : D) :
    (toEqv A Y (i ≫ a)).val c = (E c ◁ i) ≫ (toEqv T Y a).val c := by
  change uncurry ((i ≫ a) ≫ proj Y c) = _
  rw [Category.assoc,uncurry_natural_left];rfl

def secMap (p : X ⟶ Y) : Sec X ⟶ Sec Y :=
  (toEqv _ _).symm ⟨fun c => (toEqv _ X (𝟙 _)).val c ≫ p.app (op c),by
    intro c d f
    rw [← Category.assoc,(toEqv _ X (𝟙 _)).property,Category.assoc,p.naturality,Category.assoc]⟩

lemma toEqv_map (a : T ⟶ Sec X) (p : X ⟶ Y) (c : D) :
    (toEqv T Y (a ≫ secMap p)).val c = (toEqv T X a).val c ≫ p.app (op c) := by
  erw [toEqv_pre,secMap,Equiv.apply_symm_apply]
  have e := toEqv_pre (𝟙 (Sec X)) a c
  rw [Category.comp_id] at e
  rw [e,Category.assoc]

end GeoVolumeTwo.MotMonoidal.Action

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
universe u
namespace GeoVolumeTwo.MotMonoidal.Action
open GeoVolumeTwo.Mot SSet GeoVolumeTwo.MotMappingCore Pointwise Pointwise.Comparison
open GeoVolumeTwo.Mot.MappingUniversal
open GeoVolumeTwo.MotMappingPointwise.Border
open GeoVolumeTwo.MotYonedaFree.Restriction.Descent.Paths
open GeoVolumeTwo.MotMappingExistence
variable {D : Type (u+1)} [Category.{0} D] {X Y : Dᵒᵖ ⥤ SSet.{u+1}}

namespace Path
lemma src_trivial (C : SSet.{u}) [C.KanComplex] : Kan.Trivial (src C) := by
  rw [← MotKan.boundary]
  intro n
  constructor
  intro a b sq
  have h : MotKan.endpoint _ 0 ≫ (β_ _ _).hom ≫ uncurry a = ∂Δ[n].ι ≫ b :=
    (end_uncurry a 0).trans sq.w
  obtain ⟨z,hl,hr,_⟩ := MotKan.prism ∂Δ[n] (Limits.terminal.from C) 0 b
    ((β_ _ _).hom ≫ uncurry a) (Limits.terminal.from _) (by subsingleton) (by subsingleton) h
  refine ⟨⟨curry ((β_ _ _).hom ≫ z),?_,?_⟩⟩
  · apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry]
    exact congrArg ((β_ _ _).hom ≫ ·) hr
  · rw [src,← end_uncurry,uncurry_curry];exact hl

lemma trivial_left {A B : SSet.{u}} [B.KanComplex] (f : A ⟶ B) :
    Kan.Trivial (left f) := by
  unfold Kan.Trivial
  exact MorphismProperty.of_isPullback (fiberProductSquare f (src B)).flip (src_trivial B)

def object (p : X ⟶ Y) : Dᵒᵖ ⥤ SSet.{u+1} where
  obj c := P (p.app c)
  map f := pullbackMap (p.naturality f).symm
  map_id c := by
    apply over_ext
    · change left (p.app c) ≫ X.map (𝟙 c) = left _
      rw [X.map_id,Category.comp_id]
    · change edge (p.app c) ≫ act (Y.map (𝟙 c)) = edge _
      rw [Y.map_id,act,CategoryTheory.Functor.map_id,Category.comp_id]
  map_comp f g := by
    apply over_ext
    · exact congrArg (left _ ≫ ·) (X.map_comp f g)
    · exact congrArg (edge _ ≫ ·) ((congrArg (ihom Δ[1]).map (Y.map_comp f g)).trans
        ((ihom Δ[1]).map_comp (Y.map f) (Y.map g)))

def origin (p : X ⟶ Y) : object p ⟶ X where
  app c := left (p.app c)
  naturality _ _ _ := rfl

def destination (p : X ⟶ Y) : object p ⟶ Y where
  app c := right (p.app c)
  naturality _ _ f := natural (p.naturality f).symm

def unit (p : X ⟶ Y) : X ⟶ object p where
  app c := pairOver (𝟙 _) (still (p.app c)) (by rw [Category.id_comp]; exact (stillEnd _ 0).symm)
  naturality := by
    intro c d f
    apply over_ext
    · rfl
    · change X.map f ≫ still (p.app d) = still (p.app c) ≫ act (Y.map f)
      rw [stillPre,stillPost,p.naturality]

lemma source (p : X ⟶ Y) : unit p ≫ origin p = 𝟙 X := by ext c; rfl
lemma target (p : X ⟶ Y) : unit p ≫ destination p = p := by
  apply NatTrans.ext;funext c;exact stillEnd (p.app c) 1

end Path

variable [∀ (i j : D) (f : i ⟶ j), IsIso f]

lemma sec_trivial (p : X ⟶ Y) (hp : ∀ c : D, Kan.Trivial (p.app (op c))) :
    Kan.Trivial (secMap p) := by
  intro A T i hi
  have : Mono i := hi
  constructor
  intro a b sq
  obtain ⟨z,hz,kz⟩ := lifting p hp i (toEqv _ _ a) (toEqv _ _ b) (by
    intro c
    rw [← toEqv_map,← toEqv_pre,sq.w])
  refine ⟨⟨(toEqv _ _).symm z,?_,?_⟩⟩
  · apply (toEqv _ _).injective
    apply Subtype.ext
    funext c
    rw [toEqv_pre,Equiv.apply_symm_apply,hz]
  · apply (toEqv _ _).injective
    apply Subtype.ext
    funext c
    rw [toEqv_map,Equiv.apply_symm_apply,kz]

theorem map_iso (p : X ⟶ Y)
    (hx : ∀ c : D, (X.obj (op c)).KanComplex)
    (hy : ∀ c : D, (Y.obj (op c)).KanComplex)
    (hp : ∀ c : D, Mot.WeakEquivalence (p.app (op c))) :
    MotKan.SphereIso (secMap p) := by
  have low : Kan.Trivial (secMap (Path.origin p)) := by
    apply sec_trivial
    intro c
    have := hy c
    exact Path.trivial_left (p.app (op c))
  have up : Kan.Trivial (secMap (Path.destination p)) := by
    apply sec_trivial
    intro c
    have := hx c
    have := hy c
    exact (GeoVolumeTwo.MotYonedaFree.Restriction.Descent.Paths.trivial _).mpr (hp c)
  have k : secMap (Path.unit p) ≫ secMap (Path.origin p) = 𝟙 _ := by
    apply (toEqv _ _).injective
    apply Subtype.ext
    funext c
    rw [toEqv_map,← Category.id_comp (secMap (Path.unit p)),toEqv_map,Category.assoc,
      ← NatTrans.comp_app,Path.source,NatTrans.id_app,Category.comp_id]
  have e : secMap (Path.unit p) ≫ secMap (Path.destination p) = secMap p := by
    apply (toEqv _ _).injective
    apply Subtype.ext
    funext c
    rw [toEqv_map,← Category.id_comp (secMap (Path.unit p)),toEqv_map,Category.assoc,
      ← NatTrans.comp_app,Path.target,← toEqv_map,Category.id_comp]
  exact e ▸ (MotKan.sectionIso _ low _ k).comp (MotKan.trivialIso _ up)

end GeoVolumeTwo.MotMonoidal.Action

end

/-!
## Comparing coherent and equivariant maps

Precomposition is compatible with the core comparison. In a simplex
of the active groupoid, transport from any vertex to all other vertices
specifies a frame. Conversely a frame determines a simplex by taking
successive changes of frame. These operations give `sectionIso`.
-/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open Input.Split

set_option maxHeartbeats 130000
variable {n m : SimplexCategory} {T U : SSet.{u+1}}
abbrev upCore (A Y : SSet.{u}) :=
  SSet.uliftFunctor.{u+1,u}.obj (SmallCategories.core (Mapping A Y)).toSSet

def corePre (A B Y : SSet.{u}) (f : A ⟶ B) : upCore B Y ⟶ upCore A Y :=
  SSet.uliftFunctor.map (Subcomplex.lift
    ((SmallCategories.core (Mapping B Y)).ι ≫ (pre f).app Y) (by
    rintro n _ ⟨z,rfl⟩ e
    change Good ((Mapping A Y).map e.op (((pre f).app Y).app _ z.val))
    rw [← NatTrans.naturality_apply]
    exact good_map _ (z.property e)))

lemma corePre_apply {A B Y : SSet.{u}} (f : A ⟶ B) (z : (upCore B Y).obj (op n)) :
    Hom.fam (((corePre A B Y f).app _ z).down.val) =
      (_ ◁ f) ≫ Hom.fam z.down.val := by
  change Hom.fam (((pre f).app Y).app _ z.down.val) = _
  rw [Hom.fam,Hom.fam,← SSet.yonedaEquiv_symm_comp,uncurry_pre_app];rfl

lemma upCore_ext {A Y : SSet.{u}} {p q : T ⟶ upCore A Y}
    (e : ∀ (n : SimplexCategory) z,
      Hom.fam (p.app (op n) z).down.val = Hom.fam (q.app (op n) z).down.val) : p = q := by
  ext n z
  exact ULift.ext (Subtype.ext (Hom.fam_inj (e _ _)))

variable {x x' x'' y : Vertex Categories.{u}}

abbrev readHom (a : T ⟶ mappingSpace x y) : Hom.Rows T x y :=
  read (Hom.asPrism a)

lemma readHom_pre (p : U ⟶ T) (a : T ⟶ mappingSpace x y) (w : N Hom.Dot.{u} n)
    (b : n ⟶ ⦋1⦌) (t : U.obj (op n)) {i j : Index n} {s : Mot.Flag n m}
    (h : Admissible i j s) (e : b.toOrderHom i = 0) (v : b.toOrderHom j = 1) :
    (readHom (p ≫ a)).val w b t h e v = (readHom a).val w b (p.app _ t) h e v := by
  apply eq_of_heq
  refine (jump_heq (Hom.asPrism (p ≫ a)) w b t h e v).trans (HEq.trans ?_
    (jump_heq (Hom.asPrism a) w b (p.app _ t) h e v).symm)
  unfold sample; rw [Hom.asPrism_pre]; rfl

lemma readHom_ext {a b : T ⟶ mappingSpace x y}
    (q : ∀ {n} (w : N Hom.Dot.{u} n) p z {i j m} {s : Mot.Flag n m}
      (h : Admissible i j s) e v, (readHom a).val w p z h e v = (readHom b).val w p z h e v) :
    a = b := Hom.asPrism_inj (prism_ext q)

def preRows (f : underlying x ⟶ underlying x') (a : Hom.Rows T x' y) : Hom.Rows T x y where
  val w p z _ _ _ _ h e v := (_ ◁ f) ≫ a.val w p z h e v
  inv := by
    intro n w p z i j m s h e v u b
    have t := a.inv w p z h e v u (f.app _ b)
    change Good ((a.val w p z h e v).app _ (stdSimplex.objEquiv.symm u, f.app _ ((underlying x).σ 0 b)))
    change Good ((a.val w p z h e v).app _ (stdSimplex.objEquiv.symm u, (underlying x').σ 0 (f.app _ b))) at t
    erw [SSet.σ_naturality_apply]
    exact t
  nat := by
    intro n w p z i j m s h e v l α g
    rw [a.nat _ _ _ h e v α g]; rfl
  pre := by
    intro n w p z l α i j m s h e v
    rw [a.pre w p z α h e v]
  left := by
    intro n w p z i j k m s t r h g d u e v b z'
    have E := a.left w p z h g d u e v b (f.app _ z')
    rw [row_const] at E ⊢
    exact E
  right := by
    intro n w p z i j k m s t r h g d u e v b z'
    exact a.right w p z h g d u e v b (f.app _ z')

def preMap (y : Vertex Categories.{u}) (f : underlying x ⟶ underlying x') :
    mappingSpace x' y ⟶ mappingSpace x y :=
  Hom.asMap (write (preRows (x:=x) (x':=x') f (readHom (𝟙 _))))

lemma preMap_apply (f : underlying x ⟶ underlying x') (a : T ⟶ mappingSpace x' y)
    (w : N Hom.Dot.{u} n) (p : n ⟶ ⦋1⦌) (z : T.obj (op n))
    {i j : Index n} {s : Mot.Flag n m} (h : Admissible i j s)
    (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    (readHom (a ≫ preMap y f)).val w p z h e v = (_ ◁ f) ≫ (readHom a).val w p z h e v := by
  rw [readHom_pre,preMap,readHom,Hom.asPrism_map,Hom.read_write]
  change (_ ◁ f) ≫ (readHom (𝟙 (mappingSpace x' y))).val w p (a.app _ z) h e v = _
  rw [← readHom_pre,Category.comp_id]

lemma preMap_id (x y : Vertex Categories.{u}) :
    preMap (x:=x) (x':=x) y (𝟙 _) = 𝟙 _ := by
  apply readHom_ext
  intro n w p z i j m s h e v
  exact preMap_apply (x:=x) (x':=x) (𝟙 _) (𝟙 _) w p z h e v

lemma preMap_comp (y : Vertex Categories.{u}) (f : underlying x ⟶ underlying x')
    (g : underlying x' ⟶ underlying x'') :
    preMap y (f ≫ g) = preMap y g ≫ preMap y f := by
  apply readHom_ext
  intro n w p z i j m s h e v
  have E := preMap_apply (f ≫ g) (𝟙 (mappingSpace x'' y)) w p z h e v
  rw [Category.id_comp] at E
  rw [E,preMap_apply]
  have D := preMap_apply g (𝟙 (mappingSpace x'' y)) w p z h e v
  rw [Category.id_comp] at D
  rw [D]
  rfl

lemma preMap_compatible (y : Vertex Categories.{u}) (f : underlying x ⟶ underlying x') :
    corePre _ _ (underlying y) f ≫ Hom.reverse x y = Hom.reverse x' y ≫ preMap y f := by
  apply readHom_ext
  intro n w p z i j m s h e v
  rw [readHom_pre,preMap_apply]
  have := Hom.coreCatKan x y
  have := Hom.coreCatKan x' y
  refine Eq.trans (Hom.extract_reverseAux (x:=x) (y:=y) w p _ h e v) ?_
  refine Eq.trans ?_ (congrArg ((_ ◁ f) ≫ ·) (Hom.extract_reverseAux (x:=x') (y:=y) w p z h e v)).symm
  erw [corePre_apply]
  rfl

lemma corePre_id (A Y : SSet.{u}) : corePre A A Y (𝟙 _) = 𝟙 _ := by
  apply upCore_ext
  intro n z
  rw [corePre_apply]
  rfl

lemma corePre_comp {A B D Y : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    corePre A D Y (f ≫ g) = corePre B D Y g ≫ corePre A B Y f := by
  apply upCore_ext
  intro n z
  change _ = Hom.fam ((corePre _ _ Y f).app _ ((corePre _ _ Y g).app _ z)).down.val
  rw [corePre_apply,corePre_apply,corePre_apply]
  rfl

variable (K : SSet.{u}) (hK : K.Quasicategory) (b : PointedArity.{u+1})
abbrev obj {b : PointedArity.{u+1}} (x : Live b) : Vertex Categories.{u} :=
  (index b ≫ Input.Label.diagram K hK).app _ (nerveEquiv.symm x)

def CoreSys (y : Vertex Categories.{u}) : (Live b)ᵒᵖ ⥤ SSet.{u+1} where
  obj x := Hom.lifted (obj K hK x.unop) y
  map f := corePre _ _ (underlying y) (push K f.unop)
  map_id x := corePre_id (X K x.unop) (underlying y)
  map_comp f g := corePre_comp (Y:=underlying y) (push K g.unop) (push K f.unop)

def MapSys (y : Vertex Categories.{u}) : (Live b)ᵒᵖ ⥤ SSet.{u+1} where
  obj x := mappingSpace (obj K hK x.unop) y
  map {x x'} f := preMap (x:=obj K hK x'.unop) (x':=obj K hK x.unop) y (push K f.unop)
  map_id x := preMap_id (obj K hK x.unop) y
  map_comp {x x' x''} f g := preMap_comp (x:=obj K hK x''.unop) (x':=obj K hK x'.unop)
    (x'':=obj K hK x.unop) y (push K g.unop) (push K f.unop)

def comparison (y : Vertex Categories.{u}) : CoreSys K hK b y ⟶ MapSys K hK b y where
  app x := Hom.reverse (obj K hK x.unop) y
  naturality x x' f := preMap_compatible (x:=obj K hK x'.unop) (x':=obj K hK x.unop)
    y (push K f.unop)

variable (y : Vertex Categories.{u}) {b : PointedArity.{u+1}} {x x' : Live b}

lemma core_apply (f : x ⟶ x') (z : (Hom.lifted (obj K hK x') y).obj (op n)) :
    Hom.fam (((CoreSys K hK b y).map f.op).app _ z).down.val =
      (_ ◁ push K f) ≫ Hom.fam z.down.val :=
  corePre_apply (Y:=underlying y) (push K f) z

lemma map_apply (f : x ⟶ x') (a : T ⟶ mappingSpace (obj K hK x') y) (w : N Hom.Dot.{u} n)
    (p : n ⟶ ⦋1⦌) (z : T.obj (op n)) {i j : Index n} {s : Mot.Flag n m}
    (h : Admissible i j s) (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    (readHom (a ≫ (MapSys K hK b y).map f.op)).val w p z h e v =
      (_ ◁ push K f) ≫ (readHom a).val w p z h e v :=
  preMap_apply (x:=obj K hK x) (x':=obj K hK x') (push K f) a w p z h e v

end GeoVolumeTwo.MotMonoidal.Active

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open GeoVolumeTwo.MotYonedaFree Transport
open GeoVolumeTwo.MotMappingExistence
open Input.Split

lemma diag_pre (K : SSet.{u}) (hK : K.Quasicategory) {b : PointedArity.{u+1}}
    {T : SSet.{u+1}} {y : Vertex Categories.{u}} (a : T ⟶ mappingSpace (Paste.apex K hK b) y) :
    a ≫ Paste.diag K hK (b:=b) (y:=y) (𝟙 _) = Paste.diag K hK a := by
  apply cells_inj
  apply cross_ext
  intro n x p z i j m s h e v
  rw [cells_nat,Paste.mixed_eq K hK _ x (Paste.point n),Paste.mixed_eq K hK _ x (Paste.point n)]
  have w := readHom_pre a (𝟙 (mappingSpace (Paste.apex K hK b) y)) (Paste.point n) p z h e v
  rw [Category.comp_id] at w
  exact congrArg ((stdSimplex.obj m ◁ q K (x.obj i)) ≫ ·) w.symm

theorem of_diag [Categories.{u}.Quasicategory] (K : SSet.{u}) (hK : K.Quasicategory)
    (w : ∀ (b : PointedArity.{u+1}) (y : Vertex Categories.{u}),
      Mot.WeakEquivalence (Paste.diag K hK (b:=b) (y:=y) (𝟙 _))) : Orbits K hK := by
  apply of_strict
  intro b
  obtain ⟨c,hc,ec⟩ := realizeCocone (Paste.base K hK b) (Paste.apex K hK b) (leg K hK b)
    (strict_src K hK b) (strict_tgt K hK b)
  refine ⟨c,hc,ec,(isColimit_iff _ _).mpr ?_⟩
  intro y
  rw [show apex _ c = Paste.apex K hK b from hc,diagonalNamed]
  let a := 𝟙 (mappingSpace (Paste.apex K hK b) y)
  refine ⟨Paste.diag K hK a,Paste.triangle K hK a,w b y,?_,?_,Paste.diagonal_eq K hK a⟩
  · rw [Paste.left,← legsName _ c,ec]
  · rw [Paste.right,show a = 𝟙 _ from rfl,Category.id_comp]

end GeoVolumeTwo.MotMonoidal.Active

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open Input.Split Action

set_option maxHeartbeats 205000
variable {n m l : SimplexCategory} {T U : SSet.{u+1}} {b : PointedArity.{u+1}}
  {c d : Live b}

abbrev step (x : N (Live b) n) (j : Index n) : x.obj 0 ⟶ x.obj j :=
  x.map (homOfLE (Fin.zero_le _))

def frame (x : N (Live b) n) (i : Index n) : (E (x.obj i)).obj (op n) :=
  fun j => ⟨x.obj j,inv (step x i) ≫ step x j⟩

def traceFrame (w : (E c).obj (op n)) : N (Live b) n where
  obj i := (w i).1
  map {i j} _ := inv (w i).2 ≫ (w j).2
  map_id i := IsIso.inv_hom_id _
  map_comp := by intros; simp only [Category.assoc,IsIso.hom_inv_id_assoc]

lemma step_comp (x : N (Live b) n) {i j : Index n} (f : i ⟶ j) :
    step x i ≫ x.map f = step x j := by
  rw [step,step,← x.map_comp];congr 1

lemma frame_map (x : N (Live b) n) {i j : Index n} (f : i ⟶ j) :
    (preE (x.map f)).app _ (frame x j) = frame x i := by
  funext k
  apply congrArg (Sigma.mk (x.obj k))
  apply (cancel_epi (step x i)).mp
  change step x i ≫ x.map f ≫ inv (step x j) ≫ step x k =
    step x i ≫ inv (step x i) ≫ step x k
  rw [← Category.assoc, step_comp, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]

lemma frame_sub (x : N (Live b) n) (f : l ⟶ n) (i : Index l) :
    frame (sub x f) i = (E _).map f.op (frame x (f.toOrderHom i)) := by
  funext j
  apply congrArg (Sigma.mk (x.obj (f.toOrderHom j)))
  let a : f.toOrderHom 0 ⟶ f.toOrderHom i := homOfLE (f.toOrderHom.monotone (Fin.zero_le _))
  let d : f.toOrderHom 0 ⟶ f.toOrderHom j := homOfLE (f.toOrderHom.monotone (Fin.zero_le _))
  change inv (x.map a) ≫ x.map d = inv (step x _) ≫ step x _
  rw [← step_comp x a,← step_comp x d,IsIso.inv_comp,Category.assoc,IsIso.inv_hom_id_assoc]

lemma trace_frame (x : N (Live b) n) (i : Index n) : traceFrame (frame x i) = x := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro k j f
  change inv (inv (step x i) ≫ step x k) ≫ (inv (step x i) ≫ step x j) = 𝟙 _ ≫ x.map f ≫ 𝟙 _
  simp only [Category.comp_id,Category.id_comp]
  apply (cancel_epi (inv (step x i) ≫ step x k)).mp
  rw [IsIso.hom_inv_id_assoc,Category.assoc,step_comp]

lemma frame_trace (w : (E c).obj (op n)) (i : Index n) :
    (preE (w i).2).app _ (frame (traceFrame w) i) = w := by
  funext j
  change (⟨(w j).1, (w i).2 ≫ inv (inv (w 0).2 ≫ (w i).2) ≫ inv (w 0).2 ≫ (w j).2⟩ : Label c) =
    w j
  rw [IsIso.inv_comp,Category.assoc,IsIso.hom_inv_id_assoc,IsIso.inv_inv,IsIso.hom_inv_id_assoc]

lemma trace_pre (w : (E d).obj (op n)) (f : c ⟶ d) :
    traceFrame ((preE f).app _ w) = traceFrame w := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro k j a
  change inv (f ≫ (w k).2) ≫ f ≫ (w j).2 = 𝟙 _ ≫ (inv (w k).2 ≫ (w j).2) ≫ 𝟙 _
  simp only [Category.comp_id,Category.id_comp,IsIso.inv_comp,Category.assoc,
    IsIso.inv_hom_id_assoc]

variable (K : SSet.{u}) (hK : K.Quasicategory) (y : Vertex Categories.{u})
abbrev F (b : PointedArity.{u+1}) := index b ≫ Input.Label.diagram K hK
lemma row_push (x : N (Live b) n) {i j : Index n} {s : Mot.Flag n m} (h : Admissible i j s) :
    row (F K hK b) x h = snd _ _ ≫ push K (x.map (homOfLE (admit_le h))) :=
  eq_of_heq (reframe_heq _ _ (ob_eq (F K hK b) x) _ _ _ _ h)

abbrev dot (n : SimplexCategory) : N Hom.Dot.{u} n :=
  (CategoryTheory.Functor.const _).obj (⟨⟩ : Hom.Dot.{u})

abbrev Data (b : PointedArity.{u+1}) (T : SSet.{u+1}) :=
  Cross T (F K hK b) (SSet.const y)

abbrev SectionRows (b : PointedArity.{u+1}) (T : SSet.{u+1}) :=
  Equivariant T (MapSys K hK b y)

variable {K hK y}

lemma readRule (a : SectionRows K hK y b T) (f : c ⟶ d) (w : N Hom.Dot.{u} n)
    (p : n ⟶ ⦋1⦌) (u : (E d).obj (op n)) (z : T.obj (op n)) {i j : Index n}
    {s : Mot.Flag n m} (h : Admissible i j s) (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    (readHom (a.val c)).val w p ((preE f).app _ u,z) h e v =
      (_ ◁ push K f) ≫ (readHom (a.val d)).val w p (u,z) h e v := by
  have k := map_apply K hK y f (a.val d) w p (u,z) h e v
  erw [← a.property f,readHom_pre] at k
  exact k

def forward (a : SectionRows K hK y b T) : Data K hK y b T where
  val x p z i _ _ _ h e v := (readHom (a.val (x.obj i))).val (dot _) p (frame x i,z) h e v
  inv x p z i _ _ _ h e v := (readHom (a.val (x.obj i))).inv (dot _) p (frame x i,z) h e v
  nat x p z i _ _ _ h e v _ f k := (readHom (a.val (x.obj i))).nat (dot _) p (frame x i,z) h e v f k
  pre := by
    intro n x p z l f i j m s h e v
    rw [frame_sub]
    exact (readHom (a.val (x.obj (f.toOrderHom i)))).pre (dot n) p (frame x _,z) f h e v
  left := by
    intro n x p z i j k m s t r h g d u e v w y'
    have L := (readHom (a.val (x.obj i))).left (dot n) p (frame x i,z) h g d u e v w y'
    have B := readRule a (x.map (homOfLE (admit_le h))) (dot n) p (frame x j) z g v w
    rw [frame_map] at B
    erw [row_const,B] at L
    rw [row_push]
    exact L
  right := by
    intro n x p z i j k m s t r h g d u e v w y'
    have R := (readHom (a.val (x.obj i))).right (dot n) p (frame x i,z) h g d u e v w y'
    erw [row_const] at R
    rw [row_const]
    exact R

lemma push_trace (K : SSet.{u}) (w : (E c).obj (op n)) (i j : Index n) (f : i ⟶ j) :
    push K (w i).2 ≫ push K ((traceFrame w).map f) = push K (w j).2 := by
  change push K ((w i).2 ≫ inv (w i).2 ≫ (w j).2) = _
  rw [IsIso.hom_inv_id_assoc]

def backwardRows (a : Data K hK y b T) (c : Live b) :
    Hom.Rows (E c ⊗ T) (obj K hK c) y where
  val _ p z i _ _ _ h e v :=
    (_ ◁ push K (z.1 i).2) ≫ a.val (traceFrame z.1) p z.2 h e v
  inv := by
    intro n _ p z i j m s h e v u d
    have t := a.inv (traceFrame z.1) p z.2 h e v u ((push K (z.1 i).2).app _ d)
    erw [← σ_naturality_apply] at t
    exact t
  nat := by
    intro n _ p z i j m s h e v l α g
    rw [a.nat _ _ _ h e v α g]; rfl
  pre := by
    intro n _ p z l f i j m s h e v
    exact congrArg ((_ ◁ push K (z.1 (f.toOrderHom i)).2) ≫ ·)
      (a.pre (traceFrame z.1) p z.2 f h e v)
  left := by
    intro n w p z i j k m s t r h g d u e v l y'
    have L := a.left (traceFrame z.1) p z.2 h g d u e v l ((push K (z.1 i).2).app _ y')
    rw [row_const]
    erw [row_push] at L
    refine L.trans ?_
    exact congrArg (run (a.val (traceFrame z.1) p z.2 g v l))
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (push_trace K z.1 i j (homOfLE (admit_le h))) (op m)) y')
  right := by
    intro n w p z i j k m s t r h g d u e v l y'
    have R := a.right (traceFrame z.1) p z.2 h g d u e v l ((push K (z.1 i).2).app _ y')
    rw [row_const]
    erw [row_const] at R
    exact R

def member (a : Data K hK y b T) (c : Live b) : E c ⊗ T ⟶ mappingSpace (obj K hK c) y :=
  Hom.asMap (write (backwardRows a c))

lemma member_rows (a : Data K hK y b T) (c : Live b) : readHom (member a c) = backwardRows a c := by
  rw [member,readHom,Hom.asPrism_map,read_write]

lemma trace_move (a : Data K hK y b T) (f : c ⟶ d) (w : (E d).obj (op n))
    (p : n ⟶ ⦋1⦌) (z : T.obj (op n)) {i j : Index n} {s : Mot.Flag n m}
    (h : Admissible i j s) (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    HEq (a.val (traceFrame ((preE f).app _ w)) p z h e v)
        (a.val (traceFrame w) p z h e v) := by rw [trace_pre]

lemma member_rule (a : Data K hK y b T) (f : c ⟶ d) :
    (preE f ▷ T) ≫ member a c = member a d ≫ (MapSys K hK b y).map f.op := by
  apply readHom_ext (x:=obj K hK c) (y:=y)
  intro n w p z i j m s h e v
  refine Eq.trans (readHom_pre (preE f ▷ T) (member a c) w p z h e v) ?_
  refine Eq.trans ?_ (map_apply K hK y f (member a d) w p z h e v).symm
  rw [member_rows,member_rows]
  have p' := eq_of_heq (trace_move a f z.1 p z.2 h e v)
  exact congrArg ((stdSimplex.obj m ◁ push K (f ≫ (z.1 i).2)) ≫ ·) p'

def backward (a : Data K hK y b T) : SectionRows K hK y b T :=
  ⟨member a, fun f => member_rule a f⟩

lemma backward_forward (a : SectionRows K hK y b T) : backward (forward a) = a := by
  apply Subtype.ext
  funext c
  apply readHom_ext (x:=obj K hK c) (y:=y)
  intro n w p z i j m s h e v
  change (readHom (member (forward a) c)).val w p z h e v = _
  rw [member_rows]
  have L := readRule a (z.1 i).2 w p (frame (traceFrame z.1) i) z.2 h e v
  erw [frame_trace] at L
  rw [Hom.dot_ext w (dot n)] at L ⊢
  exact L.symm

lemma trace_val (a : Data K hK y b T) (x : N (Live b) n)
    (p : n ⟶ ⦋1⦌) (z : T.obj (op n)) {i j : Index n} {s : Mot.Flag n m}
    (h : Admissible i j s) (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    HEq (a.val (traceFrame (frame x i)) p z h e v)
        (a.val x p z h e v) := by rw [trace_frame]

lemma forward_backward (a : Data K hK y b T) : forward (backward a) = a := by
  apply cross_ext
  intro n x p z i j m s h e v
  change (readHom (member a (x.obj i))).val (dot n) p (frame x i,z) h e v = _
  rw [member_rows]
  change (_ ◁ push K (inv (step x i) ≫ step x i)) ≫
    a.val (traceFrame (frame x i)) p z h e v = _
  rw [IsIso.inv_hom_id]
  exact eq_of_heq (trace_val a x p z h e v)

abbrev spaceMaps (K : SSet.{u}) (hK : K.Quasicategory) (b : PointedArity.{u+1})
    (y : Vertex Categories.{u}) := Maps (F K hK b) (SSet.const y)
abbrev sys (K : SSet.{u}) (hK : K.Quasicategory) (b : PointedArity.{u+1})
    (y : Vertex Categories.{u}) := Sec (MapSys K hK b y)

def induce (a : T ⟶ sys K hK b y) : T ⟶ spaceMaps K hK b y :=
  ofCells (forward (toEqv _ _ a))

lemma induce_nat (a : T ⟶ sys K hK b y) (f : U ⟶ T) : induce (f ≫ a) = f ≫ induce a := by
  apply cells_inj
  apply cross_ext
  intro n x p z i j m s h e v
  rw [cells_nat,induce,induce,cells_ofCells,cells_ofCells]
  change (readHom ((toEqv _ _ (f ≫ a)).val (x.obj i))).val (dot n) p (frame x i,z) h e v = _
  rw [toEqv_pre]
  exact readHom_pre (x:=obj K hK (x.obj i)) (y:=y) (E (x.obj i) ◁ f)
    ((toEqv T _ a).val (x.obj i)) (dot n) p (frame x i,z) h e v

lemma induce_inj {a d : T ⟶ sys K hK b y} (e : induce a = induce d) : a = d := by
  have E := congrArg (fun a => backward (cells a)) e
  rw [induce,induce,cells_ofCells,cells_ofCells,backward_forward,backward_forward] at E
  exact (toEqv _ _).injective E

def sectionIso (K : SSet.{u}) (hK : K.Quasicategory) (b : PointedArity.{u+1})
    (y : Vertex Categories.{u}) : sys K hK b y ≅ spaceMaps K hK b y where
  hom := induce (𝟙 _)
  inv := (toEqv _ _).symm (backward (cells (𝟙 _)))
  hom_inv_id := by
    apply induce_inj
    rw [induce_nat]
    conv_lhs =>
      rhs
      rw [induce,Equiv.apply_symm_apply,forward_backward,ofCells_cells]
    rw [Category.comp_id]
  inv_hom_id := by
    rw [← induce_nat,Category.comp_id,induce,Equiv.apply_symm_apply,forward_backward,ofCells_cells]

variable (K hK y)
lemma section_apply (a : T ⟶ sys K hK b y) (x : N (Live b) n) (w : N Hom.Dot.{u} n)
    (p : n ⟶ ⦋1⦌) (z : T.obj (op n)) {i j : Index n} {s : Mot.Flag n m}
    (h : Admissible i j s) (e : p.toOrderHom i = 0) (v : p.toOrderHom j = 1) :
    (cells (a ≫ (sectionIso K hK b y).hom)).val x p z h e v =
      (readHom ((toEqv T _ a).val (x.obj i))).val w p (frame x i,z) h e v := by
  change (cells (a ≫ induce (𝟙 _))).val x p z h e v = _
  rw [← induce_nat,Category.comp_id,induce,cells_ofCells,Hom.dot_ext w (dot n)]
  rfl
end GeoVolumeTwo.MotMonoidal.Active

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet Action
open GeoVolumeTwo.MotMappingExistence

lemma lift_kan (x y : Vertex Categories.{u}) : (Hom.lifted x y).KanComplex := by
  have := Hom.coreCatKan x y
  exact MotMappingEnriched.liftKan _

lemma comp_iso [Categories.{u}.Quasicategory] (K : SSet.{u}) (hK : K.Quasicategory)
    (b : PointedArity.{u+1}) (y : Vertex Categories.{u}) :
    MotKan.SphereIso (secMap (comparison K hK b y)) :=
  map_iso _ (fun c => lift_kan (obj K hK c) y)
     (fun c => mappingKan (obj K hK c) y) (fun c => Hom.weak (obj K hK c) y)

theorem diag_weak [Categories.{u}.Quasicategory] (K : SSet.{u}) (hK : K.Quasicategory)
    (b : PointedArity.{u+1}) (y : Vertex Categories.{u})
    (i : Hom.lifted (Paste.apex K hK b) y ⟶ Sec (CoreSys K hK b y))
    (hi : MotKan.SphereIso i)
    (j : Sec (MapSys K hK b y) ≅ Input.Split.Maps (Paste.base K hK b) (SSet.const y))
    (e : i ≫ secMap (comparison K hK b y) ≫ j.hom =
      Hom.reverse (Paste.apex K hK b) y ≫ Paste.diag K hK (b:=b) (y:=y) (𝟙 _)) :
    Mot.WeakEquivalence (Paste.diag K hK (b:=b) (y:=y) (𝟙 _)) := by
  have hj := MotKan.trivialIso j.hom (by
       intro A B f hf
       infer_instance)
  have h := hi.comp ((comp_iso K hK b y).comp hj)
  rw [e] at h
  have := lift_kan (Paste.apex K hK b) y
  have := mappingKan (Paste.apex K hK b) y
  have := exponentials.2 (nerve (Live b)) Categories.{u}
  have := mappingKan (Named (Paste.base K hK b)) (Named (SSet.const (X := nerve (Live b)) y))
  exact GeoVolumeTwo.MotMonoidal.Change.cancel_left (Hom.weak _ _) ((MotKan.weakIso _).mpr h)
end GeoVolumeTwo.MotMonoidal.Active

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet
open Input.Split Action

set_option maxHeartbeats 250000
variable (K : SSet.{u}) (hK : K.Quasicategory) (b : PointedArity.{u+1})
  (y : Vertex Categories.{u})
  (a : upCore (Slots.space K b.size) (underlying y) ⟶ Sec (CoreSys K hK b y))
  (h : ∀ c : Live b, (toEqv _ _ a).val c = snd _ _ ≫ corePre _ _ (underlying y) (q K c))

include h in
lemma section_diag :
    (a ≫ secMap (comparison K hK b y)) ≫ (sectionIso K hK b y).hom =
      Paste.diag K hK (Hom.reverse (Paste.apex K hK b) y) := by
  apply cells_inj
  apply cross_ext
  intro n x p z i j m s d e v
  rw [section_apply K hK y _ x (dot n)]
  refine Eq.trans ?_ (Paste.mixed_eq K hK (Hom.reverse (Paste.apex K hK b) y) x (dot n) p z d e v).symm
  erw [toEqv_map,h]
  let c := x.obj i
  have w : (snd (E c) _ ≫ corePre _ _ (underlying y) (q K c)) ≫
      (comparison K hK b y).app (op c) = snd _ _ ≫ Hom.reverse (Paste.apex K hK b) y ≫
        preMap (x:=obj K hK c) (x':=Paste.apex K hK b) y (q K c) := by
    erw [Category.assoc]
    exact congrArg (snd (E c) _ ≫ ·)
      (preMap_compatible (x:=obj K hK c) (x':=Paste.apex K hK b) y (q K c))
  erw [w,readHom_pre,preMap_apply]
  rfl

include h in
theorem weak_of_core [Categories.{u}.Quasicategory] (ha : MotKan.SphereIso a) :
    Mot.WeakEquivalence (Paste.diag K hK (b:=b) (y:=y) (𝟙 _)) := by
  refine diag_weak K hK b y a ha (sectionIso K hK b y) ?_
  exact (Category.assoc _ _ _).symm.trans ((section_diag K hK b y a h).trans (diag_pre K hK _).symm)

end GeoVolumeTwo.MotMonoidal.Active

end

/-!
## Descent of functors along the quotient

Choose an enumeration of each output vertex. Every labelled presentation
has a unique arrow to its chosen enumeration. These arrows give frames
depending equivariantly on the source. Evaluating a section at those
frames descends to the quotient, and interpolation of frames contracts
the section onto the descended family relative to strict families.
-/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet

structure Rule (T : SSet.{u+1}) (A Y : SSet.{u}) where
  val : ∀ (m : SimplexCategoryᵒᵖ), T.obj m → A.obj m → Y.obj m
  nat : ∀ {m n} (f : m ⟶ n) t x, val n (T.map f t) (A.map f x) = Y.map f (val m t x)
  good : ∀ (t : T.obj (op ⦋1⦌)) (x : Vertex A), Good (val _ t (A.σ 0 x))

variable {n l : SimplexCategory} {T : SSet.{u+1}} {A Y : SSet.{u}}

lemma fam_run_good (z : (upCore A Y).obj (op ⦋1⦌)) (x : Vertex A) :
    Good (run (Hom.fam z.down.val) (A.σ 0 x)) := by
  have h : Good z.down.val := by
    have e : Good ((Mapping A Y).map (𝟙 (op ⦋1⦌)) z.down.val) := z.down.property (𝟙 ⦋1⦌)
    rwa [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at e
  have k := congrArg SSet.yonedaEquiv (Pointwise.Prism.evaluate_un z.down.val x)
  rw [Equiv.apply_symm_apply,Pointwise.Prism.un] at k
  have a : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
    ext i : 3;exact Subsingleton.elim (α:= Fin 1) _ _
  have u := good_map (MappingCore.evaluate Y x) h
  rw [k] at u
  change Good (run (Hom.fam z.down.val) (A.map (SimplexCategory.σ 0).op x))
  rw [a]
  exact u

lemma read_fam (p : T ⟶ upCore A Y) (t : T.obj (op n)) (f : l ⟶ n) (x : A.obj (op l)) :
    (Hom.fam (p.app _ t).down.val).app _ (stdSimplex.objEquiv.symm f,x) =
      run (Hom.fam (p.app _ (T.map f.op t)).down.val) x := by
  rw [Hom.run_at, NatTrans.naturality_apply]
  exact congrArg (fun k : Family l A Y => run k x) (Hom.fam_nat (p.app _ t).down.val f).symm

def runCore (p : T ⟶ upCore A Y) : Rule T A Y where
  val _ t x := run (Hom.fam (p.app _ t).down.val) x
  nat := by
    intro m n f t x
    erw [← read_fam p t f.unop]
    unfold run
    erw [← NatTrans.naturality_apply]
    have e : (stdSimplex.obj m.unop : SSet.{u}).map f (stdSimplex.objEquiv.symm (𝟙 m.unop)) =
        stdSimplex.objEquiv.symm f.unop := by
      apply stdSimplex.objEquiv.injective
      exact (Category.comp_id f.unop).trans (stdSimplex.objEquiv.{u}.apply_symm_apply f.unop).symm
    exact congrArg (fun a => (Hom.fam (p.app _ t).down.val).app _ (a,A.map f x)) e.symm
  good t x := fam_run_good _ x

lemma run_inj {a b : T ⟶ upCore A Y}
    (h : ∀ m t x, (runCore a).val m t x = (runCore b).val m t x) : a = b := by
  apply upCore_ext
  intro n t
  ext l z
  obtain ⟨α,e⟩ := stdSimplex.objEquiv.symm.surjective z.1
  change (Hom.fam (a.app _ t).down.val).app _ (z.1,z.2) =
    (Hom.fam (b.app _ t).down.val).app _ (z.1,z.2)
  rw [← e,read_fam,read_fam]
  exact h _ _ _

def Rule.cell (r : Rule T A Y) (t : T.obj (op n)) : Family n A Y where
  app m := ↾fun z => r.val m (T.map (stdSimplex.objEquiv z.1).op t) z.2
  naturality := by
    intro l m f
    ext y
    have e : stdSimplex.objEquiv ((stdSimplex.obj n).map f y.1) =
        f.unop ≫ stdSimplex.objEquiv y.1 := rfl
    change r.val _ (T.map (stdSimplex.objEquiv ((stdSimplex.obj n).map f y.1)).op t) _ = _
    rw [e,op_comp,CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]
    exact r.nat f _ _

lemma Rule.cell_nat (r : Rule T A Y) (t : T.obj (op n)) (a : l ⟶ n) :
    r.cell (T.map a.op t) = (stdSimplex.map a ▷ _) ≫ r.cell t := by
  ext m y
  change r.val _ (T.map (stdSimplex.objEquiv y.1).op (T.map a.op t)) y.2 =
    r.val _ (T.map (stdSimplex.objEquiv y.1 ≫ a).op t) y.2
  rw [op_comp,CategoryTheory.Functor.map_comp,ConcreteCategory.comp_apply]

def toCore [Y.Quasicategory] (r : Rule T A Y) : T ⟶ upCore A Y where
  app m := ↾fun t => ⟨⟨Hom.pack (r.cell (n:=m.unop) t),by
    apply (Hom.fam_core _).mp
    rw [Hom.fam_pack]
    intro e x
    exact r.good (T.map e.op t) x⟩⟩
  naturality := by
    intro m l a
    ext t
    apply ULift.ext
    apply Subtype.ext
    apply Hom.fam_inj
    change Hom.fam (Hom.pack (r.cell (T.map a t))) =
      Hom.fam ((Mapping A Y).map a (Hom.pack (r.cell t)))
    erw [Hom.fam_pack,Hom.fam_nat _ a.unop,Hom.fam_pack,r.cell_nat t a.unop]

lemma run_toCore [Y.Quasicategory] (r : Rule T A Y) : runCore (toCore r) = r := by
  have h : (runCore (toCore r)).val = r.val := by
    funext m t x
    change run (Hom.fam (Hom.pack (r.cell t))) x = r.val _ _ _
    rw [Hom.fam_pack]
    change r.val _ (T.map (𝟙 m) t) x = _
    rw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]
  have u : ∀ a b : Rule T A Y, a.val = b.val → a = b := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl
  exact u _ _ h

end GeoVolumeTwo.MotMonoidal.Active

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet Action
variable {K : SSet.{u}} {b : PointedArity.{u+1}} {c d : Live b}
  {m n : SimplexCategoryᵒᵖ}

lemma exists_frame (x : Vertex (X K c)) :
    ∃ a : Label c, a.1 = (enumerate (b:=b) ((q K c).app _ x)).choose ∧
      HEq ((push K a.2).app _ x) (enumerate (b:=b) ((q K c).app _ x)).choose_spec.choose := by
  obtain ⟨f,e,_⟩ := reindex (x:=c) (u:=x)
    (enumerate (b:=b) ((q K c).app _ x)).choose_spec.choose_spec.symm
  exact ⟨⟨_,f⟩,rfl,heq_of_eq e⟩

def pick (x : Vertex (X K c)) : Label c := (exists_frame x).choose

lemma pick_eq (x : Vertex (X K c)) (f : c ⟶ d) :
    pick x = ⟨(pick ((push K f).app _ x)).1, f ≫ (pick ((push K f).app _ x)).2⟩ := by
  let y := (push K f).app _ x
  have h : (q K d).app _ y = (q K c).app _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (push_q K f) _) x
  have p := (exists_frame x).choose_spec
  have t := (exists_frame y).choose_spec
  change (pick y).1 = (enumerate (b:=b) ((q K d).app _ y)).choose ∧
    HEq ((push K (pick y).2).app _ y) (enumerate (b:=b) ((q K d).app _ y)).choose_spec.choose at t
  rw [h] at t
  have a : ∀ (i j : Label c), i.1 = j.1 →
      HEq ((push K i.2).app _ x) ((push K j.2).app _ x) → i = j := by
    rintro ⟨i,g⟩ ⟨j,k⟩ (rfl : i = j) e
    exact congrArg (Sigma.mk i) (unique_push x (f:=g) (g:=k) (eq_of_heq e))
  exact a _ _ (p.1.trans t.1.symm) (p.2.trans t.2.symm)

def chosen (x : (X K c).obj m) : (E c).obj m :=
  fun i => pick (Slots.corner (X := X K c) x i)

lemma chosen_nat (x : (X K c).obj m) (f : m ⟶ n) :
    chosen ((X K c).map f x) = (E c).map f (chosen x) := by
  funext i
  exact congrArg pick (Slots.corner_map (X := X K c) f x i)

lemma chosen_eq (x : (X K c).obj m) (f : c ⟶ d) :
    chosen x = (preE f).app _ (chosen ((push K f).app _ x)) := by
  funext i
  have t : Slots.corner (X:=X K d) ((push K f).app _ x) i =
      (push K f).app _ (Slots.corner (X:=X K c) x i) :=
    (NatTrans.naturality_apply (push K f) _ x).symm
  change pick _ = ⟨(pick (Slots.corner (X := X K d) ((push K f).app _ x) i)).1,
    f ≫ (pick (Slots.corner (X := X K d) ((push K f).app _ x) i)).2⟩
  rw [t]; exact pick_eq _ _

def interpolate (a : (E c).obj m) (t : (Δ[1] : SSet.{u+1}).obj m) (x : (X K c).obj m) :
    (E c).obj m := fun i => if (stdSimplex.objEquiv t).toOrderHom i = 0 then a i else chosen x i

lemma interpolate_nat (a : (E c).obj m) (t : (Δ[1] : SSet.{u+1}).obj m) (x : (X K c).obj m)
    (f : m ⟶ n) :
    interpolate ((E c).map f a) ((Δ[1] : SSet).map f t) ((X K c).map f x) =
      (E c).map f (interpolate a t x) := by
  unfold interpolate
  rw [chosen_nat]; rfl

lemma interpolate_eq (f : c ⟶ d) (a : (E d).obj m) (t : (Δ[1] : SSet.{u+1}).obj m)
    (x : (X K c).obj m) :
    interpolate ((preE f).app _ a) t x =
      (preE f).app _ (interpolate a t ((push K f).app _ x)) := by
  unfold interpolate
  rw [chosen_eq x f]
  funext i
  let v : Label d → Label c := fun u => ⟨u.1, f ≫ u.2⟩
  let z := chosen ((push K f).app _ x) i
  change (if (stdSimplex.objEquiv t).toOrderHom i = 0 then v (a i) else v z) =
    v (if (stdSimplex.objEquiv t).toOrderHom i = 0 then a i else z)
  split <;> rfl

end GeoVolumeTwo.MotMonoidal.Active

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active.Resolve
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet Action
variable {K : SSet.{u}} {hK : K.Quasicategory} {b : PointedArity.{u+1}} {c d : Live b}
  {m n : SimplexCategoryᵒᵖ} {T U : SSet.{u+1}} {y : Vertex Categories.{u}}

abbrev Out (K : SSet.{u}) (b : PointedArity.{u+1}) (y : Vertex Categories.{u}) :=
  upCore (Slots.space K b.size) (underlying y)
abbrev Inp (K : SSet.{u}) (hK : K.Quasicategory) (b : PointedArity.{u+1})
    (y : Vertex Categories.{u}) := Sec (CoreSys K hK b y)

lemma pre_run {A B Y : SSet.{u}} (f : A ⟶ B) (g : T ⟶ upCore B Y) (t : T.obj m) (x : A.obj m) :
    (runCore (g ≫ corePre A B Y f)).val m t x =
      (runCore g).val m t (f.app _ x) := by
  change run (Hom.fam ((corePre A B Y f).app _ (g.app m t)).down.val) x = _
  erw [corePre_apply (n:=m.unop)]
  rfl

def atObj (a : T ⟶ Inp K hK b y) (c : Live b) : Rule (E c ⊗ T) (X K c) (underlying y) :=
  runCore ((toEqv T _ a).val c)

lemma atObj_ext {a a' : T ⟶ Inp K hK b y}
    (h : ∀ (c : Live b) m l t x, (atObj a c).val m (l,t) x = (atObj a' c).val m (l,t) x) :
    a = a' := by
  apply (toEqv T _).injective
  apply Subtype.ext; funext c
  apply run_inj (A:=X K c) (Y:=underlying y)
  rintro m ⟨l,t⟩ x
  exact h c m l t x

lemma atObj_pre (a : T ⟶ Inp K hK b y) (f : U ⟶ T) (l : (E c).obj m)
    (u : U.obj m) (x : (X K c).obj m) :
    (atObj (f ≫ a) c).val m (l,u) x = (atObj a c).val m (l,f.app _ u) x := by
  unfold atObj
  erw [toEqv_pre]
  rfl

lemma compat (a : T ⟶ Inp K hK b y) (f : c ⟶ d) (l : (E d).obj m) (t : T.obj m)
    (x : (X K c).obj m) :
    (atObj a c).val m ((preE f).app _ l,t) x =
      (atObj a d).val m (l,t) ((push K f).app _ x) := by
  let e := toEqv T _ a
  have h : (preE f ▷ T) ≫ e.val c = e.val d ≫
      corePre (X K c) (X K d) (underlying y) (push K f) := e.property f
  exact (congrArg (fun p : E d ⊗ T ⟶ upCore (X K c) (underlying y) =>
    (runCore p).val _ (l,t) x) h).trans (pre_run (Y:=underlying y) (push K f) (e.val d) (l,t) x)

def includeCore (K : SSet.{u}) (hK : K.Quasicategory) (b : PointedArity.{u+1})
    (y : Vertex Categories.{u}) : Out K b y ⟶ Inp K hK b y := by
  refine (toEqv (Out K b y) (CoreSys K hK b y)).symm ?_
  refine ⟨fun c => snd _ _ ≫ corePre _ _ (underlying y) (q K c),?_⟩
  intro c d f
  change snd _ _ ≫ corePre _ _ (underlying y) (q K c) =
    (snd _ _ ≫ corePre _ _ (underlying y) (q K d)) ≫ corePre _ _ (underlying y) (push K f)
  rw [Category.assoc,← corePre_comp,push_q]

lemma include_eq (K : SSet.{u}) (hK : K.Quasicategory) (b : PointedArity.{u+1})
    (y : Vertex Categories.{u}) (c : Live b) :
    (toEqv _ _ (includeCore K hK b y)).val c =
      snd _ _ ≫ corePre _ _ (underlying y) (q K c) := by
  unfold includeCore
  erw [Equiv.apply_symm_apply]
  rfl

lemma at_include (hK : K.Quasicategory) (l : (E c).obj m) (t : (Out K b y).obj m)
    (x : (X K c).obj m) :
    (atObj (includeCore K hK b y) c).val m (l,t) x =
      (runCore (𝟙 (Out K b y))).val _ t ((q K c).app _ x) := by
  unfold atObj
  erw [include_eq]
  exact pre_run (Y:=underlying y) (q K c) (snd _ (Out K b y)) (l,t) x

def descended (a : T ⟶ Inp K hK b y) (t : T.obj m) (z : (Slots.space K b.size).obj m) :
    (underlying y).obj m :=
  let e := enumerate (b:=b) z
  let w := e.choose_spec.choose
  (atObj a e.choose).val _ (chosen w,t) w

lemma descended_eq (a : T ⟶ Inp K hK b y) (t : T.obj m) (x : (X K c).obj m) :
    descended a t ((q K c).app _ x) = (atObj a c).val _ (chosen x,t) x := by
  let e := enumerate (b:=b) ((q K c).app _ x)
  let w := e.choose_spec.choose
  obtain ⟨f,h,_⟩ := reindex (x:=e.choose) (y:=c) (u:=w) (v:=x) e.choose_spec.choose_spec
  have k := compat a f (chosen x) t w
  rw [h,← show chosen w = (preE f).app _ (chosen x) from (chosen_eq w f).trans
    (by rw [h])] at k
  exact k

def descend (a : T ⟶ Inp K hK b y) : Rule T (Slots.space K b.size) (underlying y) where
  val _ t z := descended a t z
  nat := by
    intro m n f t z
    obtain ⟨c,x,rfl⟩ := enumerate (b:=b) z
    rw [← NatTrans.naturality_apply,descended_eq,descended_eq,chosen_nat]
    exact (atObj a c).nat f (chosen x,t) x
  good := by
    intro t z
    obtain ⟨c,x,rfl⟩ := enumerate (b:=b) z
    rw [← SSet.σ_naturality_apply,descended_eq]
    exact (atObj a c).good _ x

end GeoVolumeTwo.MotMonoidal.Active.Resolve

end

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal.Active.Resolve
open GeoVolumeTwo.Mot GeoVolumeTwo.MotMappingCore Pointwise SSet Action
variable {K : SSet.{u}} {hK : K.Quasicategory} {b : PointedArity.{u+1}} {c d : Live b}
  {m n : SimplexCategoryᵒᵖ} {T U : SSet.{u+1}} {y : Vertex Categories.{u}}

/-- The frame at a vertex is permitted to depend on the source. -/
def move (a : T ⟶ Inp K hK b y) (c : Live b) :
    Rule (E c ⊗ (T ⊗ Δ[1])) (X K c) (underlying y) where
  val m z x := (atObj a c).val m (interpolate z.1 z.2.2 x,z.2.1) x
  nat := by
    rintro m n f ⟨l,t,i⟩ x
    change (atObj a c).val n
      (interpolate ((E c).map f l) ((Δ[1] : SSet).map f i) ((X K c).map f x), T.map f t)
        ((X K c).map f x) = _
    rw [interpolate_nat]
    exact (atObj a c).nat f (interpolate l i x,t) x
  good _ x := (atObj a c).good _ x

section
variable [hy : (underlying y).Quasicategory]

lemma run_pre {A Y : SSet.{u}} (p : T ⟶ upCore A Y) (f : U ⟶ T) (z : U.obj m)
    (x : A.obj m) :
    (runCore (f ≫ p)).val m z x = (runCore p).val m (f.app _ z) x := rfl

lemma equivariant (a : T ⟶ Inp K hK b y) (f : c ⟶ d) :
    (preE f ▷ (T ⊗ Δ[1])) ≫ toCore (move a c) =
      toCore (move a d) ≫ corePre _ _ (underlying y) (push K f) := by
  apply run_inj
  intro m z x
  rw [run_pre,pre_run,run_toCore,run_toCore]
  obtain ⟨l,t,i⟩ := z
  change (atObj a c).val _ (interpolate ((preE f).app _ l) i x,t) x =
    (atObj a d).val _ (interpolate l i ((push K f).app _ x),t) ((push K f).app _ x)
  rw [interpolate_eq,compat]

def deform (a : T ⟶ Inp K hK b y) : T ⊗ Δ[1] ⟶ Inp K hK b y :=
  (toEqv _ _).symm ⟨fun c => toCore (move a c),fun f => equivariant a f⟩

lemma deform_eq (a : T ⟶ Inp K hK b y) (c : Live b) : atObj (deform a) c = move a c := by
  unfold atObj deform
  erw [Equiv.apply_symm_apply]
  exact run_toCore (move a c)

lemma start (a : T ⟶ Inp K hK b y) : ι₀ ≫ deform a = a := by
  apply atObj_ext
  intro c m l t x
  rw [atObj_pre,deform_eq]
  rfl

lemma finish (a : T ⟶ Inp K hK b y) :
    ι₁ ≫ deform a = toCore (descend a) ≫ includeCore K hK b y := by
  apply atObj_ext
  intro c m l t x
  rw [atObj_pre,deform_eq,atObj_pre,at_include]
  have h := run_pre (𝟙 (Out K b y)) (toCore (descend a)) t ((q K c).app _ x)
  rw [Category.comp_id,run_toCore] at h
  rw [← h]
  exact (descended_eq a t x).symm

variable (K hK b y)
lemma section_eq :
    includeCore K hK b y ≫ toCore (descend (𝟙 (Inp K hK b y))) = 𝟙 (Out K b y) := by
  apply run_inj
  intro m t z
  obtain ⟨c,x,rfl⟩ := enumerate (b:=b) z
  rw [run_pre,run_toCore]
  refine (descended_eq (𝟙 (Inp K hK b y)) _ x).trans ?_
  have h := atObj_pre (𝟙 (Inp K hK b y)) (includeCore K hK b y) (chosen x) t x
  rw [Category.comp_id,at_include] at h
  exact h.symm

lemma relative :
    (includeCore K hK b y ▷ Δ[1]) ≫ deform (𝟙 (Inp K hK b y)) = fst _ _ ≫ includeCore K hK b y := by
  apply atObj_ext
  intro c m l z x
  rw [atObj_pre,deform_eq,atObj_pre]
  obtain ⟨t,i⟩ := z
  have h := atObj_pre (𝟙 (Inp K hK b y)) (includeCore K hK b y) (interpolate l i x) t x
  rw [Category.comp_id,at_include] at h
  exact h.symm.trans (at_include hK l t x).symm

end

/-- Evaluation on chosen enumerations is inverse to pullback along
the quotient, with the homotopy fixed on pulled-back families. -/
theorem equiv (K : SSet.{u}) (hK : K.Quasicategory) (b : PointedArity.{u+1})
    (y : Vertex Categories.{u}) : MotKan.SphereIso (includeCore K hK b y) := by
  have : (underlying y).Quasicategory := (y.ob 0).property
  exact MotKan.splitIso _ _ _ (section_eq K hK b y) (start _) (finish _) (relative K hK b y)

end GeoVolumeTwo.MotMonoidal.Active.Resolve

end

/-!
## The free symmetric monoidal category
-/

noncomputable section
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotMonoidal
open GeoVolumeTwo.Mot

/-- Each active fiber is the homotopy quotient of the labelled vectors
by all colour-preserving reindexings. The universal property is tested
on whole mapping spaces, including all higher simplices. -/
theorem Active.orbits [Categories.{u}.Quasicategory] (K : SSet.{u}) (hK : K.Quasicategory) :
    Active.Orbits K hK := by
  apply Active.of_diag
  intro b y
  exact Active.weak_of_core K hK b y (Active.Resolve.includeCore K hK b y)
    (Active.Resolve.include_eq K hK b y) (Active.Resolve.equiv K hK b y)

/-- The symmetric monoidal tuple construction is free on the given
small infinity-category. -/
theorem free_conditional (pres : SmallCategories.Expected.presentable.{u})
    (det : SmallCategories.Expected.detection.{u})
    (tests : InertMappingTests.Expected.comparisons.{u}) :
    Monoidal.Expected.free.{u} := by
  have : Categories.{u}.Quasicategory := pres.1.choose_spec.1
  exact free_of_orbits pres det tests Active.orbits

end GeoVolumeTwo.MotMonoidal

end

universe v8_closure_594586418c64fd6c_u0
theorem _root_.«GeoVolumeTwo».«MotMonoidal».«ambient» : _root_.«GeoVolumeTwo».«Mot».«Monoidal».«Expected».«ambient».{v8_closure_594586418c64fd6c_u0} :=
  @_root_.«GeoVolumeTwo».«MotMonoidal».«ambient_conditional».{v8_closure_594586418c64fd6c_u0} (@_root_.«GeoVolumeTwo».«MotCategories».«presentable».{v8_closure_594586418c64fd6c_u0}) (@_root_.«GeoVolumeTwo».«MotDiagramGenerators».«generators».{v8_closure_594586418c64fd6c_u0})
theorem _root_.«GeoVolumeTwo».«MotMonoidal».«comparisons» : _root_.«GeoVolumeTwo».«Mot».«Monoidal».«Expected».«comparisons».{v8_closure_594586418c64fd6c_u0} :=
  @_root_.«GeoVolumeTwo».«MotMonoidal».«comparisons_conditional».{v8_closure_594586418c64fd6c_u0} (@_root_.«GeoVolumeTwo».«MotInertMappingTests».«comparisons».{v8_closure_594586418c64fd6c_u0})
theorem _root_.«GeoVolumeTwo».«MotMonoidal».«free» : _root_.«GeoVolumeTwo».«Mot».«Monoidal».«Expected».«free».{v8_closure_594586418c64fd6c_u0} :=
  @_root_.«GeoVolumeTwo».«MotMonoidal».«free_conditional».{v8_closure_594586418c64fd6c_u0} (@_root_.«GeoVolumeTwo».«MotCategories».«presentable».{v8_closure_594586418c64fd6c_u0}) (@_root_.«GeoVolumeTwo».«MotCategories».«detection».{v8_closure_594586418c64fd6c_u0}) (@_root_.«GeoVolumeTwo».«MotInertMappingTests».«comparisons».{v8_closure_594586418c64fd6c_u0})
theorem _root_.«GeoVolumeTwo».«MotMonoidal».«reflection» : _root_.«GeoVolumeTwo».«Mot».«Monoidal».«Expected».«reflection».{v8_closure_594586418c64fd6c_u0} :=
  @_root_.«GeoVolumeTwo».«MotMonoidal».«reflection_conditional».{v8_closure_594586418c64fd6c_u0} (@_root_.«GeoVolumeTwo».«MotCategories».«presentable».{v8_closure_594586418c64fd6c_u0}) (@_root_.«GeoVolumeTwo».«MotDiagramGenerators».«generators».{v8_closure_594586418c64fd6c_u0}) (@_root_.«GeoVolumeTwo».«MotInertMappingTests».«comparisons».{v8_closure_594586418c64fd6c_u0}) (@_root_.«GeoVolumeTwo».«MotCategories».«detection».{v8_closure_594586418c64fd6c_u0})
theorem _root_.«GeoVolumeTwo».«MotMonoidal».«tupleCategory» : _root_.«GeoVolumeTwo».«Mot».«Monoidal».«Expected».«tupleCategory».{v8_closure_594586418c64fd6c_u0} :=
  @_root_.«GeoVolumeTwo».«MotMonoidal».«tupleCategory_conditional».{v8_closure_594586418c64fd6c_u0}
