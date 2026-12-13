import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayMotionFiltration
import Mathlib.Order.Zorn

open CategoryTheory SSet Opposite Limits
open scoped Simplicial
noncomputable section
universe v
namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing.Filtration
variable {X Z : SSet.{v}} {p : Z ⟶ X} {G : Z.Subcomplex} {d k : ℕ}

def Single (p : Z ⟶ X) (G : Z.Subcomplex) : Prop :=
  ∀ ⦃m⦄ ⦃x y : Z.obj m⦄, x ∈ G.obj m → y ∈ G.obj m → p.app m x = p.app m y → x = y

def Lands {T : SSet.{v}} (f : T ⟶ X) (A : X.Subcomplex) :=
  Subcomplex.range f ≤ A

lemma over {T : SSet.{v}} {f : T ⟶ X} {A : X.Subcomplex} :
    Lands f A ↔ ∀ m x, f.app m x ∈ A.obj m := by
  constructor
  · exact fun h m x => h m ⟨x,rfl⟩
  · rintro h m _ ⟨x,rfl⟩
    exact h m x

lemma appEq {T : SSet.{v}} {a b : T ⟶ X} (e : a = b) (m) (x : T.obj m) :
    a.app m x = b.app m x := by rw [e]

lemma Single.unique (s : Single p G) {T : SSet.{v}} {a b : T ⟶ Z}
    (ha : Lands a G) (hb : Lands b G) (e : a ≫ p = b ≫ p) : a = b := by
  ext m x
  exact s ((over.mp ha) _ x) ((over.mp hb) _ x) (appEq e _ x)

lemma Single.pull (s : Single p G) {T : SSet.{v}} (a : T ⟶ X)
    (h : Lands a (G.image p)) : ∃ b : T ⟶ Z, Lands b G ∧ b ≫ p = a := by
  have r : ∀ m x, ∃ z ∈ G.obj m, p.app m z = a.app m x := over.mp h
  choose b hb he using r
  let f : T ⟶ Z := {
    app m := ↾(b m)
    naturality := by
      intro m n g
      apply ConcreteCategory.hom_ext
      intro x
      refine s (hb n (T.map g x)) (G.map g (hb m x)) ?_
      change p.app n (b n (T.map g x)) = p.app n (Z.map g (b m x))
      rw [he, NatTrans.naturality_apply p, he, NatTrans.naturality_apply a] }
  exact ⟨f, over.mpr hb, by ext m x; exact he _ x⟩

def adjoin {ι : Type} (G : Z.Subcomplex) (b : ι → (Δ[d] ⟶ Z)) :=
  G ⊔ ⨆ i, Subcomplex.range (b i)

lemma mem_adjoin {ι : Type} {b : ι → (Δ[d] ⟶ Z)} {m} {x : Z.obj m} :
    x ∈ (adjoin G b).obj m ↔ x ∈ G.obj m ∨ ∃ i a, (b i).app m a = x := by
  change (_ ∨ x ∈ (⨆ i, Subcomplex.range (b i)).obj m) ↔ _
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  rfl

lemma image_adjoin {ι : Type} (b : ι → (Δ[d] ⟶ Z)) :
    (adjoin G b).image p = adjoin (G.image p) (fun i => b i ≫ p) := by
  ext m x
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases mem_adjoin.mp hz with h|⟨i,a,rfl⟩
    · exact mem_adjoin.mpr (.inl ⟨z,h,rfl⟩)
    · exact mem_adjoin.mpr (.inr ⟨i,a,rfl⟩)
  · intro hx
    rcases mem_adjoin.mp hx with ⟨z,h,rfl⟩|⟨i,a,rfl⟩
    · exact ⟨z,mem_adjoin.mpr (.inl h),rfl⟩
    · exact ⟨_,mem_adjoin.mpr (.inr ⟨i,a,rfl⟩),rfl⟩

lemma Single.attach {ι : Type} (s : Single p G) (b : ι → (Δ[d] ⟶ Z))
    (rim : ∀ i, Lands (∂Δ[d].ι ≫ b i) G)
    (nd : ∀ i, SSet.yonedaEquiv (b i ≫ p) ∈ X.nonDegenerate d)
    (inj : Function.Injective (fun i => SSet.yonedaEquiv (b i ≫ p)))
    (fresh : ∀ i, SSet.yonedaEquiv (b i ≫ p) ∉ (G.image p).obj _) :
    Single p (adjoin G b) := by
  intro m
  obtain ⟨⟨n⟩⟩ := m
  let y i := SSet.yonedaEquiv (b i ≫ p)
  have classify (x : Z _⦋n⦌) (h : x ∈ (adjoin G b).obj _) :
      x ∈ G.obj _ ∨ ∃ i, ∃ (f : ⦋n⦌ ⟶ ⦋d⦌), Epi f ∧
        (b i).app _ (stdSimplex.objEquiv.symm f) = x ∧ p.app _ x = X.map f.op (y i) := by
    rcases mem_adjoin.mp h with h|⟨i,a,rfl⟩
    · exact .inl h
    by_cases ha : a ∈ (boundary d).obj _
    · exact .inl (over.mp (rim i) _ ⟨a,ha⟩)
    refine .inr ⟨i,stdSimplex.objEquiv a,SimplexCategory.epi_iff_surjective.mpr
      (not_not.mp ha),by simp,?_⟩
    change (b i ≫ p).app _ a = _
    exact appEq
      (SSet.yonedaEquiv.symm_apply_apply (b i ≫ p)).symm _ a
  have out (i) (f : ⦋n⦌ ⟶ ⦋d⦌) [Epi f] : X.map f.op (y i) ∉ (G.image p).obj _ := by
    intro h
    apply fresh i
    rw [← Subcomplex.ofSimplex_le_iff, ← Subcomplex.ofSimplex_map_of_epi f (y i)]
    exact (Subcomplex.ofSimplex_le_iff ..).mpr h
  intro x z hx hz e
  rcases classify x hx with h|⟨i,f,hf,rfl,ex⟩ <;>
    rcases classify z hz with g|⟨j,t,ht,rfl,ez⟩
  · exact s h g e
  · exact (out j t ⟨_,h,e.trans ez⟩).elim
  · exact (out i f ⟨_,g,e.symm.trans ex⟩).elim
  · have eq := e.trans ez
    have hi := X.unique_nonDegenerate_simplex _ f ⟨_,nd i⟩ ex t ⟨_,nd j⟩ eq
    have he := X.unique_nonDegenerate_map _ f ⟨_,nd i⟩ ex t ⟨_,nd j⟩ eq
    obtain rfl := inj (congrArg Subtype.val hi)
    rw [he]

/-- An implication between memberships enforces simultaneous attachment. -/
def Closed (R : ∀ {m n}, X.obj m → X.obj n → Prop) (A : X.Subcomplex) : Prop :=
  ∀ ⦃m n⦄ ⦃x : X.obj m⦄ ⦃y : X.obj n⦄, R x y → x ∈ A.obj m → y ∈ A.obj n

lemma maximalExtension (p : Z ⟶ X) (A : X.Subcomplex)
    (R : ∀ {m n}, X.obj m → X.obj n → Prop) (start : Closed R A)
    (step : ∀ G : Z.Subcomplex, Single p G → A ≤ G.image p → Closed R (G.image p) →
      G.image p ≠ ⊤ → ∃ H : Z.Subcomplex, G < H ∧ Single p H ∧ Closed R (H.image p)) :
    Ext A.ι p (𝟙 X) := by
  intro a ha
  rw [Category.comp_id] at ha
  let S : Set Z.Subcomplex := { G | Single p G ∧ Closed R (G.image p) }
  have initial : (Subcomplex.range a).image p = A := by
    rw [← Subcomplex.range_comp, ha]
    ext m x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩
  have init : Subcomplex.range a ∈ S := by
    refine ⟨?_, initial.symm ▸ start⟩
    rintro m _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ e
    have h : x = y := Subtype.ext ((appEq ha m x).symm.trans (e.trans (appEq ha m y)))
    rw [h]
  have chains : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hc h _ _
    let U := ⨆ i : c, i.val
    have mem {m} (x : Z.obj m) : x ∈ U.obj m ↔ ∃ i : c, x ∈ i.val.obj m := by
      rw [show U = _ from rfl, Subfunctor.iSup_obj, Set.mem_iUnion]
    refine ⟨U,⟨?_,?_⟩,fun z hz => le_iSup (fun i : c => i.val) ⟨z,hz⟩⟩
    · intro m x y hx hy eq
      obtain ⟨i,hi⟩ := (mem x).mp hx
      obtain ⟨j,hj⟩ := (mem y).mp hy
      rcases h.total i.property j.property with ij|ji
      · exact (hc j.property).1 (ij m hi) hj eq
      · exact (hc i.property).1 hi (ji m hj) eq
    · rintro m n _ y r ⟨z,hz,rfl⟩
      obtain ⟨i,hi⟩ := (mem z).mp hz
      obtain ⟨w,hw,e⟩ := (hc i.property).2 r ⟨z,hi,rfl⟩
      exact ⟨w,(mem w).mpr ⟨i,hw⟩,e⟩
  obtain ⟨G,le,hG⟩ := zorn_le_nonempty₀ S chains _ init
  have s := hG.prop.1
  have full : G.image p = ⊤ := by
    by_contra ne
    have sub : A ≤ G.image p := by
      rw [← initial]
      rintro m _ ⟨z,hz,rfl⟩
      exact ⟨z,le m hz,rfl⟩
    obtain ⟨H,lt,hs,hc⟩ := step G s sub hG.prop.2 ne
    exact lt.not_ge (hG.2 ⟨hs,hc⟩ lt.le)
  obtain ⟨b,hb,eq⟩ := s.pull (𝟙 X) (by unfold Lands; rw [full]; exact le_top)
  refine ⟨b,s.unique ?_ le ?_,eq⟩
  · exact over.mpr (fun m x => over.mp hb m x.val)
  · rw [Category.assoc, eq, Category.comp_id, ha]

def rimMap (j : Fin (d+2)) : (∂Δ[d] : SSet.{v}) ⟶ (horn (d+1) j : SSet) where
  app m := ↾fun z => ⟨(stdSimplex.δ j).app m z.val, by
    obtain ⟨i,hi⟩ := (mem_boundary_iff_notMem_range z.val).mp z.property
    refine (mem_horn_iff_notMem_range _ _).mpr
      ⟨j.succAbove i,Fin.succAbove_ne _ _,?_⟩
    rintro ⟨a,ha⟩
    exact hi ⟨a,Fin.succAbove_right_injective (p := j) ha⟩⟩
  naturality := by intros; rfl

lemma rim_comp (j : Fin (d+2)) :
    rimMap.{v} j ≫ (horn _ _).ι = ∂Δ[d].ι ≫ stdSimplex.δ j := rfl

lemma boundaryLands {A : X.Subcomplex} (f : Δ[d+1] ⟶ X) (j : Fin (d+2))
    (h : Lands ((horn _ j).ι ≫ f) A) (e : Lands (stdSimplex.δ j ≫ f) A) :
    Lands (∂Δ[d+1].ι ≫ f) A := by
  rw [Lands, ← Subcomplex.image_eq_range]
  rw [Subcomplex.image_le_iff, boundary_eq_iSup, iSup_le_iff]
  intro i
  by_cases hi : i = j
  · subst i
    rw [← stdSimplex.ofSimplex_yonedaEquiv_δ, ← Subcomplex.range_eq_ofSimplex,
      ← Subcomplex.image_le_iff, ← Subcomplex.range_comp]
    exact e
  · apply (face_le_horn i j hi).trans
    rw [← Subcomplex.image_le_iff, Subcomplex.image_eq_range]
    exact h

def expand (A : X.Subcomplex) (a : Δ[d] ⟶ X) (b : Fin k → (Δ[d+1] ⟶ X)) :=
  adjoin (adjoin A (fun _ : Unit => a)) b

lemma inside {ι : Type} (b : ι → (Δ[d] ⟶ Z)) (i : ι) :
    Lands (b i) (adjoin G b) :=
  le_sup_of_le_right (le_iSup (fun j => Subcomplex.range (b j)) i)

lemma Single.extendGroup (s : Single p G)
    (a : Δ[d] ⟶ X) (b : Fin k → (Δ[d+1] ⟶ X)) (j : Fin (d+2))
    (face : ∀ i, stdSimplex.δ j ≫ b i = a)
    (nd : SSet.yonedaEquiv a ∈ X.nonDegenerate d)
    (upper : ∀ i, SSet.yonedaEquiv (b i) ∈ X.nonDegenerate (d+1))
    (inj : Function.Injective b) (fresh : SSet.yonedaEquiv a ∉ (G.image p).obj _)
    (rim : Lands (∂Δ[d].ι ≫ a) (G.image p))
    (walls : ∀ i, Lands ((horn _ j).ι ≫ b i) (G.image p))
    (lift : ∀ (u : (∂Δ[d] : SSet) ⟶ Z)
      (w : Fin k → ((horn _ j : SSet) ⟶ Z)), u ≫ p = ∂Δ[d].ι ≫ a →
      (∀ i, w i ≫ p = (horn _ j).ι ≫ b i) → (∀ i, rimMap j ≫ w i = u) →
      ∃ (A : Δ[d] ⟶ Z) (B : Fin k → (Δ[d+1] ⟶ Z)),
        ∂Δ[d].ι ≫ A = u ∧ A ≫ p = a ∧
        ∀ i, (horn _ j).ι ≫ B i = w i ∧ B i ≫ p = b i ∧ stdSimplex.δ j ≫ B i = A) :
    ∃ H : Z.Subcomplex, G < H ∧ Single p H ∧ H.image p = expand (G.image p) a b := by
  obtain ⟨u,hu,eu⟩ := s.pull _ rim
  choose w hw ew using fun i => s.pull _ (walls i)
  have eq (i) : rimMap j ≫ w i = u := by
    refine s.unique (over.mpr fun m x => over.mp (hw i) m _) hu ?_
    rw [Category.assoc,ew,← Category.assoc,rim_comp,Category.assoc,face,eu]
  obtain ⟨A,B,rA,pA,hB⟩ := lift u w eu ew eq
  let J := adjoin G (fun _ : Unit => A)
  have sj : Single p J := s.attach _ (fun _ => rA.symm ▸ hu)
    (fun _ => by rw [pA]; exact nd) (fun _ _ _ => Subsingleton.elim ..)
    (fun _ => by rw [pA]; exact fresh)
  have sub : G ≤ J := le_sup_left
  have inJ : Lands A J := inside (fun _ : Unit => A) ()
  have freshB (i) : SSet.yonedaEquiv (B i ≫ p) ∉ (J.image p).obj _ := by
    rw [(hB i).2.1]
    intro h
    rw [← Subcomplex.ofSimplex_le_iff, ← Subcomplex.range_eq_ofSimplex] at h
    have old : ¬ Lands (b i) (G.image p) := by
      intro he
      apply fresh
      rw [← Subcomplex.ofSimplex_le_iff, ← Subcomplex.range_eq_ofSimplex, ← face i]
      exact over.mpr (fun m x => over.mp he m _)
    rw [show J = _ from rfl,image_adjoin] at h
    have h' := (Subcomplex.ofSimplex_le_iff _ _).mp
      ((Subcomplex.range_eq_ofSimplex (b i)) ▸ h : Subcomplex.ofSimplex _ ≤ _)
    rcases mem_adjoin.mp h' with t|⟨_,x,hx⟩
    · apply old
      rwa [Lands,Subcomplex.range_eq_ofSimplex,Subcomplex.ofSimplex_le_iff]
    · have hmono := X.mono_of_nonDegenerate ⟨_,upper i⟩ (stdSimplex.objEquiv x)
        (SSet.yonedaEquiv (A ≫ p)) (by
          exact (appEq (SSet.yonedaEquiv.symm_apply_apply (A ≫ p)) _ x).trans hx)
      have := SimplexCategory.len_le_of_mono (stdSimplex.objEquiv x)
      simp at this
  refine ⟨adjoin J B,lt_of_le_not_ge (sub.trans le_sup_left) ?_,?_,?_⟩
  · intro h
    apply fresh
    rw [← pA,← Subcomplex.ofSimplex_le_iff,← Subcomplex.range_eq_ofSimplex]
    exact over.mpr (fun m x => ⟨_,h m (Or.inl (over.mp inJ m x)),rfl⟩)
  · apply sj.attach B _ _ _ freshB
    · intro i
      apply boundaryLands _ j
      · rw [(hB i).1]
        exact (hw i).trans sub
      · rw [(hB i).2.2]
        exact inJ
    · intro i
      rw [(hB i).2.1]
      exact upper i
    · intro i l h
      apply inj
      rw [← (hB i).2.1,← (hB l).2.1]
      exact SSet.yonedaEquiv.injective h
  · unfold expand J
    rw [image_adjoin,image_adjoin,pA, show (fun i => B i ≫ p) = b from
      funext fun i => (hB i).2.1]

open Mot Long Transitions
variable {N : ℕ}
abbrev Y (N : ℕ) := domain.{v} Δ[N]

inductive Admissible : {d k : ℕ} → Y.{v} N _⦋d⦌ → Fin (d+2) →
    (Fin k → Y.{v} N _⦋d+1⦌) → Prop
  | outputs {d k : ℕ} (y : Y N _⦋d⦌) (z : Fin k → Y N _⦋d+1⦌)
      (size : (y.2.1.obj (Fin.last d)).size = k) (ne : k ≠ 1)
      (h : ∀ i, Appended y i (z i)) : Admissible y (Fin.last _) z
  | inner {d : ℕ} (y : Y N _⦋d⦌) (z : Fin 1 → Y N _⦋d+1⦌) (j : Fin (d+2))
      (pos : 0 < j) (lt : j < Fin.last _) : Admissible y j z
  | active {d : ℕ} (y : Y N _⦋d⦌) (z : Fin 1 → Y N _⦋d+1⦌) (i : Fin (d+2))
      (hi : i.val = 1) (t : stdSimplex.asOrderHom (z 0).1 0 = 0)
      (u : stdSimplex.asOrderHom (z 0).1 i = 1)
      (s : stdSimplex.asOrderHom (z 0).2.2 0 = stdSimplex.asOrderHom (z 0).2.2 i)
      (r : ℕ) (e : base.map (line (Fin.zero_le i)).op (z 0).2.1 =
        arityEdge (some : Fin r → Option (Fin r)))
      (f : base.map (line (Fin.le_last i)).op (z 0).2.1 = arityEdge (collapse r)) :
      Admissible y 0 z

structure Block (N : ℕ) where
  d : ℕ
  k : ℕ
  y : Y.{v} N _⦋d⦌
  j : Fin (d+2)
  z : Fin k → Y.{v} N _⦋d+1⦌
  low : Relevant y
  high : ∀ i, Relevant (z i)
  inj : Function.Injective z
  face : ∀ i, (Y N).δ j (z i) = y
  kind : Admissible y j z

variable {W : SSet.{v+1}} {q : W ⟶ Y N}

lemma singleLift (j : Fin (d+2)) (a : Δ[d] ⟶ X) (b : Fin 1 → (Δ[d+1] ⟶ X))
    (e : stdSimplex.δ j ≫ b 0 = a)
    (h : Ext (horn _ j).ι p (b 0))
    (u : (∂Δ[d] : SSet) ⟶ Z) (w : Fin 1 → ((horn _ j : SSet) ⟶ Z))
    (_ : u ≫ p = ∂Δ[d].ι ≫ a) (hw : ∀ i, w i ≫ p = (horn _ j).ι ≫ b i)
    (he : ∀ i, rimMap j ≫ w i = u) :
    ∃ (A : Δ[d] ⟶ Z) (B : Fin 1 → (Δ[d+1] ⟶ Z)),
        ∂Δ[d].ι ≫ A = u ∧ A ≫ p = a ∧
        ∀ i, (horn _ j).ι ≫ B i = w i ∧ B i ≫ p = b i ∧ stdSimplex.δ j ≫ B i = A := by
  obtain ⟨L,hL,pL⟩ := h _ (hw 0)
  refine ⟨stdSimplex.δ j ≫ L,fun _ => L,?_,by rw [Category.assoc,pL,e],?_⟩
  · rw [← Category.assoc,← rim_comp,Category.assoc,hL,he]
  · intro i
    obtain rfl := Subsingleton.elim i 0
    exact ⟨hL,pL,rfl⟩

def Block.add (C : Block.{v} N) (A : (Y N).Subcomplex) :=
  expand A (SSet.yonedaEquiv.symm C.y) (fun i => SSet.yonedaEquiv.symm (C.z i))

structure Ready (C : Block.{v} N) (A : (Y N).Subcomplex) : Prop where
  fresh : C.y ∉ A.obj _
  rim : Lands (∂Δ[C.d].ι ≫ SSet.yonedaEquiv.symm C.y) A
  walls : ∀ i, Lands ((horn _ C.j).ι ≫ SSet.yonedaEquiv.symm (C.z i)) A

lemma Block.attach (C : Block.{v} N) (hi : innerFibrations q)
    (ha : ActiveLift q) (ho : OutputLift q) {G : W.Subcomplex}
    (s : Single q G) (r : Ready C (G.image q)) :
    ∃ H : W.Subcomplex, G < H ∧ Single q H ∧ H.image q = C.add (G.image q) := by
  rcases C with ⟨d,k,y,j,z,low,high,inj,face,kind⟩
  have f (i) : stdSimplex.δ j ≫ SSet.yonedaEquiv.symm (z i) = SSet.yonedaEquiv.symm y := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm,face]
  refine s.extendGroup (SSet.yonedaEquiv.symm y) (fun i => SSet.yonedaEquiv.symm (z i)) j f
    (by rw [Equiv.apply_symm_apply]; exact low.1)
    (fun i => by rw [Equiv.apply_symm_apply]; exact (high i).1)
    (SSet.yonedaEquiv.symm.injective.comp inj)
    (by rw [Equiv.apply_symm_apply]; exact r.fresh) r.rim r.walls ?_
  cases kind with
  | outputs _ _ sz ne h => exact ho y low _ sz ne z h
  | active _ _ i h t u s' r' e g =>
    exact singleLift _ _ _ (f 0) (ha _ (high 0) i h t u s' r' e g)
  | inner y₁ z₁ j pos lt =>
    apply singleLift _ _ _ (f 0)
    intro a e
    have : HasLiftingProperty (horn _ j).ι q :=
      hi _ (horn_ι_mem_innerHornInclusions pos lt)
    let sq : CommSq a (horn _ j).ι q (SSet.yonedaEquiv.symm (z₁ 0)) := ⟨e⟩
    exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

abbrev Cell (X : SSet.{v}) := Σ n : ℕ, X _⦋n⦌

lemma newCell {ι : Type} (b : ι → (Δ[d] ⟶ X)) {A : X.Subcomplex}
    (rim : ∀ i, Lands (∂Δ[d].ι ≫ b i) A)
    {m : ℕ} {x : X _⦋m⦌} (nd : x ∈ X.nonDegenerate m)
    (h : x ∈ (adjoin A b).obj _) (old : x ∉ A.obj _) :
    ∃ i, (⟨m,x⟩ : Cell X) = ⟨d,SSet.yonedaEquiv (b i)⟩ := by
  obtain ⟨i,a,rfl⟩ := (mem_adjoin.mp h).resolve_left old
  have he : Epi (stdSimplex.objEquiv a) := by
    apply SimplexCategory.epi_iff_surjective.mpr
    by_contra hn
    exact old (over.mp (rim i) _ ⟨a,hn⟩)
  have hm := X.mono_of_nonDegenerate ⟨_,nd⟩ (stdSimplex.objEquiv a)
    (SSet.yonedaEquiv (b i)) (appEq (SSet.yonedaEquiv.symm_apply_apply (b i)) _ a)
  have eq : m = d := le_antisymm (SimplexCategory.len_le_of_mono (stdSimplex.objEquiv a))
    (SimplexCategory.len_le_of_epi (stdSimplex.objEquiv a))
  subst m
  have eq' := SimplexCategory.eq_id_of_epi (stdSimplex.objEquiv a)
  have ea : a = stdSimplex.objEquiv.symm (𝟙 _) := stdSimplex.objEquiv.eq_symm_apply.mpr eq'
  subst a
  exact ⟨i,rfl⟩

def Block.contains (C : Block.{v} N) (x : Cell (Y N)) :=
  x = ⟨C.d,C.y⟩ ∨ ∃ i, x = ⟨C.d+1,C.z i⟩

def Present (A : (Y.{v} N).Subcomplex) (C : Block N) :=
  C.y ∈ A.obj _ ∧ ∀ i, C.z i ∈ A.obj _

lemma present_add (C : Block.{v} N) (A : (Y N).Subcomplex) : Present (C.add A) C := by
  constructor
  · exact mem_adjoin.mpr (.inl (mem_adjoin.mpr (.inr
      ⟨(),_,(SSet.yonedaEquiv.apply_symm_apply C.y)⟩)))
  · exact fun i => mem_adjoin.mpr (.inr ⟨i,_,SSet.yonedaEquiv.apply_symm_apply (C.z i)⟩)

lemma Ready.only {C : Block.{v} N} {A : (Y N).Subcomplex} (r : Ready C A)
    {m} {x : Y N _⦋m⦌} (nd : x ∈ (Y N).nonDegenerate m)
    (h : x ∈ (C.add A).obj _) (old : x ∉ A.obj _) : C.contains ⟨m,x⟩ := by
  let a := SSet.yonedaEquiv.symm C.y
  let b := fun i => SSet.yonedaEquiv.symm (C.z i)
  let J := adjoin A (fun _ : Unit => a)
  by_cases hj : x ∈ J.obj _
  · obtain ⟨_,e⟩ := newCell (fun _ : Unit => a) (fun _ => r.rim) nd hj old
    exact .inl (by unfold a at e; rw [Equiv.apply_symm_apply] at e; exact e)
  have rim (i) : Lands (∂Δ[C.d+1].ι ≫ b i) J := by
    apply boundaryLands _ C.j
    · exact (r.walls i).trans le_sup_left
    · unfold b
      rw [stdSimplex.δ_comp_yonedaEquiv_symm,C.face]
      exact inside (fun _ : Unit => a) ()
  obtain ⟨i,e⟩ := newCell b rim nd h hj
  exact .inr ⟨i,by unfold b at e; rw [Equiv.apply_symm_apply] at e; exact e⟩

/-- A family of blocks, with a well-founded order controlling the attaching maps. -/
structure Ordering (N : ℕ) where
  blocks : Set (Block.{v} N)
  before : blocks → blocks → Prop
  wf : WellFounded before
  unique : ∀ C D : blocks, C.val.contains ⟨D.val.d,D.val.y⟩ → C = D
  cover : ∀ {m} (x : Y.{v} N _⦋m⦌), Relevant x → ∃ C : blocks, C.val.contains ⟨m,x⟩
  earlier : ∀ (C : blocks) (A : (Y N).Subcomplex), fixedRegion N ≤ A →
    (∀ D, before D C → Present A D.val) →
    C.val.y ∉ A.obj _ → Ready C.val A

namespace Ordering
variable (O : Ordering.{v} N)

inductive Link : ∀ {m n}, (Y.{v} N).obj m → (Y.{v} N).obj n → Prop
  | mk (C : O.blocks) (i : Fin C.val.k) : Link C.val.y (C.val.z i)

lemma closedStart : Closed O.Link (fixedRegion N) := by
  intro m n x y h
  cases h with
  | mk C i => exact fun hx => (hx C.val.low.2).elim

lemma closedAdd {A : (Y N).Subcomplex} (h : Closed O.Link A) (C : O.blocks)
    (r : Ready C.val A) : Closed O.Link (C.val.add A) := by
  intro m n x y e hx
  cases e with
  | mk D i =>
    by_cases hd : D.val.y ∈ A.obj _
    · exact mem_adjoin.mpr (.inl (mem_adjoin.mpr (.inl (h (.mk D i) hd))))
    obtain rfl := O.unique C D (r.only D.val.low.1 hx hd)
    exact (present_add _ _).2 i

lemma existsReady {A : (Y N).Subcomplex} (sub : fixedRegion N ≤ A)
    (h : Closed O.Link A) (ne : A ≠ ⊤) : ∃ C : O.blocks, Ready C.val A := by
  by_contra! bad
  have all (C : O.blocks) : Present A C.val := by
    induction C using O.wf.induction with
    | h C ih =>
      have hy : C.val.y ∈ A.obj _ := by
        by_contra hy
        exact bad C (O.earlier C A sub ih hy)
      exact ⟨hy,fun i => h (.mk C i) hy⟩
  apply ne
  rw [Subcomplex.eq_top_iff_contains_nonDegenerate]
  intro m x nd
  by_cases hx : x ∈ (fixedRegion N).obj _
  · exact sub _ hx
  obtain ⟨C,eq⟩ := O.cover x ⟨nd,not_not.mp hx⟩
  have aux (t : Cell (Y N)) (e : C.val.contains t) : t.2 ∈ A.obj _ := by
    rcases e with rfl | ⟨i,rfl⟩
    · exact (all C).1
    · exact (all C).2 i
  exact aux _ eq

theorem sectionOfOrdering (ord : Ordering.{v} N) (q : W ⟶ Y N) (hi : innerFibrations q)
    (ha : ActiveLift q) (ho : OutputLift q) :
    Ext (fixedRegion N).ι q (𝟙 (Y N)) := by
  apply maximalExtension q _ ord.Link ord.closedStart
  intro G s sub closed ne
  obtain ⟨C,r⟩ := ord.existsReady sub closed ne
  obtain ⟨H,lt,sh,eq⟩ := C.val.attach hi ha ho s r
  exact ⟨H,lt,sh,eq.symm ▸ ord.closedAdd closed C r⟩

end Ordering

lemma faceTest (x : X _⦋d+1⦌) (A : X.Subcomplex) (i : Fin (d+2))
    (h : X.δ i x ∈ A.obj _) :
    stdSimplex.face {i}ᶜ ≤ A.preimage (SSet.yonedaEquiv.symm x) := by
  rw [← stdSimplex.ofSimplex_yonedaEquiv_δ, ← Subcomplex.range_eq_ofSimplex,
    ← Subcomplex.image_le_iff, ← Subcomplex.range_comp,
    stdSimplex.δ_comp_yonedaEquiv_symm,Subcomplex.range_eq_ofSimplex,
    Equiv.apply_symm_apply,Subcomplex.ofSimplex_le_iff]
  exact h

lemma hornTest (x : X _⦋d+1⦌) (A : X.Subcomplex) (j : Fin (d+2))
    (h : ∀ i, i ≠ j → X.δ i x ∈ A.obj _) :
    Lands ((horn _ j).ι ≫ SSet.yonedaEquiv.symm x) A := by
  rw [Lands,← Subcomplex.image_eq_range,Subcomplex.image_le_iff,horn_eq_iSup,iSup_le_iff]
  exact fun i => faceTest x A i.val (h i.val i.property)

lemma rimTest (x : X _⦋d+1⦌) (A : X.Subcomplex)
    (h : ∀ i, X.δ i x ∈ A.obj _) :
    Lands (∂Δ[d+1].ι ≫ SSet.yonedaEquiv.symm x) A := by
  rw [Lands,← Subcomplex.image_eq_range,Subcomplex.image_le_iff,boundary_eq_iSup,iSup_le_iff]
  exact fun i => faceTest x A i (h i)

abbrev Rank := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

def grade (w d b t : ℕ) : Rank := toLex (w,toLex (d,toLex (b,t)))

lemma lowerGrade {a b m n : ℕ} (ha : a ≤ b) (hm : m < n) (s t u v : ℕ) :
    grade a m s t < grade b n u v := by
  rcases ha.eq_or_lt with rfl|lt
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ hm)
  · exact Prod.Lex.left _ _ lt

/-- The degree of a block is computed on its lower simplex. The weight counts
costly edges. The last two coordinates are only needed for same-dimensional faces. -/
structure Grading (N : ℕ) where
  weight : ∀ {m}, Y.{v} N _⦋m⦌ → ℕ
  tie : ∀ {m}, Y.{v} N _⦋m⦌ → ℕ
  last : ∀ {m}, Y.{v} N _⦋m⦌ → ℕ
  face : ∀ {m} (x : Y N _⦋m+1⦌) (i), weight ((Y N).δ i x) ≤ weight x

namespace Grading
variable (g : Grading.{v} N)

def rank {m} (x : Y.{v} N _⦋m⦌) := grade (g.weight x) m (g.tie x) (g.last x)

lemma face_lt {m} (x : Y N _⦋m+1⦌) (i) :
    g.rank ((Y N).δ i x) < g.rank x :=
  lowerGrade (g.face x i) (Nat.lt_succ_self _) _ _ _ _

lemma byNondegenerate (A : (Y N).Subcomplex) (sub : fixedRegion N ≤ A)
    (r : Rank) (small : ∀ {m} (x : Y N _⦋m⦌), Relevant x → g.rank x < r → x ∈ A.obj _)
    {m} (x : Y N _⦋m⦌) (h : g.rank x ≤ r)
    (top : Relevant x → g.rank x = r → x ∈ A.obj _) : x ∈ A.obj _ := by
  induction m with
  | zero =>
    by_cases hx : x ∈ (fixedRegion N).obj _
    · exact sub _ hx
    have rel : Relevant x := ⟨by rw [nonDegenerate_zero]; exact Set.mem_univ _,not_not.mp hx⟩
    exact h.eq_or_lt.elim (top rel) (small x rel)
  | succ m ih =>
    by_cases hx : x ∈ (fixedRegion N).obj _
    · exact sub _ hx
    by_cases nd : x ∈ (Y N).nonDegenerate _
    · have rel : Relevant x := ⟨nd,not_not.mp hx⟩
      exact h.eq_or_lt.elim (top rel) (small x rel)
    rw [← mem_degenerate_iff_notMem_nonDegenerate,degenerate_eq_iUnion_range_σ,
      Set.mem_iUnion] at nd
    obtain ⟨i,u,rfl⟩ := nd
    have lt := lt_of_lt_of_le (g.face_lt ((Y N).σ i u) i.castSucc) h
    have e : (Y N).δ i.castSucc ((Y N).σ i u) = u := by
      rw [← ConcreteCategory.comp_apply,SimplicialObject.δ_comp_σ_self]
      rfl
    rw [e] at lt
    exact A.map (SimplexCategory.σ i).op (ih u lt.le (fun _ eq => (lt.ne eq).elim))

end Grading

namespace Grading
variable (g : Grading.{v} N)

lemma decrease {m} (x : Y N _⦋m⦌) {n} (y : Y N _⦋n⦌)
    (h : g.weight x ≤ g.weight y) (l : m < n) : g.rank x < g.rank y :=
  lowerGrade h l _ _ _ _

lemma smallerFace {m} (x : Y N _⦋m⦌) (A : (Y N).Subcomplex)
    (sub : fixedRegion N ≤ A)
    (small : ∀ {n} (y : Y N _⦋n⦌), Relevant y → g.rank y < g.rank x → y ∈ A.obj _) :
    Lands (∂Δ[m].ι ≫ SSet.yonedaEquiv.symm x) A := by
  cases m with
  | zero =>
    rw [Lands,← Subcomplex.image_eq_range,Subcomplex.image_le_iff,boundary_zero]
    exact bot_le
  | succ m =>
    apply rimTest
    intro i
    have lt := g.face_lt x i
    exact g.byNondegenerate A sub _ small _ lt.le (fun _ e => (lt.ne e).elim)

lemma sameDimension {m} (x : Y N _⦋m⦌) (A : (Y N).Subcomplex)
    (sub : fixedRegion N ≤ A)
    (small : ∀ {n} (y : Y N _⦋n⦌), Relevant y → g.rank y < g.rank x → y ∈ A.obj _)
    (y : Y N _⦋m⦌) (w : g.weight y ≤ g.weight x)
    (top : Relevant y → y ∈ A.obj _) : y ∈ A.obj _ := by
  by_cases hx : y ∈ (fixedRegion N).obj _
  · exact sub _ hx
  by_cases nd : y ∈ (Y N).nonDegenerate _
  · exact top ⟨nd,not_not.mp hx⟩
  cases m with
  | zero => exact (nd (by rw [nonDegenerate_zero]; exact Set.mem_univ _)).elim
  | succ m =>
    rw [← mem_degenerate_iff_notMem_nonDegenerate,degenerate_eq_iUnion_range_σ,
      Set.mem_iUnion] at nd
    obtain ⟨i,u,rfl⟩ := nd
    have lt := g.decrease _ x ((g.face _ i.castSucc).trans w) (Nat.lt_succ_self _)
    have e : (Y N).δ i.castSucc ((Y N).σ i u) = u := by
      rw [← ConcreteCategory.comp_apply,SimplicialObject.δ_comp_σ_self]
      rfl
    rw [e] at lt
    exact A.map (SimplexCategory.σ i).op
      (g.byNondegenerate A sub _ small u lt.le (fun _ eq => (lt.ne eq).elim))

/-- Sufficient tests on strings. Only nondegenerate faces outside the initial
region require identification of a block, and only at equal or larger raw rank. -/
structure Matching (g : Grading.{v} N) where
  blocks : Set (Block.{v} N)
  unique : ∀ C D : blocks, C.val.contains ⟨D.val.d,D.val.y⟩ → C = D
  cover : ∀ {m} (x : Y N _⦋m⦌), Relevant x → ∃ C : blocks, C.val.contains ⟨m,x⟩
  cost : ∀ (C : blocks) (i) (j), j ≠ C.val.j →
    g.weight ((Y N).δ j (C.val.z i)) ≤ g.weight C.val.y
  other : ∀ (C : blocks) (i) (j), j ≠ C.val.j →
    let x := (Y N).δ j (C.val.z i)
    Relevant x → g.rank C.val.y ≤ g.rank x →
    ∃ D : blocks, D.val.contains ⟨C.val.d,x⟩ ∧ g.rank D.val.y < g.rank C.val.y

def orderOfMatching (M : Matching g) : Ordering.{v} N where
  blocks := M.blocks
  before D C := g.rank D.val.y < g.rank C.val.y
  wf := InvImage.wf (fun C : M.blocks => g.rank C.val.y) wellFounded_lt
  unique := M.unique
  cover := M.cover
  earlier := by
    intro C A sub ih fresh
    have useBlock (D : M.blocks) (t : Cell (Y N)) (e : D.val.contains t)
        (lt : g.rank D.val.y < g.rank C.val.y) : t.2 ∈ A.obj _ := by
      rcases e with rfl|⟨i,rfl⟩
      · exact (ih D lt).1
      · exact (ih D lt).2 i
    have aux (D : M.blocks) (t : Cell (Y N)) (e : D.val.contains t) :
        g.rank D.val.y ≤ g.rank t.2 := by
      rcases e with rfl|⟨i,rfl⟩
      · exact le_rfl
      · have lt := g.face_lt (D.val.z i) D.val.j
        rw [D.val.face] at lt
        exact lt.le
    have small {n} (y : Y N _⦋n⦌) (r : Relevant y) (lt : g.rank y < g.rank C.val.y) :
        y ∈ A.obj _ := by
      obtain ⟨D,e⟩ := M.cover y r
      exact useBlock D _ e (lt_of_le_of_lt (aux D _ e) lt)
    refine ⟨fresh,g.smallerFace _ A sub small,?_⟩
    intro i
    apply hornTest
    intro j ne
    apply g.sameDimension _ A sub small _ (M.cost C i j ne)
    intro rel
    rcases lt_or_ge (g.rank ((Y N).δ j (C.val.z i))) (g.rank C.val.y) with lt|ge
    · exact small _ rel lt
    obtain ⟨D,e,h⟩ := M.other C i j ne rel ge
    exact useBlock D _ e h

end Grading

namespace Strings
variable {m n : ℕ}

abbrev ar (x : Y.{v} N _⦋m⦌) (i : Fin (m+1)) := (x.2.1.obj i).size
abbrev time (x : Y.{v} N _⦋m⦌) := stdSimplex.asOrderHom x.1
abbrev param (x : Y.{v} N _⦋m⦌) := stdSimplex.asOrderHom x.2.2
def arrow (x : Y.{v} N _⦋m⦌) {i j : Fin (m+1)} (h : i ≤ j) :
    Fin (ar x i) → Option (Fin (ar x j)) := x.2.1.map (homOfLE h)

lemma arrow_comp (x : Y.{v} N _⦋m⦌) {i j k : Fin (m+1)} (a : i ≤ j) (b : j ≤ k)
    (u : Fin (ar x i)) :
    arrow x (a.trans b) u = (arrow x a u).bind (arrow x b) := by
  have e := x.2.1.map_comp (homOfLE a) (homOfLE b)
  exact congrArg (fun f : Fin (ar x i) → Option (Fin (ar x k)) => f u) e

def Projection {r s : ℕ} (f : Fin r → Option (Fin s)) := ∀ j, ∃! i, f i = some j

lemma Projection.comp {r s t : ℕ} {f : Fin r → Option (Fin s)} {g : Fin s → Option (Fin t)}
    (hf : Projection f) (hg : Projection g) : Projection (fun i => (f i).bind g) := by
  intro k
  obtain ⟨j,hj,uj⟩ := hg k
  obtain ⟨i,hi,ui⟩ := hf j
  refine ⟨i,by dsimp only; rw [hi]; exact hj,?_⟩
  intro l hl
  cases e : f l with
  | none => simp [e] at hl
  | some v =>
    simp only [e,Option.bind_some] at hl
    exact ui _ (e.trans (congrArg some (uj v hl)))

/-- A projection can permute the surviving inputs. The split used to remove
dead inputs will choose a particular ordering. -/
def Free (x : Y.{v} N _⦋m⦌) {i j : Fin (m+1)} (h : i ≤ j) :=
  (time x i = 2 ↔ time x j = 2) ∧ param x i = param x j ∧ Projection (arrow x h)

lemma Free.comp {x : Y.{v} N _⦋m⦌} {i j k : Fin (m+1)} {a : i ≤ j} {b : j ≤ k}
    (ha : Free x a) (hb : Free x b) : Free x (a.trans b) := by
  refine ⟨ha.1.trans hb.1,ha.2.1.trans hb.2.1,?_⟩
  rw [show arrow x (a.trans b) = _ from funext (arrow_comp x a b)]
  exact ha.2.2.comp hb.2.2

def Labels (x : Y.{v} N _⦋m⦌) (w : ℕ) :=
  ∃ l : Fin (m+1) → ℕ, Monotone l ∧ (∀ i, l i ≤ w) ∧
    ∀ i j (h : i < j), l i = l j → Free x h.le

lemma labelsExist (x : Y.{v} N _⦋m⦌) : ∃ w, Labels x w := by
  exact ⟨m,Fin.val,fun _ _ h => h,fun i => Nat.le_of_lt_succ i.isLt,
    fun _ _ h e => (h.ne (Fin.ext e)).elim⟩

open Classical in
def cost (x : Y.{v} N _⦋m⦌) := Nat.find (labelsExist x)

lemma labels (x : Y.{v} N _⦋m⦌) : Labels x (cost x) := by
  classical
  exact Nat.find_spec (labelsExist x)

lemma bound {x : Y.{v} N _⦋m⦌} {w : ℕ} (h : Labels x w) : cost x ≤ w := by
  classical
  exact Nat.find_min' (labelsExist x) h

lemma cost_face (x : Y.{v} N _⦋m+1⦌) (i : Fin (m+2)) :
    cost ((Y N).δ i x) ≤ cost x := by
  obtain ⟨l,mono,h,free⟩ := labels x
  apply bound
  refine ⟨l ∘ i.succAbove,mono.comp (Fin.succAboveOrderEmb i).monotone,fun _ => h _,?_⟩
  intro a b ab e
  exact free _ _ ((Fin.succAboveOrderEmb i).strictMono ab) e

lemma cost_last (x : Y.{v} N _⦋m+1⦌)
    (ne : ¬ Free x (Fin.le_last (Fin.last m).castSucc)) :
    cost ((Y N).δ (Fin.last _) x) < cost x := by
  obtain ⟨l,mono,h,free⟩ := labels x
  let p := (Fin.last m).castSucc
  have lt : l p < l (Fin.last _) := (mono (Fin.le_last p)).lt_of_ne
    (fun e => ne (free _ _ (Fin.castSucc_lt_last _) e))
  refine lt_of_le_of_lt (bound (w := l p) ?_) (lt.trans_le (h _))
  let i := Fin.last (m+1)
  refine ⟨l ∘ i.succAbove,mono.comp (Fin.succAboveOrderEmb i).monotone,?_,?_⟩
  · intro a
    apply mono
    simp [i,p]; exact Fin.le_last _
  · intro a b ab e
    exact free _ _ ((Fin.succAboveOrderEmb i).strictMono ab) e

def grading (N : ℕ) : Grading.{v} N where
  weight := cost
  tie x := if ar x (Fin.last _) = 1 then 0 else 1
  last x := ∑ i, (ar x i + if time x i = 1 then 1 else 0)
  face := cost_face

lemma Free.refl (x : Y.{v} N _⦋m⦌) (i : Fin (m+1)) : Free x (le_refl i) := by
  refine ⟨Iff.rfl,rfl,?_⟩
  have e : arrow x (le_refl i) = some := x.2.1.map_id i
  rw [e]
  exact fun j => ⟨j,rfl,fun _ h => Option.some.inj h⟩

lemma Projection.cancel {r s t : ℕ} {f : Fin r → Option (Fin s)} {g : Fin s → Option (Fin t)}
    (hf : Projection f) (h : Projection (fun i => (f i).bind g)) : Projection g := by
  intro k
  obtain ⟨i,hi,ui⟩ := h k
  cases e : f i with
  | none => simp [e] at hi
  | some j =>
    simp only [e,Option.bind_some] at hi
    refine ⟨j,hi,?_⟩
    intro l hl
    obtain ⟨u,hu,_⟩ := hf l
    have eq : u = i := ui _ (by dsimp only; rw [hu]; exact hl)
    subst u
    exact Option.some.inj (hu.symm.trans e)

lemma Free.cancel {x : Y.{v} N _⦋m⦌} {i j k : Fin (m+1)} {a : i ≤ j} {b : j ≤ k}
    (ha : Free x a) (hab : Free x (a.trans b)) : Free x b := by
  refine ⟨ha.1.symm.trans hab.1,ha.2.1.symm.trans hab.2.1,ha.2.2.cancel ?_⟩
  rw [← show arrow x (a.trans b) = _ from funext (arrow_comp x a b)]
  exact hab.2.2

lemma cost_insert (x : Y.{v} N _⦋m+1⦌) (i : Fin (m+2)) (p : Fin (m+1))
    (h : ∀ a b (ab : a < b),
      Free x ((Fin.succAboveOrderEmb i).monotone
        ((SimplexCategory.σ p).toOrderHom.monotone ab.le)) → Free x ab.le) :
    cost x = cost ((Y N).δ i x) := by
  refine le_antisymm ?_ (cost_face x i)
  obtain ⟨l,mono,le,fr⟩ := labels ((Y N).δ i x)
  apply bound
  refine ⟨l ∘ (SimplexCategory.σ p).toOrderHom,mono.comp (SimplexCategory.σ p).toOrderHom.monotone,
    fun _ => le _,?_⟩
  intro a b ab e
  apply h a b ab
  have aux (u v : Fin (m+1)) (uv : u ≤ v) (eq : l u = l v) :
      Free ((Y N).δ i x) uv := by
    rcases uv.eq_or_lt with rfl|lt
    · exact Free.refl _ _
    · exact fr _ _ lt eq
  exact aux _ _ ((SimplexCategory.σ p).toOrderHom.monotone ab.le) e

lemma cost_projection (x : Y.{v} N _⦋m+1⦌) (p : Fin (m+1))
    (hp : Free x p.castSucc_le_succ) :
    cost x = cost ((Y N).δ p.succ x) := by
  apply cost_insert x p.succ p
  intro a b ab
  change Free x (show p.succ.succAbove (p.predAbove a) ≤ p.succ.succAbove (p.predAbove b)
    from (Fin.succAboveOrderEmb p.succ).monotone
      ((SimplexCategory.σ p).toOrderHom.monotone ab.le)) → _
  by_cases ha : a = p.succ
  · subst a
    simp only [Fin.predAbove_succ_self,Fin.succAbove_succ_self,
      Fin.succ_succAbove_predAbove ab.ne'] 
    exact fun h => Free.cancel (b := ab.le) hp h
  by_cases hb : b = p.succ
  · subst b
    simp only [Fin.predAbove_succ_self,Fin.succAbove_succ_self,
      Fin.succ_succAbove_predAbove ha]
    exact fun h => h.comp hp
  simp only [Fin.succ_succAbove_predAbove ha, Fin.succ_succAbove_predAbove hb]
  exact id

def Total {r s : ℕ} (f : Fin r → Option (Fin s)) := ∀ i, ∃ j, f i = some j

lemma Projection.cancelRight {r s t : ℕ} {f : Fin r → Option (Fin s)}
    {g : Fin s → Option (Fin t)} (hg : Projection g) (all : Total g)
    (h : Projection (fun i => (f i).bind g)) : Projection f := by
  intro j
  obtain ⟨k,hk⟩ := all j
  obtain ⟨i,hi,ui⟩ := h k
  refine ⟨i,?_,?_⟩
  · cases e : f i with
    | none => simp [e] at hi
    | some l =>
      simp only [e,Option.bind_some] at hi
      exact e.trans (congrArg some ((hg k).unique hi hk))
  · intro l hl
    apply ui
    change (f l).bind g = some k
    rw [show f l = some j from hl]
    exact hk

lemma Free.cancelRight {x : Y.{v} N _⦋m⦌} {i j k : Fin (m+1)} {a : i ≤ j} {b : j ≤ k}
    (hb : Free x b) (all : Total (arrow x b)) (hab : Free x (a.trans b)) : Free x a := by
  refine ⟨hab.1.trans hb.1.symm,hab.2.1.trans hb.2.1.symm,hb.2.2.cancelRight all ?_⟩
  rw [← show arrow x (a.trans b) = _ from funext (arrow_comp x a b)]
  exact hab.2.2

lemma cost_duplicate (x : Y.{v} N _⦋m+1⦌) (p : Fin (m+1))
    (hp : Free x p.castSucc_le_succ) (all : Total (arrow x p.castSucc_le_succ)) :
    cost x = cost ((Y N).δ p.castSucc x) := by
  apply cost_insert x p.castSucc p
  intro a b ab
  change Free x (show p.castSucc.succAbove (p.predAbove a) ≤ p.castSucc.succAbove (p.predAbove b)
    from (Fin.succAboveOrderEmb p.castSucc).monotone
      ((SimplexCategory.σ p).toOrderHom.monotone ab.le)) → _
  by_cases ha : a = p.castSucc
  · subst a
    simp only [Fin.predAbove_castSucc_self,Fin.succAbove_castSucc_self,
      Fin.succAbove_predAbove ab.ne']
    exact fun h => hp.comp h
  by_cases hb : b = p.castSucc
  · subst b
    simp only [Fin.predAbove_castSucc_self,Fin.succAbove_castSucc_self,
      Fin.succAbove_predAbove ha]
    exact fun h => Free.cancelRight (a := ab.le) hp all h
  simp only [Fin.succAbove_predAbove ha, Fin.succAbove_predAbove hb]
  exact id

lemma cost_walls (x : Y.{v} N _⦋m+1⦌) (j : Fin (m+2))
    (e : cost x = cost ((Y N).δ j x)) (i : Fin (m+2)) :
    cost ((Y N).δ i x) ≤ cost ((Y N).δ j x) :=
  (cost_face x i).trans e.le

lemma rank_last (x : Y.{v} N _⦋m+1⦌) (j : Fin (m+2))
    (e : cost x = cost ((Y N).δ j x))
    (ne : ¬ Free x (Fin.le_last (Fin.last m).castSucc)) :
    (grading N).rank ((Y N).δ (Fin.last _) x) < (grading N).rank ((Y N).δ j x) :=
  Prod.Lex.left _ _ ((cost_last x ne).trans_eq e)

def score (x : Y.{v} N _⦋m⦌) (i : Fin (m+1)) :=
  ar x i + if time x i = 1 then 1 else 0

lemma score_sum (x : Y.{v} N _⦋m+1⦌) (j : Fin (m+2)) :
    (grading N).last x = score x j + (grading N).last ((Y N).δ j x) :=
  Fin.sum_univ_succAbove (score x) j

lemma rank_output (x : Y.{v} N _⦋m+1⦌) (i j : Fin (m+2))
    (e : cost x = cost ((Y N).δ j x))
    (hi : ar ((Y N).δ i x) (Fin.last _) = 1)
    (hj : ar ((Y N).δ j x) (Fin.last _) ≠ 1) :
    (grading N).rank ((Y N).δ i x) < (grading N).rank ((Y N).δ j x) := by
  rcases (cost_walls x j e i).eq_or_lt with eq|lt
  · unfold Grading.rank grade
    change toLex (cost _,_) < toLex (cost _,_)
    rw [eq]
    apply Prod.Lex.right
    apply Prod.Lex.right
    apply Prod.Lex.left
    dsimp only [grading]; rw [ite_eq_left hi,ite_eq_right hj]; decide
  · exact Prod.Lex.left _ _ lt

lemma rank_exchange (x : Y.{v} N _⦋m+1⦌) (i j : Fin (m+2))
    (e : cost x = cost ((Y N).δ j x))
    (hi : ar ((Y N).δ i x) (Fin.last _) = 1)
    (hj : ar ((Y N).δ j x) (Fin.last _) = 1)
    (lt : score x j < score x i) :
    (grading N).rank ((Y N).δ i x) < (grading N).rank ((Y N).δ j x) := by
  rcases (cost_walls x j e i).eq_or_lt with eq|lt'
  · have et : (grading N).tie ((Y N).δ i x) = (grading N).tie ((Y N).δ j x) := by
      dsimp only [grading]; rw [ite_eq_left hi,ite_eq_left hj]
    unfold Grading.rank grade
    change toLex (cost _,_) < toLex (cost _,_)
    rw [eq,et]
    apply Prod.Lex.right
    apply Prod.Lex.right
    apply Prod.Lex.right
    have hs := (score_sum x j).symm.trans (score_sum x i)
    omega
  · exact Prod.Lex.left _ _ lt'

section Factor
variable {r s t : ℕ}

def live (f : Fin r → Option (Fin s)) := Finset.univ.filter (fun i => f i ≠ none)

lemma live_iff (f : Fin r → Option (Fin s)) (i : Fin r) :
    i ∈ live f ↔ f i ≠ none := by simp [live]

def project (S : Finset (Fin r)) (i : Fin r) : Option (Fin S.card) :=
  if h : i ∈ S then some ((S.orderIsoOfFin rfl).symm ⟨i,h⟩) else none

def residual (f : Fin r → Option (Fin s)) (j : Fin (live f).card) : Option (Fin s) :=
  f ((live f).orderIsoOfFin rfl j).val

lemma project_spec (S : Finset (Fin r)) (i : Fin r) (j : Fin S.card) :
    project S i = some j ↔ i = (S.orderIsoOfFin rfl j).val := by
  unfold project
  split
  next h =>
    rw [Option.some.injEq,OrderIso.symm_apply_eq]
    exact Subtype.ext_iff
  next h =>
    constructor
    · simp
    · intro e
      exact (h (e.symm ▸ (S.orderIsoOfFin rfl j).property)).elim

lemma projection_project (S : Finset (Fin r)) : Projection (project S) :=
  fun j => ⟨_,(project_spec S _ j).mpr rfl,fun i => (project_spec S i j).mp⟩

lemma project_residual (f : Fin r → Option (Fin s)) (i : Fin r) :
    (project (live f) i).bind (residual f) = f i := by
  unfold project
  split
  next h =>
    change residual f _ = _
    unfold residual
    rw [OrderIso.apply_symm_apply]
  next h =>
    exact (not_not.mp (mt (live_iff f i).mpr h)).symm

lemma total_residual (f : Fin r → Option (Fin s)) : Total (residual f) := by
  intro j
  exact Option.ne_none_iff_exists'.mp
    ((live_iff f _).mp ((live f).orderIsoOfFin rfl j).property)

lemma dead_drop {f : Fin r → Option (Fin s)} (h : ¬ Total f) : (live f).card < r := by
  refine lt_of_lt_of_eq ?_ (Finset.card_fin r)
  apply Finset.card_lt_card
  refine ⟨Finset.subset_univ _,?_⟩
  intro e
  apply h
  intro i
  exact Option.ne_none_iff_exists'.mp ((live_iff f i).mp (e (Finset.mem_univ _)))

lemma live_comp (f : Fin r → Option (Fin s)) {g : Fin s → Option (Fin t)}
    (h : Total g) : live (fun i => (f i).bind g) = live f := by
  ext i
  rw [live_iff,live_iff]
  cases f i with
  | none => simp
  | some j =>
    obtain ⟨k,e⟩ := h j
    simp [e]

lemma total_comp {f : Fin r → Option (Fin s)} {g : Fin s → Option (Fin t)}
    (hf : Total f) (hg : Total g) : Total (fun i => (f i).bind g) := by
  intro i
  obtain ⟨j,e⟩ := hf i
  dsimp only
  rw [e]
  exact hg j

lemma total_left {f : Fin r → Option (Fin s)} {g : Fin s → Option (Fin t)}
    (h : Total (fun i => (f i).bind g)) : Total f := by
  intro i
  cases e : f i with
  | none => have := h i; simp [e] at this
  | some j => exact ⟨j,rfl⟩

end Factor

def Dead (x : Y.{v} N _⦋m⦌) (i : Fin (m+1)) := ¬ Total (arrow x (Fin.le_last i))

lemma alive_last (x : Y.{v} N _⦋m⦌) : ¬ Dead x (Fin.last _) := by
  intro h
  apply h
  have e : arrow x (Fin.le_last (Fin.last _)) = some := x.2.1.map_id _
  rw [e]
  exact fun i => ⟨i,rfl⟩

lemma live_edge (x : Y.{v} N _⦋m⦌) {i j : Fin (m+1)} (h : i ≤ j) (a : ¬ Dead x j) :
    live (arrow x (Fin.le_last i)) = live (arrow x h) := by
  rw [show arrow x (Fin.le_last i) = _ from funext (arrow_comp x h (Fin.le_last j))]
  exact live_comp _ (not_not.mp a)

lemma dead_edge (x : Y.{v} N _⦋m⦌) {i j : Fin (m+1)} (h : i ≤ j)
    (a : Dead x i) (b : ¬ Dead x j) : ¬ Total (arrow x h) := by
  intro t
  apply a
  rw [show arrow x (Fin.le_last i) = _ from funext (arrow_comp x h (Fin.le_last j))]
  exact total_comp t (not_not.mp b)

section Append
open ComposableArrows
variable {C : Type v} [Category.{0} C]

lemma mk_eq {a b c d : C} {f : a ⟶ b} {g : c ⟶ d} (h : mk₁ f = mk₁ g)
    (l : a = c) (r : b = d) : f = eqToHom l ≫ g ≫ eqToHom r.symm := by
  subst c d
  have e := congrArg (fun F : ComposableArrows C 1 => Arrow.mk F.hom) h
  have s : f = g := by
    change Arrow.mk f = Arrow.mk g at e
    cases e
    rfl
  simp [s]

def step (x : ComposableArrows C m) (i : Fin m) :=
  mk₁ (x.map (homOfLE i.castSucc_le_succ))

lemma chain_ext {x y : ComposableArrows C m} (o : ∀ i, x.obj i = y.obj i)
    (h : ∀ i, step x i = step y i) : x = y := by
  apply ComposableArrows.ext o
  intro i hi
  exact mk_eq (h ⟨i,hi⟩) (o _) (o _)

lemma stepLast (x : ComposableArrows C (m+1)) (i : Fin m) :
    step ((nerve C).δ (Fin.last _) x) i = step x i.castSucc := by
  let f (a b : Fin (m+2)) (h : a ≤ b) := mk₁ (x.map (homOfLE h))
  change f ((Fin.last _).succAbove i.castSucc) ((Fin.last _).succAbove i.succ) _ =
    f i.castSucc.castSucc i.castSucc.succ _
  simp [Fin.castSucc_succ]

lemma chainAppend (x : ComposableArrows C m) {b : C} (f : x.obj (Fin.last _) ⟶ b) :
    ∃ z : ComposableArrows C (m+1), (nerve C).δ (Fin.last _) z = x ∧
      (nerve C).map (lastEdge m).op z = mk₁ f := by
  let o : Fin (m+2) → C := Fin.lastCases b x.obj
  have oc (i : Fin (m+1)) : o i.castSucc = x.obj i := by simp [o]
  have ol : o (Fin.last _) = b := by simp [o]
  have arrows (i : Fin (m+1)) : ∃ g : o i.castSucc ⟶ o i.succ,
      mk₁ g = Fin.lastCases (mk₁ f) (step x) i := by
    cases i using Fin.lastCases with
    | last =>
      refine ⟨eqToHom (oc _) ≫ f ≫ eqToHom ol.symm,?_⟩
      rw [mk₁_eqToHom_comp,mk₁_comp_eqToHom,Fin.lastCases_last]
    | cast i =>
      have e : o i.castSucc.succ = x.obj i.succ := by rw [← Fin.castSucc_succ,oc]
      refine ⟨eqToHom (oc _) ≫ x.map (homOfLE i.castSucc_le_succ) ≫ eqToHom e.symm,?_⟩
      rw [mk₁_eqToHom_comp,mk₁_comp_eqToHom,Fin.lastCases_castSucc]
      rfl
  choose g hg using arrows
  let z := mkOfObjOfMapSucc o g
  have hz (i : Fin (m+1)) : step z i = Fin.lastCases (mk₁ f) (step x) i := by
    exact (mkOfObjOfMapSucc_arrow o g i.val i.isLt).trans (hg i)
  refine ⟨z,chain_ext ?_ ?_,?_⟩
  · intro i
    rw [nerve.δ_obj,Fin.succAbove_last_apply]
    exact oc _
  · intro i
    rw [stepLast,hz,Fin.lastCases_castSucc]
  · rw [← mk₁_hom ((nerve C).map (lastEdge m).op z)]
    exact (hz (Fin.last m)).trans (Fin.lastCases_last ..)

end Append

lemma last_time {x : Y.{v} N _⦋m⦌} (h : Relevant x) : time x (Fin.last _) = 2 := by
  obtain ⟨i,hi⟩ := h.2.2.1
  have le := (time x).monotone (Fin.le_last i)
  change time x i = 2 at hi
  exact le_antisymm (Fin.le_last _) (hi ▸ le : (2 : Fin 3) ≤ time x (Fin.last m))

lemma relevant_of_face {x : Y.{v} N _⦋m+1⦌} {i : Fin (m+2)}
    (h : Relevant ((Y N).δ i x)) (nd : x ∈ (Y N).nonDegenerate _) : Relevant x := by
  refine ⟨nd,?_⟩
  by_contra hn
  exact (fixedRegion N).map (SimplexCategory.δ i).op (show x ∈ (fixedRegion N).obj _ from hn) h.2

lemma repeat_last (x : (Δ[n] : SSet.{v}) _⦋m⦌) :
    stdSimplex.asOrderHom ((Δ[n] : SSet).σ (Fin.last m) x) (Fin.last (m+1)) =
      stdSimplex.asOrderHom x (Fin.last m) := by
  change stdSimplex.asOrderHom x ((Fin.last m).predAbove (Fin.last m).succ) = _
  rw [Fin.predAbove_succ_self]

lemma existsAppended (x : Y.{v} N _⦋m⦌) (h : Relevant x) (i : Fin (ar x (Fin.last _))) :
    ∃ z, Appended x i z := by
  obtain ⟨b,hb,eb⟩ := chainAppend (C := PointedArity.{v+1}) x.2.1
    (b := ⟨1⟩) (inert _ i)
  let t := (Δ[2] : SSet).σ (Fin.last m) x.1
  let s := (Δ[N] : SSet).σ (Fin.last m) x.2.2
  let z : Y N _⦋m+1⦌ := (t,b,s)
  refine ⟨z,?_,(repeat_last x.1).trans (last_time h),repeat_last x.2.2,eb⟩
  change ((Δ[2] : SSet).δ (Fin.last m).succ t,
    base.δ (Fin.last (m+1)) b,(Δ[N] : SSet).δ (Fin.last m).succ s) = x
  exact Prod.ext (δ_comp_σ_succ_apply (Fin.last m) x.1)
    (Prod.ext hb (δ_comp_σ_succ_apply (Fin.last m) x.2.2))

lemma nd_last {X : SSet.{v}} (x : X _⦋m+1⦌)
    (nd : X.δ (Fin.last _) x ∈ X.nonDegenerate _)
    (ne : ∀ y, X.σ (Fin.last _) y ≠ x) : x ∈ X.nonDegenerate _ := by
  by_contra h
  rw [← mem_degenerate_iff_notMem_nonDegenerate,degenerate_eq_iUnion_range_σ,
      Set.mem_iUnion] at h
  obtain ⟨i,y,rfl⟩ := h
  cases m with
  | zero => exact ne y (by rw [show i = Fin.last 0 by omega])
  | succ m =>
    cases i using Fin.lastCases with
    | last => exact ne _ rfl
    | cast i =>
      change X.δ (Fin.last _).succ (X.σ i.castSucc y) ∈ _ at nd
      rw [δ_comp_σ_of_gt_apply (Fin.castSucc_lt_last i)] at nd
      exact nd (X.σ_mem_degenerate _ _)

lemma appended_relevant {x : Y.{v} N _⦋m⦌} {z : Y N _⦋m+1⦌}
    (h : Relevant x) (ne : k ≠ 1) {i : Fin k} (a : Appended x i z) : Relevant z := by
  have hr : Relevant ((Y N).δ (Fin.last _) z) := a.1.symm ▸ h
  apply relevant_of_face hr
  apply nd_last _ hr.1
  intro y hy
  have e := a.2.2.2
  rw [← hy] at e
  have l := congrArg (fun u : base.{v} _⦋1⦌ => (u.obj 0).size) e
  have r := congrArg (fun u : base.{v} _⦋1⦌ => (u.obj 1).size) e
  change ar y ((Fin.last m).predAbove (Fin.last m).castSucc) = k at l
  change ar y ((Fin.last m).predAbove (Fin.last m).succ) = 1 at r
  rw [Fin.predAbove_castSucc_self] at l
  rw [Fin.predAbove_succ_self] at r
  exact ne (l.symm.trans r)

lemma appended_injective {x : Y.{v} N _⦋m⦌} {z : Fin k → Y N _⦋m+1⦌}
    (a : ∀ i, Appended x i (z i)) : Function.Injective z := by
  intro i j h
  have e := (a i).2.2.2
  rw [h,(a j).2.2.2] at e
  have g : (inert.{v+1} k j : Fin k → Option (Fin 1)) = inert k i := by
    have eq := mk_eq (C := PointedArity.{v+1}) (f := inert k j) (g := inert k i) e rfl rfl
    simpa using eq
  have eq := congrFun g i
  by_contra ne
  simp [inert,ne] at eq

def outputBlock (x : Y.{v} N _⦋m⦌) (h : Relevant x) (ne : ar x (Fin.last _) ≠ 1) :
    Block.{v} N where
  d := m
  k := ar x (Fin.last _)
  y := x
  j := Fin.last _
  z i := (existsAppended x h i).choose
  low := h
  high i := appended_relevant h ne (existsAppended x h i).choose_spec
  inj := appended_injective (fun i => (existsAppended x h i).choose_spec)
  face i := (existsAppended x h i).choose_spec.1
  kind := .outputs _ _ rfl ne (fun i => (existsAppended x h i).choose_spec)

lemma projection_edge {r s : ℕ} (f : Fin r → Option (Fin s))
    (h : Projection f) (u : base.{v} _⦋1⦌) (e : u = arityEdge f) :
    Projection (r := (u.obj 0).size) (s := (u.obj 1).size) (u.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) := by
  subst u
  exact h

lemma inert_projection {r : ℕ} (i : Fin r) :
    Projection (inert.{v+1} r i : Fin r → Option (Fin 1)) := by
  intro j
  obtain rfl := Subsingleton.elim j 0
  refine ⟨i,by simp [inert],?_⟩
  intro u hu
  by_contra ne
  simp [inert,ne] at hu

lemma appended_free {x : Y.{v} N _⦋m⦌} {z : Y N _⦋m+1⦌}
    (h : Relevant x) {i : Fin k} (a : Appended x i z) :
    Free z (Fin.le_last (Fin.last m).castSucc) := by
  have et := congrArg (fun u : Y N _⦋m⦌ => time u (Fin.last _)) a.1
  have ep := congrArg (fun u : Y N _⦋m⦌ => param u (Fin.last _)) a.1
  change time z ((Fin.last _).succAbove (Fin.last m)) = time x _ at et
  change param z ((Fin.last _).succAbove (Fin.last m)) = param x _ at ep
  rw [Fin.succAbove_last_apply,last_time h] at et
  rw [Fin.succAbove_last_apply] at ep
  refine ⟨iff_of_true et a.2.1,ep.trans a.2.2.1.symm,?_⟩
  exact projection_edge _ (inert_projection i) _ a.2.2.2

lemma output_cost {x : Y.{v} N _⦋m⦌} {z : Y N _⦋m+1⦌}
    (h : Relevant x) {i : Fin k} (a : Appended x i z) : cost z = cost x :=
  (cost_projection z (Fin.last _) (appended_free h a)).trans (congrArg cost a.1)

lemma chainLast_ext {C : Type v} [Category.{0} C] {u v : ComposableArrows C (m+1)}
    (e : (nerve C).δ (Fin.last _) u = (nerve C).δ (Fin.last _) v)
    (h : (nerve C).map (lastEdge m).op u = (nerve C).map (lastEdge m).op v) :
    u = v := by
  apply chain_ext
  · intro i
    cases i using Fin.lastCases with
    | last => exact congrArg (fun F : ComposableArrows C 1 => F.obj 1) h
    | cast i =>
      have a := congrArg (fun F : ComposableArrows C m => F.obj i) e
      simpa only [nerve.δ_obj,Fin.succAbove_last_apply] using a
  · intro i
    cases i using Fin.lastCases with
    | last => exact congrArg (fun F : ComposableArrows C 1 => ComposableArrows.mk₁ F.hom) h
    | cast i => rw [← stepLast,← stepLast,e]

lemma simplexLast_ext {u v : (Δ[n] : SSet.{v}) _⦋m+1⦌}
    (e : (Δ[n] : SSet).δ (Fin.last _) u = (Δ[n] : SSet).δ (Fin.last _) v)
    (h : stdSimplex.asOrderHom u (Fin.last _) = stdSimplex.asOrderHom v (Fin.last _)) :
    u = v := by
  apply stdSimplex.objEquiv.injective
  ext i : 3
  cases i using Fin.lastCases with
  | last => exact h
  | cast i =>
    have a := congrArg (fun z : (Δ[n] : SSet) _⦋m⦌ => stdSimplex.asOrderHom z i) e
    change stdSimplex.asOrderHom u ((Fin.last _).succAbove i) =
      stdSimplex.asOrderHom v ((Fin.last _).succAbove i) at a
    rw [Fin.succAbove_last_apply] at a
    exact a

lemma appended_unique {x : Y.{v} N _⦋m⦌} {z w : Y N _⦋m+1⦌}
    {i : Fin k} (a : Appended x i z) (b : Appended x i w) : z = w := by
  have e := a.1.trans b.1.symm
  exact Prod.ext (simplexLast_ext (congrArg Prod.fst e) (a.2.1.trans b.2.1.symm))
    (Prod.ext (chainLast_ext (congrArg (fun u => u.2.1) e)
      (a.2.2.2.trans b.2.2.2.symm))
      (simplexLast_ext (congrArg (fun u => u.2.2) e) (a.2.2.1.trans b.2.2.1.symm)))

/-- To verify a matching it suffices to check the other faces that are themselves
lower members. If the face is upper, its lower partner has strictly smaller
dimension and at most the cost of the original lower member. -/
structure Partition (N : ℕ) where
  blocks : Set (Block.{v} N)
  unique : ∀ C D : blocks, C.val.contains ⟨D.val.d,D.val.y⟩ → C = D
  cover : ∀ {m} (x : Y N _⦋m⦌), Relevant x → ∃ C : blocks, C.val.contains ⟨m,x⟩
  same : ∀ (C : blocks) i, cost (C.val.z i) = cost C.val.y
  lower : ∀ (C D : blocks) i j, j ≠ C.val.j →
    (⟨C.val.d,(Y N).δ j (C.val.z i)⟩ : Cell (Y N)) = ⟨D.val.d,D.val.y⟩ →
    (grading N).rank D.val.y < (grading N).rank C.val.y

def Partition.matching (P : Partition.{v} N) : Grading.Matching (grading N) where
  blocks := P.blocks
  unique := P.unique
  cover := P.cover
  cost := fun C i j _ => (cost_face _ j).trans (P.same C i).le
  other := by
    intro C i j ne x rel _
    obtain ⟨D,h⟩ := P.cover x rel
    refine ⟨D,h,?_⟩
    rcases h with e|⟨l,e⟩
    · exact P.lower C D i j ne e
    have len : C.val.d = D.val.d + 1 := congrArg Sigma.fst e
    have w : cost x = cost (D.val.z l) :=
      congrArg (fun t : Cell (Y N) => cost t.2) e
    apply (grading N).decrease _ _ _ (by omega)
    change cost D.val.y ≤ cost C.val.y
    rw [← P.same D l,← w]
    exact (cost_face _ _).trans (P.same C i).le

theorem ofPartitions (p : ∀ N, Partition.{v} N) : Expected.filtration.{v} := by
  intro N W q hi ha ho
  exact Ordering.sectionOfOrdering
    ((grading N).orderOfMatching (p N).matching) q hi ha ho

section Duplicate

structure FirstOne (x : Y.{v} N _⦋m⦌) (p : Fin (m+1)) : Prop where
  atOne : time x p = 1
  before : ∀ i, i < p → time x i = 0

lemma firstOne_exists {x : Y.{v} N _⦋m⦌} (h : Relevant x) : ∃ p, FirstOne x p := by
  let s := Finset.univ.filter (fun i => time x i = 1)
  obtain ⟨i,hi⟩ := h.2.1
  have hn : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let p := s.min' hn
  have hp := (Finset.mem_filter.mp (s.min'_mem hn)).2
  refine ⟨p,hp,?_⟩
  intro j hj
  have hle : time x j ≤ 1 := ((time x).monotone hj.le).trans_eq hp
  have hne : time x j ≠ 1 := fun eq =>
    hj.not_ge (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩))
  have hlt := hle.lt_of_ne hne
  exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt))

variable {x : Y.{v} N _⦋m⦌} {p : Fin (m+1)}

def newTime (_h : FirstOne x p) : Fin (m+2) →o Fin 3 where
  toFun i := if i ≤ p.castSucc then 0 else time x (p.predAbove i)
  monotone' := by
    intro i j e
    by_cases hi : i ≤ p.castSucc
    · simp only [ite_eq_left hi]; exact Fin.zero_le _
    · dsimp only; rw [ite_eq_right hi,ite_eq_right (show ¬ j ≤ p.castSucc from fun hj => hi (e.trans hj))]
      exact (time x).monotone ((SimplexCategory.σ p).toOrderHom.monotone e)

def duplicate (h : FirstOne x p) : Y.{v} N _⦋m+1⦌ :=
  (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (newTime h)),
    ((Y N).σ p x).2)

lemma duplicate_face (h : FirstOne x p) : (Y N).δ p.castSucc (duplicate h) = x := by
  have e := congrArg Prod.snd (δ_comp_σ_self_apply p x)
  refine Prod.ext ?_ e
  apply stdSimplex.objEquiv.injective
  ext i : 3
  change (if p.castSucc.succAbove i ≤ p.castSucc then (0 : Fin 3) else
    time x (p.predAbove (p.castSucc.succAbove i))) = time x i
  rw [Fin.predAbove_succAbove]
  split
  next e =>
    have hi : i < p := by
      by_contra! lt
      rw [Fin.succAbove_castSucc_of_le _ _ lt] at e
      exact (Fin.castSucc_lt_iff_succ_le.mpr (Fin.succ_le_succ_iff.mpr lt)).not_ge e
    exact (h.before _ hi).symm
  next => rfl

lemma duplicate_zero (h : FirstOne x p) : time (duplicate h) p.castSucc = 0 := by
  exact ite_eq_left (le_refl _)

lemma duplicate_one (h : FirstOne x p) : time (duplicate h) p.succ = 1 := by
  change (if p.succ ≤ p.castSucc then (0 : Fin 3) else time x (p.predAbove p.succ)) = _
  rw [ite_eq_right ((show p.castSucc < p.succ from Fin.castSucc_lt_succ).not_ge),Fin.predAbove_succ_self,h.atOne]

lemma duplicate_param (h : FirstOne x p) :
    param (duplicate h) p.castSucc = param (duplicate h) p.succ := by
  change param x (p.predAbove p.castSucc) = param x (p.predAbove p.succ)
  rw [Fin.predAbove_castSucc_self,Fin.predAbove_succ_self]

lemma duplicate_line (h : FirstOne x p) :
    base.map (line p.castSucc_le_succ).op (duplicate h).2.1 =
      arityEdge (some : Fin (ar x p) → Option (Fin (ar x p))) := by
  have e : line (n := ⦋m+1⦌) p.castSucc_le_succ ≫ SimplexCategory.σ p =
      SimplexCategory.Hom.mk (OrderHom.const _ p) := by
    ext i : 3
    fin_cases i
    · exact Fin.predAbove_castSucc_self _
    · exact Fin.predAbove_succ_self _
  change base.map (line p.castSucc_le_succ).op (base.map (SimplexCategory.σ p).op x.2.1) = _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,e]
  refine (ComposableArrows.mk₁_hom (base.map (show ⦋1⦌ ⟶ ⦋m⦌ from SimplexCategory.Hom.mk (OrderHom.const (Fin 2) p)).op x.2.1)).symm.trans ?_
  change ComposableArrows.mk₁ (x.2.1.map (𝟙 p)) = _
  exact congrArg (fun f : x.2.1.obj p ⟶ x.2.1.obj p => ComposableArrows.mk₁ f) (x.2.1.map_id p)

lemma free_total_of_id {u : Y.{v} N _⦋m+1⦌} {r : ℕ}
    (t : time u p.castSucc = 0) (w : time u p.succ = 1)
    (a : param u p.castSucc = param u p.succ)
    (e : base.map (line p.castSucc_le_succ).op u.2.1 =
      arityEdge (some : Fin r → Option (Fin r))) :
    Free u p.castSucc_le_succ ∧ Total (arrow u p.castSucc_le_succ) := by
  have aux (z : base.{v} _⦋1⦌) (he : z = arityEdge (some : Fin r → Option (Fin r))) :
      Total (r := (z.obj 0).size) (s := (z.obj 1).size)
        (z.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) := by
    subst z
    exact fun i => ⟨i,rfl⟩
  exact ⟨⟨by rw [t,w]; decide,a,projection_edge _
    (fun i => ⟨i,rfl,fun _ eq => Option.some.inj eq⟩) _ e⟩,aux _ e⟩

lemma duplicate_cost (h : FirstOne x p) : cost (duplicate h) = cost x := by
  obtain ⟨f,t⟩ := free_total_of_id (duplicate_zero h) (duplicate_one h)
    (duplicate_param h) (duplicate_line h)
  rw [cost_duplicate _ _ f t,duplicate_face]

lemma duplicate_score (h : FirstOne x p) :
    score (duplicate h) p.castSucc < score (duplicate h) p.succ := by
  have e : ar (duplicate h) p.castSucc = ar (duplicate h) p.succ := by
    change ar x (p.predAbove p.castSucc) = ar x (p.predAbove p.succ)
    rw [Fin.predAbove_castSucc_self,Fin.predAbove_succ_self]
  unfold score
  rw [e,duplicate_zero,duplicate_one]
  simp

end Duplicate

lemma collapse_eq {a b : PointedArity.{v+1}} (f : a ⟶ b) (h : b.size = 1)
    (t : Total (r := a.size) (s := b.size) f) :
    ComposableArrows.mk₁ f = arityEdge (collapse a.size) := by
  obtain ⟨l⟩ := b
  change l = 1 at h
  subst l
  have eq : (f : Fin a.size → Option (Fin 1)) = collapse a.size := by
    funext i
    obtain ⟨j,hj⟩ := t i
    exact hj.trans (congrArg some (Subsingleton.elim j 0))
  exact congrArg (fun g : a ⟶ (⟨1⟩ : PointedArity.{v+1}) => ComposableArrows.mk₁ g) eq

lemma collapse_line {x : Y.{v} N _⦋m⦌} {p : Fin (m+1)}
    (end1 : ar x (Fin.last _) = 1) (a : ¬ Dead x p) :
    base.map (line (Fin.le_last p)).op x.2.1 = arityEdge (collapse (ar x p)) := by
  refine (ComposableArrows.mk₁_hom (base.map (line (Fin.le_last p)).op x.2.1)).symm.trans ?_
  exact collapse_eq (x.2.1.map (homOfLE (Fin.le_last p))) end1 (not_not.mp a)

lemma duplicate_tail {x : Y.{v} N _⦋m⦌} {p : Fin (m+1)}
    (h : FirstOne x p) (end1 : ar x (Fin.last _) = 1) (a : ¬ Dead x p) :
    base.map (line (Fin.le_last p.succ)).op (duplicate h).2.1 =
      arityEdge (collapse (ar x p)) := by
  have e : line (n := ⦋m+1⦌) (Fin.le_last p.succ) ≫ SimplexCategory.σ p =
      line (n := ⦋m⦌) (Fin.le_last p) := by
    ext i : 3
    fin_cases i
    · exact Fin.predAbove_succ_self _
    · exact Fin.predAbove_succ_of_le _ _ (Fin.le_last p)
  change base.map (line (Fin.le_last p.succ)).op
    (base.map (SimplexCategory.σ p).op x.2.1) = _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,e]
  exact collapse_line end1 a

def duplicateBlock {x : Y.{v} N _⦋m⦌} {p : Fin (m+1)}
    (r : Relevant x) (h : FirstOne x p) (end1 : ar x (Fin.last _) = 1)
    (alive : ∀ i, ¬ Dead x i) (nd : duplicate h ∈ (Y N).nonDegenerate _) :
    Block.{v} N where
  d := m
  k := 1
  y := x
  j := p.castSucc
  z _ := duplicate h
  low := r
  high _ := relevant_of_face (show Relevant ((Y N).δ p.castSucc (duplicate h)) by
    rw [duplicate_face]; exact r) nd
  inj := fun _ _ _ => Subsingleton.elim _ _
  face _ := duplicate_face h
  kind := by
    by_cases hp : p = 0
    · subst p
      exact Admissible.active _ _ (0 : Fin (m+1)).succ rfl
        (duplicate_zero h) (duplicate_one h) (duplicate_param h) _
        (duplicate_line h) (duplicate_tail h end1 (alive 0))
    · exact Admissible.inner _ _ _ (Fin.pos_of_ne_zero (by simpa using hp))
        (Fin.castSucc_lt_last _)

section Retraction
open ComposableArrows
variable {C : Type v} [Category.{0} C]
/-- Replace one object by a retract through which all strict outgoing arrows factor. -/
structure RetractAt (u : ComposableArrows C m) (i : Fin (m+1)) where
  obj : C
  take : u.obj i ⟶ obj
  back : obj ⟶ u.obj i
  split : back ≫ take = 𝟙 obj
  pass : ∀ j (e : i < j), take ≫ back ≫ u.map (homOfLE e.le) = u.map (homOfLE e.le)

namespace RetractAt
variable {u : ComposableArrows C m} {i : Fin (m+1)}
def trivial (u : ComposableArrows C m) (i : Fin (m+1)) : RetractAt u i where
  obj := u.obj i
  take := 𝟙 _
  back := 𝟙 _
  split := by simp
  pass := by simp

def replace (r : ∀ i, RetractAt u i) : ComposableArrows C m where
  obj j := (r j).obj
  map {a b} f := (r a).back ≫ u.map f ≫ (r b).take
  map_id a := by simp [split]
  map_comp {a b c} f g := by
    rcases (leOfHom g).eq_or_lt with e|lt
    · subst c
      have eg : g = 𝟙 b := Subsingleton.elim ..
      rw [eg]
      simp [split]
    · have e : g = homOfLE lt.le := Subsingleton.elim ..
      rw [e,u.map_comp]
      simp only [Category.assoc]
      rw [← Category.assoc (r b).back, ← Category.assoc (r b).take, (r b).pass c lt]

def atIndex (r : RetractAt u i) (j : Fin (m+1)) : RetractAt u j :=
  if e : i = j then e ▸ r else trivial u j

def insertAt (r : RetractAt u i) := replace r.atIndex

lemma at_self (r : RetractAt u i) : r.atIndex i = r := by unfold atIndex; rw [dite_eq_left rfl]
lemma at_ne (r : RetractAt u i) {j} (h : i ≠ j) : r.atIndex j = trivial u j := by
  unfold atIndex; rw [dite_eq_right h]

lemma omitFace {u : ComposableArrows C (m+1)} {i : Fin (m+2)} (r : RetractAt u i) :
    (nerve C).δ i r.insertAt = (nerve C).δ i u := by
  apply chain_ext
  · intro j
    change (r.atIndex (i.succAbove j)).obj = _
    unfold atIndex
    rw [dite_eq_right (Fin.succAbove_ne _ _).symm]
    rfl
  · intro j
    have aux (a b : Fin (m+2)) (h : a ≤ b) (ha : i ≠ a) (hb : i ≠ b) :
        mk₁ (r.insertAt.map (homOfLE h)) = mk₁ (u.map (homOfLE h)) := by
      change mk₁ ((r.atIndex a).back ≫ u.map (homOfLE h) ≫ (r.atIndex b).take) = _
      rw [r.at_ne ha,r.at_ne hb]; simp [trivial]
    exact aux _ _ ((Fin.succAboveOrderEmb i).monotone j.castSucc_le_succ)
      (Fin.succAbove_ne _ _).symm (Fin.succAbove_ne _ _).symm

lemma incoming (r : RetractAt u i) {j : Fin (m+1)} (h : j < i) :
    mk₁ (r.insertAt.map (homOfLE h.le)) = mk₁ (u.map (homOfLE h.le) ≫ r.take) := by
  change mk₁ ((r.atIndex j).back ≫ u.map (homOfLE h.le) ≫ (r.atIndex i).take) = _
  rw [r.at_ne h.ne',r.at_self]; simp [trivial]

lemma outgoing (r : RetractAt u i) {j : Fin (m+1)} (h : i < j) :
    mk₁ (r.insertAt.map (homOfLE h.le)) = mk₁ (r.back ≫ u.map (homOfLE h.le)) := by
  change mk₁ ((r.atIndex i).back ≫ u.map (homOfLE h.le) ≫ (r.atIndex j).take) = _
  rw [r.at_self,r.at_ne h.ne]; simp [trivial]

end RetractAt
end Retraction

section DeadInsert
open ComposableArrows
variable {x : Y.{v} N _⦋m⦌} {p : Fin (m+1)}

structure LastDead (x : Y.{v} N _⦋m⦌) (p : Fin (m+1)) : Prop where
  dead : Dead x p
  after : ∀ j, p < j → ¬ Dead x j

def survivors (x : Y.{v} N _⦋m⦌) (p : Fin (m+1)) := live (arrow x (Fin.le_last p))

def includeLive {r : ℕ} (S : Finset (Fin r)) (i : Fin S.card) : Option (Fin r) :=
  some (S.orderIsoOfFin rfl i).val

lemma live_split {r : ℕ} (S : Finset (Fin r)) (i : Fin S.card) :
    (includeLive S i).bind (project S) = some i :=
  (project_spec S _ i).mpr rfl

lemma live_pass {r s : ℕ} (f : Fin r → Option (Fin s)) (S : Finset (Fin r))
    (h : S = live f) (i : Fin r) :
    (project S i).bind (fun j => (includeLive S j).bind f) = f i := by
  subst S
  exact project_residual _ _

def liveRetract (h : LastDead x p) : RetractAt x.2.1 p where
  obj := ⟨(survivors x p).card⟩
  take := project (survivors x p)
  back := includeLive (survivors x p)
  split := funext (live_split (survivors x p))
  pass _j e := funext (live_pass (arrow x e.le) (survivors x p) (live_edge x e.le (h.after _ e)))

lemma liftRetract {C : Type v} [Category.{0} C] {u : ComposableArrows C m}
    (r : RetractAt u p) :
    ∃ s : RetractAt ((nerve C).σ p u) p.succ, s.obj = r.obj ∧
      mk₁ (((nerve C).σ p u).map (homOfLE p.castSucc_le_succ) ≫ s.take) = mk₁ r.take := by
  let f := (SimplexCategory.σ p).toOrderHom
  have a : f p.succ = p := Fin.predAbove_succ_self _
  have b : f p.castSucc = p := Fin.predAbove_castSucc_self _
  have gt (j : Fin (m+2)) (e : p.succ < j) : p < f j := by
    obtain ⟨l,rfl⟩ := Fin.eq_succ_of_ne_zero e.ne_zero
    have lt := Fin.succ_lt_succ_iff.mp e
    change p < p.predAbove l.succ
    rw [Fin.predAbove_succ_of_le _ _ lt.le]
    exact lt
  have build (i : Fin (m+1)) (hi : f p.succ = i)
      (R : RetractAt u i) :
      ∃ s : RetractAt ((nerve C).σ p u) p.succ, s.obj = R.obj ∧
        mk₁ (((nerve C).σ p u).map (homOfLE p.castSucc_le_succ) ≫ s.take) = mk₁ R.take := by
    subst i
    refine ⟨⟨R.obj,R.take,R.back,R.split,?_⟩,rfl,?_⟩
    · intro j e
      exact R.pass (f j) (a.symm ▸ gt j e)
    · have eq (i j : Fin (m+1)) (e : i ≤ j) (hij : i = j) (d : C) (g : u.obj j ⟶ d) :
          mk₁ (u.map (homOfLE e) ≫ g) = mk₁ g := by
        subst j
        change mk₁ (u.map (𝟙 i) ≫ g) = _
        rw [u.map_id,Category.id_comp]
      exact eq _ _ (f.monotone p.castSucc_le_succ) (b.trans a.symm) _ R.take
  exact build p a r

lemma insert_live (h : LastDead x p) :
    ∃ z : Y.{v} N _⦋m+1⦌, (Y N).δ p.succ z = x ∧
      time z p.castSucc = time z p.succ ∧ param z p.castSucc = param z p.succ ∧
      base.map (line p.castSucc_le_succ).op z.2.1 = arityEdge (project (survivors x p)) := by
  obtain ⟨s,_,e⟩ := liftRetract (liveRetract h)
  let y := (Y N).σ p x
  let z : Y N _⦋m+1⦌ := (y.1,s.insertAt,y.2.2)
  refine ⟨z,?_,?_,?_,?_⟩
  · have a := δ_comp_σ_succ_apply p x
    have b := congrArg Prod.fst a
    have c := congrArg (fun t => t.2.2) a
    have d := congrArg (fun t => t.2.1) a
    exact Prod.ext b (Prod.ext (s.omitFace.trans d) c)
  · change time x (p.predAbove p.castSucc) = time x (p.predAbove p.succ)
    rw [Fin.predAbove_castSucc_self,Fin.predAbove_succ_self]
  · change param x (p.predAbove p.castSucc) = param x (p.predAbove p.succ)
    rw [Fin.predAbove_castSucc_self,Fin.predAbove_succ_self]
  · refine (mk₁_hom (base.map (line p.castSucc_le_succ).op z.2.1)).symm.trans ?_
    exact (s.incoming Fin.castSucc_lt_succ).trans e

def inserted (h : LastDead x p) := (insert_live h).choose

lemma inserted_face (h : LastDead x p) : (Y N).δ p.succ (inserted h) = x :=
  (insert_live h).choose_spec.1

lemma inserted_free (h : LastDead x p) : Free (inserted h) p.castSucc_le_succ := by
  obtain ⟨_,t,a,e⟩ := (insert_live h).choose_spec
  exact ⟨iff_of_eq (congrArg (· = 2) t),a,projection_edge _ (projection_project _) _ e⟩

lemma inserted_cost (h : LastDead x p) : cost (inserted h) = cost x :=
  (cost_projection _ _ (inserted_free h)).trans (congrArg cost (inserted_face h))

lemma edge_sizes {z : Y.{v} N _⦋m+1⦌} {r s : ℕ} {f : Fin r → Option (Fin s)}
    (e : base.map (line p.castSucc_le_succ).op z.2.1 = arityEdge f) :
    ar z p.castSucc = r ∧ ar z p.succ = s :=
  ⟨congrArg (fun a : base.{v} _⦋1⦌ => (a.obj 0).size) e,
   congrArg (fun a : base.{v} _⦋1⦌ => (a.obj 1).size) e⟩

lemma inserted_score (h : LastDead x p) :
    score (inserted h) p.succ < score (inserted h) p.castSucc := by
  have e := (insert_live h).choose_spec.2.2.2
  obtain ⟨a,b⟩ := edge_sizes (z := inserted h) (p := p) e
  have t : time (inserted h) p.castSucc = time (inserted h) p.succ :=
    (insert_live h).choose_spec.2.1
  unfold score
  rw [a,b,t]
  exact Nat.add_lt_add_right (dead_drop h.dead) _

lemma LastDead.lt (h : LastDead x p) : p < Fin.last _ :=
  (Fin.le_last p).lt_of_ne (by intro e; subst p; exact alive_last x h.dead)

def deadBlock (r : Relevant x) (h : LastDead x p)
    (nd : inserted h ∈ (Y N).nonDegenerate _) : Block.{v} N where
  d := m
  k := 1
  y := x
  j := p.succ
  z _ := inserted h
  low := r
  high _ := relevant_of_face (show Relevant ((Y N).δ p.succ (inserted h)) by
    rw [inserted_face]; exact r) nd
  inj := fun _ _ _ => Subsingleton.elim _ _
  face _ := inserted_face h
  kind := .inner _ _ _ (Fin.succ_pos p) (Fin.succ_lt_succ_iff.mpr h.lt)

end DeadInsert

lemma firstOne_unique {x : Y.{v} N _⦋m⦌} {i j : Fin (m+1)}
    (a : FirstOne x i) (b : FirstOne x j) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim ((by decide : (1 : Fin 3) ≠ 0) (a.atOne.symm.trans (b.before _ lt)))
  · exact eq
  · exact False.elim ((by decide : (1 : Fin 3) ≠ 0) (b.atOne.symm.trans (a.before _ gt)))

lemma lastDead_unique {x : Y.{v} N _⦋m⦌} {i j : Fin (m+1)}
    (a : LastDead x i) (b : LastDead x j) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (a.after j lt b.dead).elim
  · exact eq
  · exact (b.after i gt a.dead).elim

lemma lastDead_exists {x : Y.{v} N _⦋m⦌} (h : ∃ i, Dead x i) : ∃ p, LastDead x p := by
  classical
  let s := Finset.univ.filter (Dead x)
  obtain ⟨i,hi⟩ := h
  have hn : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine ⟨s.max' hn,(Finset.mem_filter.mp (s.max'_mem hn)).2,?_⟩
  intro j lt d
  exact lt.not_ge (s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩))

def lowCell (C : Block.{v} N) : Cell (Y N) := ⟨C.d,C.y⟩
def highCell (C : Block.{v} N) (i : Fin C.k) : Cell (Y N) := ⟨C.d+1,C.z i⟩

inductive Chosen : Block.{v} N → Prop
  | output {m : ℕ} (x : Y.{v} N _⦋m⦌) (r : Relevant x) (ne : ar x (Fin.last _) ≠ 1) :
      Chosen (outputBlock x r ne)
  | dead {m : ℕ} {x : Y.{v} N _⦋m⦌} {p : Fin (m+1)} (r : Relevant x)
      (end1 : ar x (Fin.last _) = 1) (h : LastDead x p)
      (nd : inserted h ∈ (Y N).nonDegenerate _) : Chosen (deadBlock r h nd)
  | active {m : ℕ} {x : Y.{v} N _⦋m⦌} {p : Fin (m+1)} (r : Relevant x)
      (h : FirstOne x p) (end1 : ar x (Fin.last _) = 1) (alive : ∀ i, ¬ Dead x i)
      (nd : duplicate h ∈ (Y N).nonDegenerate _) : Chosen (duplicateBlock r h end1 alive nd)

lemma Chosen.same {C : Block.{v} N} (h : Chosen C) (i : Fin C.k) :
    cost (C.z i) = cost C.y := by
  cases h with
  | output x r _ => exact output_cost r (existsAppended x r i).choose_spec
  | dead _ _ d _ => exact inserted_cost d
  | active _ t _ _ _ => exact duplicate_cost t

lemma Chosen.lower_unique {C D : Block.{v} N} (a : Chosen C) (b : Chosen D)
    (e : lowCell C = lowCell D) : C = D := by
  cases a <;> cases b <;> cases e
  · rfl
  · contradiction
  · contradiction
  · contradiction
  · rename_i a _ _ _ _ b _
    obtain rfl := lastDead_unique a b
    rfl
  · rename_i a _ _ _ _ _ alive _
    exact (alive _ a.dead).elim
  · contradiction
  · rename_i alive _ _ _ _ b _
    exact (alive _ b.dead).elim
  · rename_i a _ _ _ _ _ b _ _ _
    obtain rfl := firstOne_unique a b
    rfl

def Marked (x : Y.{v} N _⦋m⦌) : Prop :=
  ar x (Fin.last _) = 1 ∧
    ((∃ p, ∃ h : LastDead x p, inserted h ∈ (Y N).degenerate _) ∨
     ((∀ i, ¬ Dead x i) ∧ ∃ p, ∃ h : FirstOne x p, duplicate h ∈ (Y N).degenerate _))

lemma lower_or_marked (x : Y.{v} N _⦋m⦌) (r : Relevant x) :
    (∃ C : Block.{v} N, Chosen C ∧ lowCell C = ⟨m,x⟩) ∨ Marked x := by
  by_cases he : ar x (Fin.last _) = 1
  · by_cases d : ∃ i, Dead x i
    · obtain ⟨p,h⟩ := lastDead_exists d
      by_cases nd : inserted h ∈ (Y N).degenerate _
      · exact .inr ⟨he,.inl ⟨p,h,nd⟩⟩
      · exact .inl ⟨_,.dead r he h nd,rfl⟩
    · push Not at d
      obtain ⟨p,h⟩ := firstOne_exists r
      by_cases nd : duplicate h ∈ (Y N).degenerate _
      · exact .inr ⟨he,.inr ⟨d,p,h,nd⟩⟩
      · exact .inl ⟨_,.active r h he d nd,rfl⟩
  · exact .inl ⟨_,.output x r he,rfl⟩

lemma Chosen.unmarked {C : Block.{v} N} (h : Chosen C) : ¬ Marked C.y := by
  cases h with
  | output _ _ ne => exact fun t => ne t.1
  | dead _ _ a nd =>
    rintro ⟨_,⟨i,b,deg⟩|⟨all,_⟩⟩
    · obtain rfl := lastDead_unique a b
      exact nd deg
    · exact all _ a.dead
  | active _ a _ alive nd =>
    rintro ⟨_,⟨i,b,_⟩|⟨_,i,b,deg⟩⟩
    · exact alive _ b.dead
    · obtain rfl := firstOne_unique a b
      exact nd deg

def Pending (N : ℕ) : Prop :=
  (∀ {m} (x : Y.{v} N _⦋m⦌), Relevant x → Marked x →
    ∃ C : Block.{v} N, Chosen C ∧ ∃ i, (⟨m,x⟩ : Cell (Y N)) = highCell C i) ∧
  (∀ C : Block.{v} N, Chosen C → ∀ i, Marked (C.z i)) ∧
  (∀ C : Block.{v} N, Chosen C → ∀ i j, j ≠ C.j →
    let x := (Y N).δ j (C.z i)
    Relevant x → ¬ Marked x → (grading N).rank x < (grading N).rank C.y)

def partitionOfMarks (h : Pending.{v} N) : Partition.{v} N where
  blocks := { C | Chosen C }
  unique := by
    intro C D e
    rcases e with eq|⟨i,eq⟩
    · exact Subtype.ext (Chosen.lower_unique C.property D.property eq.symm)
    · have aux (t : Cell (Y N)) (e : t = highCell C.val i) : Marked t.2 := by
        subst t
        exact h.2.1 _ C.property i
      exact (Chosen.unmarked D.property (aux _ eq)).elim
  cover := by
    intro m x r
    rcases lower_or_marked x r with ⟨C,c,e⟩|mark
    · exact ⟨⟨C,c⟩,.inl e.symm⟩
    obtain ⟨C,c,i,e⟩ := h.1 x r mark
    exact ⟨⟨C,c⟩,.inr ⟨i,e⟩⟩
  same := fun C => Chosen.same C.property
  lower := by
    intro C D i j ne e
    have aux (t : Cell (Y N)) (eq : t = lowCell D.val) : Relevant t.2 ∧ ¬ Marked t.2 := by
      subst t
      exact ⟨D.val.low,Chosen.unmarked D.property⟩
    have hx := aux _ e
    have lt := h.2.2 _ C.property i j ne hx.1 hx.2
    exact (congrArg (fun t : Cell (Y N) => (grading N).rank t.2) e).symm.trans_lt lt

theorem ofMarks (h : ∀ N, Pending.{v} N) : Expected.filtration.{v} :=
  ofPartitions fun N => partitionOfMarks (h N)

/-- When deleting one vertex gives a nondegenerate simplex, any degeneracy
must repeat the deleted vertex together with one of its immediate neighbors. -/
lemma repeat_near {X : SSet.{v}} {z : X _⦋m+1⦌} {j : Fin (m+2)}
    (nd : X.δ j z ∈ X.nonDegenerate m) (dg : z ∈ X.degenerate (m+1)) :
    ∃ i : Fin (m+1), (j = i.castSucc ∨ j = i.succ) ∧ X.σ i (X.δ j z) = z := by
  rw [degenerate_eq_iUnion_range_σ,Set.mem_iUnion] at dg
  obtain ⟨i,y,rfl⟩ := dg
  by_cases e : j = i.castSucc
  · exact ⟨i,.inl e,by rw [e,δ_comp_σ_self_apply]⟩
  by_cases e' : j = i.succ
  · exact ⟨i,.inr e',by rw [e',δ_comp_σ_succ_apply]⟩
  cases m with
  | zero => fin_cases i; fin_cases j <;> first | exact (e rfl).elim | exact (e' rfl).elim
  | succ m =>
    by_cases l : j < i.castSucc
    · obtain ⟨a,rfl⟩ := Fin.eq_succ_of_ne_zero (show i ≠ 0 by intro eq; subst i; exact (Fin.not_lt_zero j) l)
      obtain ⟨b,rfl⟩ := Fin.eq_castSucc_of_ne_last (show j ≠ Fin.last _ from (l.trans_le (Fin.le_last _)).ne)
      rw [δ_comp_σ_of_le_apply (show b ≤ a.castSucc from Fin.le_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp l))] at nd
      exact (nd (X.σ_mem_degenerate _ _)).elim
    · rw [δ_comp_σ_of_gt'_apply (show i.succ < j from (Fin.castSucc_lt_iff_succ_le.mp ((le_of_not_gt l).lt_of_ne (Ne.symm e))).lt_of_ne (Ne.symm e'))] at nd
      exact (nd (X.σ_mem_degenerate _ _)).elim

lemma repeat_time (x : Y.{v} N _⦋m⦌) (p : Fin (m+1)) :
    time ((Y N).σ p x) p.castSucc = time ((Y N).σ p x) p.succ := by
  change time x (p.predAbove p.castSucc) = time x (p.predAbove p.succ)
  rw [Fin.predAbove_castSucc_self,Fin.predAbove_succ_self]

lemma repeat_score (x : Y.{v} N _⦋m⦌) (p : Fin (m+1)) :
    score ((Y N).σ p x) p.castSucc = score ((Y N).σ p x) p.succ := by
  have eq : ar ((Y N).σ p x) p.castSucc = ar ((Y N).σ p x) p.succ := by
    change ar x (p.predAbove p.castSucc) = ar x (p.predAbove p.succ)
    rw [Fin.predAbove_castSucc_self,Fin.predAbove_succ_self]
  unfold score
  rw [repeat_time,eq]

lemma duplicate_degenerate {x : Y.{v} N _⦋m⦌} {p : Fin (m+1)}
    (r : Relevant x) (h : FirstOne x p) :
    duplicate h ∈ (Y N).degenerate _ ↔
      ∃ i : Fin (m+1), p.castSucc = i.succ ∧ (Y N).σ i x = duplicate h := by
  constructor
  · intro dg
    have nd : (Y N).δ p.castSucc (duplicate h) ∈ (Y N).nonDegenerate _ := by
      rw [duplicate_face]; exact r.1
    obtain ⟨i,he,eq⟩ := repeat_near nd dg
    rw [duplicate_face] at eq
    rcases he with he|he
    · obtain rfl := Fin.castSucc_injective _ he
      have e := repeat_score x p
      rw [eq] at e
      exact ((duplicate_score h).ne e).elim
    exact ⟨i,he,eq⟩
  · rintro ⟨i,_,e⟩
    exact e ▸ (Y N).σ_mem_degenerate i x

lemma inserted_degenerate {x : Y.{v} N _⦋m⦌} {p : Fin (m+1)}
    (r : Relevant x) (h : LastDead x p) :
    inserted h ∈ (Y N).degenerate _ ↔
      ∃ i : Fin (m+1), p.succ = i.castSucc ∧ (Y N).σ i x = inserted h := by
  constructor
  · intro dg
    have nd : (Y N).δ p.succ (inserted h) ∈ (Y N).nonDegenerate _ := by
      rw [inserted_face]; exact r.1
    obtain ⟨i,he,eq⟩ := repeat_near nd dg
    rw [inserted_face] at eq
    rcases he with he|he
    · exact ⟨i,he,eq⟩
    obtain rfl := Fin.succ_injective _ he
    have e := repeat_score x p
    rw [eq] at e
    exact ((inserted_score h).ne e.symm).elim
  · rintro ⟨i,_,e⟩
    exact e ▸ (Y N).σ_mem_degenerate i x
open ComposableArrows

/- A face and a specified adjacent edge determine the missing vertex.
   Cancellation determines the remaining incident arrow. -/
abbrev seg (x : Y.{v} N _⦋m⦌) {i j : Fin (m+1)} (h : i ≤ j) :=
  mk₁ (x.2.1.map (homOfLE h))

section
variable {C : Type v} [Category.{0} C] {a b c a' b' c' : C}
lemma cancel_seg {f : a ⟶ b} {g : b ⟶ c} {u : a' ⟶ b'} {w : b' ⟶ c'}
    (e : mk₁ f = mk₁ u) (d : mk₁ (f ≫ g) = mk₁ (u ≫ w)) (hf : Epi f) :
    mk₁ g = mk₁ w := by
  have ea : a = a' := congrArg (fun t : ComposableArrows C 1 => t.obj 0) e
  have eb : b = b' := congrArg (fun t : ComposableArrows C 1 => t.obj 1) e
  have ec : c = c' := congrArg (fun t : ComposableArrows C 1 => t.obj 1) d
  subst a' b' c'
  have h : f = u := by simpa using mk_eq e rfl rfl
  subst u
  have k : g = w := by apply (cancel_epi f).mp; simpa using mk_eq d rfl rfl
  rw [k]

lemma cancel_end {f : a ⟶ b} {g : b ⟶ c} {u : a' ⟶ b'} {w : b' ⟶ c'}
    (e : mk₁ g = mk₁ w) (d : mk₁ (f ≫ g) = mk₁ (u ≫ w)) (hg : Mono g) :
    mk₁ f = mk₁ u := by
  have ea : a = a' := congrArg (fun t : ComposableArrows C 1 => t.obj 0) d
  have eb : b = b' := congrArg (fun t : ComposableArrows C 1 => t.obj 0) e
  have ec : c = c' := congrArg (fun t : ComposableArrows C 1 => t.obj 1) e
  subst a' b' c'
  have h : g = w := by simpa using mk_eq e rfl rfl
  subst w
  have k : f = u := by apply (cancel_mono g).mp; simpa using mk_eq d rfl rfl
  rw [k]
end

lemma proj_epi {a b : PointedArity.{v+1}} (f : a ⟶ b)
    (h : Projection (r := a.size) (s := b.size) f) : Epi f where
  left_cancellation g w e := by
    funext j
    obtain ⟨i,hi,_⟩ := h j
    have k := congrFun (show (fun i => (f i).bind g) = (fun i => (f i).bind w) from e) i
    simpa [hi] using k

lemma seg_line (x : Y.{v} N _⦋m⦌) {i j : Fin (m+1)} (h : i ≤ j) :
    seg x h = base.map (line h).op x.2.1 := mk₁_hom (base.map (line h).op x.2.1)

lemma seg_comp (x : Y.{v} N _⦋m⦌) {i j k : Fin (m+1)} (a : i ≤ j) (b : j ≤ k) :
    seg x (a.trans b) = mk₁ (x.2.1.map (homOfLE a) ≫ x.2.1.map (homOfLE b)) := by
  exact congrArg (fun f : x.2.1.obj i ⟶ x.2.1.obj k => mk₁ f) (x.2.1.map_comp (homOfLE a) (homOfLE b))

lemma off_seg {x y : Y.{v} N _⦋m+1⦌} {j : Fin (m+2)}
    (e : (Y N).δ j x = (Y N).δ j y) {a b : Fin (m+2)} (l : a ≤ b)
    (ha : a ≠ j) (hb : b ≠ j) : seg x l = seg y l := by
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ha
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hb
  have ik := (Fin.strictMono_succAbove j).le_iff_le.mp l
  exact congrArg (fun z : Y N _⦋m⦌ => seg z ik) e

lemma agree {x y : Y.{v} N _⦋m+1⦌} {j : Fin (m+2)}
    (e : (Y N).δ j x = (Y N).δ j y)
    (t : time x j = time y j) (u : param x j = param y j)
    (s : ∀ i : Fin (m+1), seg x i.castSucc_le_succ = seg y i.castSucc_le_succ) :
    x = y := by
  refine Prod.ext ?_ (Prod.ext (chain_ext ?_ s) ?_)
  · apply stdSimplex.objEquiv.injective
    ext i : 3
    by_cases h : i = j
    · subst i; exact t
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    exact congrArg (fun z : Y N _⦋m⦌ => time z k) e
  · intro i
    cases i using Fin.lastCases with
    | cast i => exact congrArg (fun z : base.{v} _⦋1⦌ => z.obj 0) (s i)
    | last => exact congrArg (fun z : base.{v} _⦋1⦌ => z.obj 1) (s (Fin.last _))
  · apply stdSimplex.objEquiv.injective
    ext i : 3
    by_cases h : i = j
    · subst i; exact u
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    exact congrArg (fun z : Y N _⦋m⦌ => param z k) e

variable {x y : Y.{v} N _⦋m+1⦌} {p : Fin (m+1)}

lemma agree_right (e : (Y N).δ p.succ x = (Y N).δ p.succ y)
    (t : time x p.succ = time y p.succ) (u : param x p.succ = param y p.succ)
    (s : seg x p.castSucc_le_succ = seg y p.castSucc_le_succ)
    (h : Projection (arrow x p.castSucc_le_succ)) : x = y := by
  apply agree e t u
  intro i
  by_cases hi : i = p
  · subst i; exact s
  by_cases he : i.castSucc = p.succ
  · have aux (a b c : Fin (m+2)) (l : a < b) (r : b < c)
        (eq : seg x l.le = seg y l.le) (pr : Projection (arrow x l.le))
        (d : seg x (l.trans r).le = seg y (l.trans r).le) :
        seg x r.le = seg y r.le := by
      rw [seg_comp x l.le r.le,seg_comp y l.le r.le] at d
      exact cancel_seg eq d (proj_epi _ pr)
    have L := Fin.castSucc_lt_succ (i := p)
    have R := Fin.castSucc_lt_succ (i := i)
    have D := off_seg e (show p.castSucc ≤ i.succ by omega) L.ne (by omega)
    have st : p.castSucc < i.castSucc := by omega
    apply aux _ _ _ st R _ _ D
    · simpa [he] using s
    · exact (show ∀ b : Fin (m+2), ∀ l : p.castSucc ≤ b, b = p.succ → Projection (arrow x l) from by rintro _ _ rfl; exact h) _ st.le he
  exact off_seg e _ he (fun eq => hi (Fin.succ_injective _ eq))

lemma id_mono {a b : PointedArity.{v+1}} (f : a ⟶ b) {r : ℕ}
    (h : mk₁ f = arityEdge (some : Fin r → Option (Fin r))) : Mono f := by
  have l : a = ⟨r⟩ := congrArg (fun t : base.{v} _⦋1⦌ => t.obj 0) h
  have k : b = ⟨r⟩ := congrArg (fun t : base.{v} _⦋1⦌ => t.obj 1) h
  subst a b
  have e : f = 𝟙 _ := by
    change mk₁ f = mk₁ (𝟙 (⟨r⟩ : PointedArity.{v+1})) at h
    simpa using mk_eq h rfl rfl
  rw [e]; infer_instance

lemma agree_left (e : (Y N).δ p.castSucc x = (Y N).δ p.castSucc y)
    (t : time x p.castSucc = time y p.castSucc) (u : param x p.castSucc = param y p.castSucc)
    (s : seg x p.castSucc_le_succ = seg y p.castSucc_le_succ)
    {r : ℕ} (h : seg x p.castSucc_le_succ = arityEdge (some : Fin r → Option (Fin r))) :
    x = y := by
  apply agree e t u
  intro i
  by_cases hi : i = p
  · subst i; exact s
  by_cases he : i.succ = p.castSucc
  · have aux (a b c : Fin (m+2)) (l : a < b) (k : b < c)
        (eq : seg x k.le = seg y k.le)
        (pr : seg x k.le = arityEdge (some : Fin r → Option (Fin r)))
        (d : seg x (l.trans k).le = seg y (l.trans k).le) :
        seg x l.le = seg y l.le := by
      rw [seg_comp x l.le k.le,seg_comp y l.le k.le] at d
      exact cancel_end eq d (id_mono _ pr)
    have L : i.castSucc < i.succ := Fin.castSucc_lt_succ
    have R : i.succ < p.succ := by rw [he]; exact Fin.castSucc_lt_succ
    have D := off_seg e (show i.castSucc ≤ p.succ by omega) (by omega) (by omega)
    apply aux _ _ _ L R _ _ D
    · simpa [he] using s
    · simpa [he] using h
  exact off_seg e _ (fun eq => hi (Fin.castSucc_injective _ eq)) he

lemma repeat_seg (z : Y.{v} N _⦋m⦌) (i : Fin (m+1)) :
    seg ((Y N).σ i z) i.castSucc_le_succ =
      arityEdge (some : Fin (ar z i) → Option (Fin (ar z i))) := by
  have aux (a b : Fin (m+1)) (h : a ≤ b) (ea : a = i) (eb : b = i) :
      seg z h = arityEdge (some : Fin (ar z i) → Option (Fin (ar z i))) := by
    subst a b
    exact congrArg (fun f : z.2.1.obj i ⟶ z.2.1.obj i => mk₁ f) (z.2.1.map_id i)
  exact aux _ _ ((SimplexCategory.σ i).toOrderHom.monotone i.castSucc_le_succ)
    (Fin.predAbove_castSucc_self _) (Fin.predAbove_succ_self _)

lemma repeat_param (z : Y.{v} N _⦋m⦌) (i : Fin (m+1)) :
    param ((Y N).σ i z) i.castSucc = param ((Y N).σ i z) i.succ := by
  change param z (i.predAbove i.castSucc) = param z (i.predAbove i.succ)
  rw [Fin.predAbove_castSucc_self,Fin.predAbove_succ_self]

def Idle (z : Y.{v} N _⦋m⦌) {a b : Fin (m+1)} (l : a ≤ b) : Prop :=
  time z a = time z b ∧ param z a = param z b ∧
    ∃ r : ℕ, seg z l = arityEdge (some : Fin r → Option (Fin r))

lemma idle_repeat (z : Y.{v} N _⦋m⦌) (i : Fin (m+1)) :
    Idle ((Y N).σ i z) i.castSucc_le_succ :=
  ⟨repeat_time z i,repeat_param z i,_,repeat_seg z i⟩

lemma no_idle (nd : x ∈ (Y N).nonDegenerate _) (i : Fin (m+1)) :
    ¬ Idle x i.castSucc_le_succ := by
  rintro ⟨t,u,r,s⟩
  let z := (Y N).δ i.castSucc x
  have e : (Y N).δ i.castSucc x = (Y N).δ i.castSucc ((Y N).σ i z) :=
    (δ_comp_σ_self_apply i z).symm
  have a := congrArg (fun w : Y N _⦋m⦌ => time w i) e
  have b := congrArg (fun w : Y N _⦋m⦌ => param w i) e
  change time x (i.castSucc.succAbove i) = time ((Y N).σ i z) (i.castSucc.succAbove i) at a
  change param x (i.castSucc.succAbove i) = param ((Y N).σ i z) (i.castSucc.succAbove i) at b
  rw [Fin.succAbove_castSucc_self] at a b
  have ar_eq : ar z i = r := by
    change ar x (i.castSucc.succAbove i) = r
    rw [Fin.succAbove_castSucc_self]
    exact congrArg (fun t : base.{v} _⦋1⦌ => (t.obj 1).size) s
  have d := agree_left e (t.trans (a.trans (repeat_time z i).symm))
    (u.trans (b.trans (repeat_param z i).symm))
    (by rw [s,repeat_seg,ar_eq]) s
  exact nd (d.symm ▸ (Y N).σ_mem_degenerate i z)

lemma no_idle_adj (nd : x ∈ (Y N).nonDegenerate _) {a b : Fin (m+2)}
    (l : a ≤ b) (e : a.val + 1 = b.val) : ¬ Idle x l := by
  obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last (show a ≠ Fin.last _ by intro h; rw [h,Fin.val_last] at e; omega)
  have eq : b = i.succ := Fin.ext e.symm
  subst b
  exact no_idle nd i

lemma face_nd (nd : x ∈ (Y N).nonDegenerate _) (j : Fin (m+2))
    (cross : ∀ a b : Fin (m+2), ∀ l : a ≤ b, a.val + 1 = j.val →
      j.val + 1 = b.val → ¬ Idle x l) :
    (Y N).δ j x ∈ (Y N).nonDegenerate _ := by
  cases m with
  | zero => rw [nonDegenerate_zero]; trivial
  | succ m =>
    intro d
    rw [degenerate_eq_iUnion_range_σ,Set.mem_iUnion] at d
    obtain ⟨i,z,e⟩ := d
    have hi := idle_repeat z i
    rw [e] at hi
    have l := (Fin.strictMono_succAbove j).monotone i.castSucc_le_succ
    change Idle x l at hi
    by_cases a : (j.succAbove i.castSucc).val + 1 = (j.succAbove i.succ).val
    · exact no_idle_adj nd l a hi
    apply cross _ _ l _ _ hi <;> clear hi l <;> unfold Fin.succAbove at a ⊢ <;> split_ifs at a ⊢ <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> try omega
    all_goals exact (a trivial).elim

lemma face_relevant (r : Relevant x) {j k : Fin (m+2)} (ne : k ≠ j)
    (t : time x j = time x k ∨ time x j = 0) (u : param x j = param x k)
    (cross : ∀ a b : Fin (m+2), ∀ l : a ≤ b, a.val + 1 = j.val →
      j.val + 1 = b.val → ¬ Idle x l) : Relevant ((Y N).δ j x) := by
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ne
  have lift (w : Fin 3) (nw : w ≠ 0) (h : w ∈ Set.range (time x)) :
      w ∈ Set.range (time ((Y N).δ j x)) := by
    obtain ⟨a,rfl⟩ := h
    by_cases ha : a = j
    · subst a; exact ⟨i,(t.resolve_right nw).symm⟩
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq ha
    exact ⟨b,rfl⟩
  refine ⟨face_nd r.1 j cross,lift 1 (by decide) r.2.1,lift 2 (by decide) r.2.2.1,?_⟩
  intro w
  obtain ⟨a,rfl⟩ := r.2.2.2 w
  by_cases ha : a = j
  · subst a; exact ⟨i,u.symm⟩
  obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq ha
  exact ⟨b,rfl⟩

lemma dead_face (z : Y.{v} N _⦋m+1⦌) {j : Fin (m+2)} (ne : j ≠ Fin.last _)
    (i : Fin (m+1)) : Dead ((Y N).δ j z) i ↔ Dead z (j.succAbove i) := by
  have aux (a b : Fin (m+2)) (l : a ≤ b) (e : b = Fin.last _) :
      (¬ Total (arrow z l)) ↔ Dead z a := by subst b; rfl
  exact aux _ _ ((Fin.strictMono_succAbove j).monotone (Fin.le_last i))
    (Fin.succAbove_ne_last_last ne)

lemma end_face (z : Y.{v} N _⦋m+1⦌) {j : Fin (m+2)} (ne : j ≠ Fin.last _) :
    ar ((Y N).δ j z) (Fin.last _) = ar z (Fin.last _) :=
  congrArg (ar z) (Fin.succAbove_ne_last_last ne)

lemma idle_total {z : Y.{v} N _⦋m⦌} {a b : Fin (m+1)} {l : a ≤ b}
    (h : Idle z l) : Total (arrow z l) := by
  obtain ⟨_,_,r,e⟩ := h
  have aux (w : base.{v} _⦋1⦌) (eq : w = arityEdge (some : Fin r → Option (Fin r))) :
      Total (r := (w.obj 0).size) (s := (w.obj 1).size)
        (w.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) := by
    subst w; exact fun i => ⟨i,rfl⟩
  exact aux _ e

def EdgeData (z : Y.{v} N _⦋m⦌) {a b : Fin (m+1)} (l : a ≤ b)
    (s t : Fin 3) (f : base.{v} _⦋1⦌) :=
  time z a = s ∧ time z b = t ∧ param z a = param z b ∧ seg z l = f

lemma data_map (z : Y.{v} N _⦋m⦌) (g : ⦋n⦌ ⟶ ⦋m⦌)
    {a b : Fin (n+1)} (l : a ≤ b) {c d : Fin (m+1)} (k : c ≤ d)
    (e : g.toOrderHom a = c) (h : g.toOrderHom b = d)
    {s t : Fin 3} {f : base.{v} _⦋1⦌} :
    EdgeData ((Y N).map g.op z) l s t f ↔ EdgeData z k s t f := by
  subst c d; rfl

abbrev cutMap (z : Y.{v} N _⦋m⦌) (a : Fin (m+1)) : base.{v} _⦋1⦌ :=
  arityEdge (project (survivors z a))
abbrev idMap (r : ℕ) : base.{v} _⦋1⦌ :=
  arityEdge (some : Fin r → Option (Fin r))

lemma cut_face (z : Y.{v} N _⦋m+1⦌) {j : Fin (m+2)} (ne : j ≠ Fin.last _)
    (i : Fin (m+1)) : cutMap ((Y N).δ j z) i = cutMap z (j.succAbove i) := by
  have aux (a b : Fin (m+2)) (l : a ≤ b) (e : b = Fin.last _) :
      arityEdge.{v} (project (live (arrow z l))) = cutMap z a := by subst b; rfl
  exact aux _ _ ((Fin.strictMono_succAbove j).monotone (Fin.le_last i))
    (Fin.succAbove_ne_last_last ne)

lemma inserted_data {z : Y.{v} N _⦋m⦌} (h : LastDead z p) :
    EdgeData (inserted h) p.castSucc_le_succ (time z p) (time z p) (cutMap z p) := by
  obtain ⟨_,t,u,e⟩ := (insert_live h).choose_spec
  have a := congrArg (fun w : Y N _⦋m⦌ => time w p) (inserted_face h)
  change time (inserted h) (p.succ.succAbove p) = time z p at a
  rw [Fin.succAbove_succ_self] at a
  exact ⟨a,t.symm.trans a,u,(seg_line _ _).trans e⟩

lemma duplicate_data {z : Y.{v} N _⦋m⦌} (h : FirstOne z p) :
    EdgeData (duplicate h) p.castSucc_le_succ 0 1 (idMap (ar z p)) :=
  ⟨duplicate_zero h,duplicate_one h,duplicate_param h,(seg_line _ _).trans (duplicate_line h)⟩

lemma insertion_unique {z : Y.{v} N _⦋m⦌} (h : LastDead z p)
    (e : (Y N).δ p.succ x = z)
    (a : EdgeData x p.castSucc_le_succ (time z p) (time z p) (cutMap z p)) :
    inserted h = x := by
  have b := inserted_data h
  have d := (inserted_face h).trans e.symm
  have u := congrArg (fun w : Y N _⦋m⦌ => param w p) d
  change param (inserted h) (p.succ.succAbove p) = param x (p.succ.succAbove p) at u
  rw [Fin.succAbove_succ_self] at u
  exact agree_right d (b.2.1.trans a.2.1.symm)
    (b.2.2.1.symm.trans (u.trans a.2.2.1)) (b.2.2.2.trans a.2.2.2.symm)
    (inserted_free h).2.2

lemma duplication_unique {z : Y.{v} N _⦋m⦌} (h : FirstOne z p)
    (e : (Y N).δ p.castSucc x = z)
    (a : EdgeData x p.castSucc_le_succ 0 1 (idMap (ar z p))) :
    duplicate h = x := by
  have b := duplicate_data h
  have d := (duplicate_face h).trans e.symm
  have u := congrArg (fun w : Y N _⦋m⦌ => param w p) d
  change param (duplicate h) (p.castSucc.succAbove p) = param x (p.castSucc.succAbove p) at u
  rw [Fin.succAbove_castSucc_self] at u
  exact agree_left d (b.1.trans a.1.symm)
    (b.2.2.1.trans (u.trans a.2.2.1.symm)) (b.2.2.2.trans a.2.2.2.symm)
    b.2.2.2

/-- The geometric mark records the projected live inputs at the last dead vertex
 or the identity edge crossing from time zero to the first time one. -/
def Sign (z : Y.{v} N _⦋m⦌) {a b : Fin (m+1)} (l : a ≤ b) :=
  ar z (Fin.last _) = 1 ∧
  ((LastDead z a ∧ EdgeData z l (time z a) (time z a) (cutMap z a)) ∨
    ((∀ i, ¬ Dead z i) ∧ FirstOne z b ∧ EdgeData z l 0 1 (idMap (ar z b))))

lemma right_repeat_data (z : Y.{v} N _⦋m⦌) {a b : Fin (m+1)}
    (l : a ≤ b) (e : a.succ = b.castSucc) (s t : Fin 3) (f : base.{v} _⦋1⦌) :
    EdgeData ((Y N).σ b z) a.castSucc_le_succ s t f ↔ EdgeData z l s t f :=
  data_map z (SimplexCategory.σ b) _ l (Fin.predAbove_castSucc_of_le _ _ l)
    (by change b.predAbove a.succ = b; rw [e,Fin.predAbove_castSucc_self])

lemma left_repeat_data (z : Y.{v} N _⦋m⦌) {a b : Fin (m+1)}
    (l : a ≤ b) (e : b.castSucc = a.succ) (s t : Fin 3) (f : base.{v} _⦋1⦌) :
    EdgeData ((Y N).σ a z) b.castSucc_le_succ s t f ↔ EdgeData z l s t f :=
  data_map z (SimplexCategory.σ a) _ l
    (by change a.predAbove b.castSucc = a; rw [e,Fin.predAbove_succ_self])
    (Fin.predAbove_succ_of_le _ _ l)

lemma sign_mark {z : Y.{v} N _⦋m⦌} {a b : Fin (m+1)} {l : a ≤ b}
    (e : a.val + 1 = b.val) (h : Sign z l) : Marked z := by
  have eq : a.succ = b.castSucc := Fin.ext e
  refine ⟨h.1,?_⟩
  rcases h.2 with ⟨d,w⟩|⟨all,o,w⟩
  · refine .inl ⟨a,d,?_⟩
    have face : (Y N).δ a.succ ((Y N).σ b z) = z := by
      rw [eq]; exact δ_comp_σ_self_apply _ _
    rw [insertion_unique d face ((right_repeat_data z l eq _ _ _).mpr w)]
    exact (Y N).σ_mem_degenerate _ _
  · refine .inr ⟨all,b,o,?_⟩
    have face : (Y N).δ b.castSucc ((Y N).σ a z) = z := by
      rw [← eq]; exact δ_comp_σ_succ_apply _ _
    rw [duplication_unique o face ((left_repeat_data z l eq.symm _ _ _).mpr w)]
    exact (Y N).σ_mem_degenerate _ _

lemma mark_sign {z : Y.{v} N _⦋m⦌} (r : Relevant z) (h : Marked z) :
    ∃ a b : Fin (m+1), ∃ l : a ≤ b, a.val + 1 = b.val ∧ Sign z l := by
  rcases h with ⟨one,⟨a,d,dg⟩|⟨all,b,o,dg⟩⟩
  · obtain ⟨b,e,k⟩ := (inserted_degenerate r d).mp dg
    have v : a.val + 1 = b.val := congrArg Fin.val e
    have l : a ≤ b := Fin.le_def.mpr (by omega)
    refine ⟨a,b,l,v,one,.inl ⟨d,(right_repeat_data z l e _ _ _).mp ?_⟩⟩
    rw [k]; exact inserted_data d
  · obtain ⟨a,e,k⟩ := (duplicate_degenerate r o).mp dg
    have v : a.val + 1 = b.val := congrArg Fin.val e.symm
    have l : a ≤ b := Fin.le_def.mpr (by omega)
    refine ⟨a,b,l,v,one,.inr ⟨all,o,(left_repeat_data z l e _ _ _).mp ?_⟩⟩
    rw [k]; exact duplicate_data o

lemma sign_face {a b : Fin (m+2)} {l : a ≤ b} (adj : a.val + 1 = b.val)
    (s : Sign x l) {j : Fin (m+2)} (ne : j ≠ Fin.last _) (u : j ≠ a) (w : j ≠ b) :
    Marked ((Y N).δ j x) := by
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq u.symm
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq w.symm
  have sm := Fin.strictMono_succAbove j
  have ik := sm.le_iff_le.mp l
  have v : i.val + 1 = k.val := by
    have lt : i < k := sm.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
    unfold Fin.succAbove at adj
    split_ifs at adj <;> simp only [Fin.val_castSucc,Fin.val_succ,Fin.lt_def] at * <;> omega
  refine sign_mark (l := ik) v ⟨(end_face x ne).trans s.1,?_⟩
  rcases s.2 with ⟨d,h⟩|⟨all,o,h⟩
  · refine .inl ⟨⟨(dead_face x ne i).mpr d.dead,fun r hr =>
      fun dr => d.after _ (sm hr) ((dead_face x ne r).mp dr)⟩,?_⟩
    rw [cut_face x ne]
    exact h
  · exact .inr ⟨fun r dr => all _ ((dead_face x ne r).mp dr),
      ⟨o.atOne,fun r hr => o.before _ (sm hr)⟩,h⟩

lemma cut_total {a b c : PointedArity.{v+1}} (f : a ⟶ b) (g : b ⟶ c)
    (S : Finset (Fin a.size)) (h : mk₁ f = arityEdge (project S))
    (e : S = live (r := a.size) (s := c.size) (f ≫ g)) :
    Total (r := b.size) (s := c.size) g := by
  have eb : b = ⟨S.card⟩ := congrArg (fun t : base.{v} _⦋1⦌ => t.obj 1) h
  subst b
  have hf : f = (show a ⟶ (⟨S.card⟩ : PointedArity.{v+1}) from project S) := by
    simpa using mk_eq (g := (show a ⟶ (⟨S.card⟩ : PointedArity.{v+1}) from project S)) h rfl rfl
  subst f
  intro j
  let i := S.orderIsoOfFin rfl j
  have hi := i.property
  have hh := (live_iff (r := a.size) (s := c.size)
    (fun u => (project S u).bind g) i.val).mp (e ▸ hi)
  rw [(project_spec S i.val j).mpr rfl] at hh
  change g j ≠ none at hh
  exact Option.ne_none_iff_exists'.mp hh

lemma alive_cut (e : seg x p.castSucc_le_succ = cutMap x p.castSucc) :
    ¬ Dead x p.succ := by
  apply not_not.mpr
  apply cut_total (x.2.1.map (homOfLE p.castSucc_le_succ))
    (x.2.1.map (homOfLE (Fin.le_last p.succ))) _ e
  exact congrArg (fun f : Fin (ar x p.castSucc) → Option (Fin (ar x (Fin.last _))) =>
    live f) (x.2.1.map_comp (homOfLE p.castSucc_le_succ) (homOfLE (Fin.le_last p.succ)))

lemma proj_one {a b : PointedArity.{v+1}} (f : a ⟶ b) (one : b.size = 1)
    (h : Projection (r := a.size) (s := b.size) f) :
    (∃ i : Fin a.size, mk₁ f = arityEdge (r := a.size) (l := 1) (inert.{v+1} _ i)) ∧
    mk₁ f = arityEdge (project (live (r := a.size) (s := b.size) f)) ∧
    (Total (r := a.size) (s := b.size) f ↔ a.size = 1) := by
  obtain ⟨n⟩ := b
  change n = 1 at one
  subst n
  obtain ⟨i,hi,ui⟩ := h 0
  have hl : live (r := a.size) (s := 1) f = {i} := by
    ext j
    rw [live_iff,Finset.mem_singleton]
    constructor
    · intro hj
      obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp hj
      exact ui _ (hk.trans (congrArg some (Subsingleton.elim k 0)))
    · rintro rfl; simp [hi]
  have out (j : Fin a.size) (ne : j ≠ i) : f j = none := by
    by_contra he
    have mem := (live_iff (r := a.size) (s := 1) f j).mpr he
    rw [hl,Finset.mem_singleton] at mem
    exact ne mem
  constructor
  · refine ⟨i,?_⟩
    have eq : (f : Fin a.size → Option (Fin 1)) = inert.{v+1} _ i := by
      funext j
      by_cases e : j = i
      · subst j; simp [hi,inert]
      · simp [out j e,inert,e]
    exact congrArg (fun g : a ⟶ (⟨1⟩ : PointedArity.{v+1}) => mk₁ g) eq
  constructor
  · rw [hl]
    have aux (S : Finset (Fin a.size)) (hs : S = {i}) (k : ℕ) (e : S.card = k)
        (g : Fin a.size → Option (Fin k)) (hg : HEq (project S) g) :
        mk₁ f = arityEdge g := by
      have hk : k = 1 := by rw [← e,hs,Finset.card_singleton]
      subst hk
      have ht (j) : g j ≠ none ↔ j ∈ S := by
        have general (n : ℕ) (v : Fin a.size → Option (Fin n))
            (en : S.card = n) (ev : HEq (project S) v) :
            v j ≠ none ↔ j ∈ S := by
          subst n; cases ev; simp [project]
        exact general _ g e hg
      have eq : (f : Fin a.size → Option (Fin 1)) = g := by
        funext j
        specialize ht j
        rw [hs,Finset.mem_singleton] at ht
        by_cases hji : j = i
        · obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp (ht.mpr hji)
          subst j; rw [hi,hk,Subsingleton.elim k 0]
        · rw [out j hji,not_not.mp (mt ht.mp hji)]
      exact congrArg (fun u : a ⟶ (⟨1⟩ : PointedArity.{v+1}) => mk₁ u) eq
    exact aux _ rfl _ rfl _ HEq.rfl
  · constructor
    · intro t
      have eq : (Finset.univ : Finset (Fin a.size)) = {i} := by
        rw [← hl]
        ext j
        obtain ⟨k,hk⟩ := t j
        simp [live_iff,hk]
      simpa using congrArg Finset.card eq
    · intro ha j
      have e : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
      exact ⟨0,e.symm ▸ hi⟩

lemma last_not_free (r : Relevant x) (one : ar x (Fin.last _) = 1)
    (alive : ¬ Dead x (Fin.last m).castSucc) :
    ¬ Free x (Fin.le_last (Fin.last m).castSucc) := by
  rintro ⟨t,u,h⟩
  have a := (proj_one (x.2.1.map (homOfLE (Fin.le_last (Fin.last m).castSucc))) one h).2.2.mp
    (not_not.mp alive)
  have c := collapse_line one alive
  change ar x (Fin.last m).castSucc = 1 at a
  rw [a] at c
  apply no_idle r.1 (Fin.last _)
  refine ⟨(t.mpr (last_time r)).trans (last_time r).symm,u,1,?_⟩
  have e : collapse 1 = (some : Fin 1 → Option (Fin 1)) :=
    funext fun i => congrArg some (Subsingleton.elim 0 i)
  rw [e] at c
  exact (seg_line _ _).trans c

lemma inserted_sign {z : Y.{v} N _⦋m⦌} (h : LastDead z p)
    (one : ar z (Fin.last _) = 1) : Sign (inserted h) p.castSucc_le_succ := by
  let w := inserted h
  have ne : p.succ ≠ Fin.last _ := (Fin.succ_lt_succ_iff.mpr h.lt).ne
  have df (i) : Dead z i ↔ Dead w (p.succ.succAbove i) := by
    have k := dead_face w ne i
    rw [show (Y N).δ p.succ w = z from inserted_face h] at k; exact k
  have e : cutMap z p = cutMap w p.castSucc := by
    have a := cut_face w ne p
    rw [show (Y N).δ p.succ w = z from inserted_face h,Fin.succAbove_succ_self] at a
    exact a
  have b := inserted_data h
  have s : seg w p.castSucc_le_succ = cutMap w p.castSucc := b.2.2.2.trans e
  refine ⟨?_,.inl ⟨⟨?_,?_⟩,rfl,b.2.1.trans b.1.symm,b.2.2.1,s⟩⟩
  · rw [← end_face _ ne,inserted_face]; exact one
  · simpa only [Fin.succAbove_succ_self] using (df p).mp h.dead
  · intro i hi
    by_cases eq : i = p.succ
    · subst i; exact alive_cut s
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
    have lt : p < k := (Fin.strictMono_succAbove p.succ).lt_iff_lt.mp
      (by rw [Fin.succAbove_succ_self]; exact hi)
    exact mt (df k).mpr (h.after k lt)

lemma duplicate_sign {z : Y.{v} N _⦋m⦌} (h : FirstOne z p)
    (one : ar z (Fin.last _) = 1) (all : ∀ i, ¬ Dead z i) :
    Sign (duplicate h) p.castSucc_le_succ := by
  have ne := (Fin.castSucc_lt_last p).ne
  have a (i) : ¬ Dead (duplicate h) (p.castSucc.succAbove i) := by
    rw [← dead_face _ ne,duplicate_face]; exact all _
  have b := duplicate_data h
  have e : ar (duplicate h) p.succ = ar z p :=
    (edge_sizes (p := p) (z := duplicate h) (duplicate_line h)).2
  refine ⟨?_,.inr ⟨?_,⟨b.2.1,?_⟩,by rw [e]; exact b⟩⟩
  · rw [← end_face _ ne,duplicate_face]; exact one
  · intro i
    by_cases eq : i = p.castSucc
    · subst i
      intro d
      have al := a p
      rw [Fin.succAbove_castSucc_self] at al
      exact dead_edge _ _ d al (free_total_of_id (duplicate_zero h) (duplicate_one h)
        (duplicate_param h) (duplicate_line h)).2
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
    exact a k
  · intro i hi
    exact le_antisymm (((time (duplicate h)).monotone
      (Fin.le_castSucc_iff.mpr hi)).trans_eq b.1) (Fin.zero_le _)

lemma output_sign {z : Y.{v} N _⦋m⦌} (r : Relevant z) (ne : ar z (Fin.last _) ≠ 1)
    {i : Fin (ar z (Fin.last _))} (h : Appended z i x) :
    Sign x (Fin.last m).castSucc_le_succ := by
  have f := appended_free r h
  have e : ar x (Fin.last m).castSucc = ar z (Fin.last _) ∧ ar x (Fin.last _) = 1 :=
    edge_sizes (p := Fin.last m) (z := x) (f := (inert.{v+1} _ i :
      Fin (ar z (Fin.last _)) → Option (Fin 1))) h.2.2.2
  have a := proj_one (x.2.1.map (homOfLE (Fin.le_last (Fin.last m).castSucc))) e.2 f.2.2
  refine ⟨e.2,.inl ⟨⟨fun t => ne (e.1.symm.trans (a.2.2.mp t)),?_⟩,
    rfl,h.2.1.trans (f.1.mpr h.2.1).symm,f.2.1,a.2.1⟩⟩
  intro j hj
  have eq := le_antisymm (Fin.le_last j) (Fin.castSucc_lt_iff_succ_le.mp hj)
  rw [eq]; exact alive_last _

lemma Chosen.mark {C : Block.{v} N} (h : Chosen C) (i : Fin C.k) : Marked (C.z i) := by
  cases h with
  | output z r ne => exact sign_mark rfl (output_sign r ne (existsAppended z r i).choose_spec)
  | dead _ one d _ => exact sign_mark rfl (inserted_sign d one)
  | active _ o one all _ => exact sign_mark rfl (duplicate_sign o one all)

/- A face retaining the edge and the final vertex stays marked. For the
   other faces compare cost, final arity, or the exchanged vertex scores. -/
lemma sign_rank (r : Relevant x) (s : Sign x p.castSucc_le_succ)
    (j k : Fin (m+2)) (jk : j ≠ k)
    (e : cost x = cost ((Y N).δ k x)) (un : ¬ Marked ((Y N).δ j x))
    (cases' : (k = p.castSucc ∧ score x p.castSucc < score x p.succ ∧
        p.succ ≠ Fin.last _) ∨
      (k = p.succ ∧ score x p.succ < score x p.castSucc ∧ p.succ ≠ Fin.last _) ∨
      (k = Fin.last _ ∧ p.succ = Fin.last _ ∧ ar ((Y N).δ k x) (Fin.last _) ≠ 1)) :
    (grading N).rank ((Y N).δ j x) < (grading N).rank ((Y N).δ k x) := by
  by_cases jl : j = Fin.last _
  · subst j
    have ns : p.succ ≠ Fin.last _ := by
      rcases cases' with h|h|h
      · exact h.2.2
      · exact h.2.2
      · exact (jk h.1.symm).elim
    apply rank_last _ _ e (last_not_free r s.1 ?_)
    rcases s.2 with ⟨d,_⟩|⟨all,_⟩
    · exact d.after _ (Fin.castSucc_lt_castSucc_iff.mpr
        (Fin.succ_lt_succ_iff.mp (Fin.lt_last_iff_ne_last.mpr ns)))
    · exact all _
  have hj := (end_face x jl).trans s.1
  rcases cases' with ⟨rfl,lt,_⟩|⟨rfl,lt,ns⟩|⟨_,_,ne⟩
  · by_cases h : j = p.succ
    · subst j
      exact rank_exchange _ _ _ e hj ((end_face _ (Fin.castSucc_lt_last _).ne).trans s.1) lt
    exact (un (sign_face rfl s jl jk h)).elim
  · by_cases h : j = p.castSucc
    · subst j; exact rank_exchange _ _ _ e hj ((end_face _ ns).trans s.1) lt
    exact (un (sign_face rfl s jl h jk)).elim
  · exact rank_output _ _ _ e hj ne

lemma Chosen.rank {C : Block.{v} N} (h : Chosen C) (i : Fin C.k) (j : Fin (C.d+2))
    (ne : j ≠ C.j) (un : ¬ Marked ((Y N).δ j (C.z i))) :
    (grading N).rank ((Y N).δ j (C.z i)) < (grading N).rank C.y := by
  have e := (h.same i).trans (congrArg cost (C.face i)).symm
  have r := C.high i
  rw [← C.face i]
  cases h with
  | output z rz nz =>
    apply sign_rank r (output_sign rz nz (existsAppended z rz i).choose_spec) j _ ne e un
    exact .inr (.inr ⟨rfl,rfl,by rw [Block.face]; exact nz⟩)
  | dead _ one d _ =>
    exact sign_rank r (inserted_sign d one) j _ ne e un
      (.inr (.inl ⟨rfl,inserted_score d,(Fin.succ_lt_succ_iff.mpr d.lt).ne⟩))
  | active rz o one all _ =>
    apply sign_rank r (duplicate_sign o one all) j _ ne e un
    refine .inl ⟨rfl,duplicate_score o,?_⟩
    intro eq
    have t := duplicate_one o
    exact (by decide : (2 : Fin 3) ≠ 1) ((last_time r).symm.trans
      ((congrArg (time (duplicate o)) eq).symm.trans t))

def Covered (z : Y.{v} N _⦋m⦌) :=
  ∃ C : Block.{v} N, Chosen C ∧ ∃ i, (⟨m,z⟩ : Cell (Y N)) = highCell C i

lemma cover_active (r : Relevant x) (one : ar x (Fin.last _) = 1)
    (all : ∀ i, ¬ Dead x i) (o : FirstOne x p.succ)
    (w : EdgeData x p.castSucc_le_succ 0 1 (idMap (ar x p.succ))) : Covered x := by
  let z := (Y N).δ p.castSucc x
  have ne := (Fin.castSucc_lt_last p).ne
  have rz : Relevant z := by
    apply face_relevant r (Ne.symm Fin.castSucc_lt_succ.ne) (.inr w.1) w.2.2.1
    intro a b l ha hb idle
    have eq : b = p.succ := Fin.ext hb.symm
    subst b
    have lt : a < p.succ := Fin.lt_def.mpr (by rw [Fin.val_castSucc] at ha; rw [Fin.val_succ]; omega)
    exact (by decide : (0 : Fin 3) ≠ 1) ((o.before a lt).symm.trans (idle.1.trans o.atOne))
  have oz : FirstOne z p := by
    constructor
    · change time x (p.castSucc.succAbove p) = 1
      rw [Fin.succAbove_castSucc_self]; exact o.atOne
    · intro i hi
      apply o.before
      exact (Fin.strictMono_succAbove p.castSucc hi).trans_eq (Fin.succAbove_castSucc_self _)
  have eq : duplicate oz = x := by
    apply duplication_unique oz rfl
    change EdgeData x _ _ _ (idMap (ar x (p.castSucc.succAbove p)))
    rw [Fin.succAbove_castSucc_self]; exact w
  have az (i) : ¬ Dead z i := mt (dead_face x ne i).mp (all _)
  have nd : duplicate oz ∈ (Y N).nonDegenerate _ := by rw [eq]; exact r.1
  refine ⟨_,.active rz oz ((end_face x ne).trans one) az nd,⟨0,by exact Nat.zero_lt_one⟩,?_⟩
  exact congrArg (fun u : Y N _⦋m+1⦌ => (⟨m+1,u⟩ : Cell (Y N))) eq.symm

lemma cover_output (r : Relevant x) (one : ar x (Fin.last _) = 1)
    (d : LastDead x (Fin.last m).castSucc)
    (w : EdgeData x (Fin.last m).castSucc_le_succ
      (time x (Fin.last m).castSucc) (time x (Fin.last m).castSucc)
      (cutMap x (Fin.last m).castSucc))
    (rz : Relevant ((Y N).δ (Fin.last _) x)) : Covered x := by
  let z := (Y N).δ (Fin.last _) x
  have e : ar z (Fin.last _) = ar x (Fin.last m).castSucc :=
    congrArg (ar x) (Fin.succAbove_last_apply _)
  have pr : Projection (arrow x (Fin.le_last (Fin.last m).castSucc)) :=
    projection_edge _ (projection_project _) _ w.2.2.2
  have a := proj_one (x.2.1.map (homOfLE (Fin.le_last (Fin.last m).castSucc))) one pr
  have ne : ar z (Fin.last _) ≠ 1 := fun h => d.dead (a.2.2.mpr (e.symm.trans h))
  obtain ⟨i,hi⟩ := a.1
  have edge : ∃ j : Fin (ar z (Fin.last _)), base.map (lastEdge m).op x.2.1 =
      arityEdge (r := ar z (Fin.last _)) (l := 1) (inert.{v+1} (ar z (Fin.last _)) j) := by
    rw [e]
    exact ⟨i,(seg_line x (Fin.le_last (Fin.last m).castSucc)).symm.trans hi⟩
  obtain ⟨j,hj⟩ := edge
  have ap : Appended z j x := by
    refine ⟨rfl,last_time r,?_,hj⟩
    change param x (Fin.last _) = param x ((Fin.last _).succAbove (Fin.last m))
    rw [Fin.succAbove_last_apply]; exact w.2.2.1.symm
  refine ⟨_,.output z rz ne,j,?_⟩
  exact congrArg (fun u : Y N _⦋m+1⦌ => (⟨m+1,u⟩ : Cell (Y N)))
    (appended_unique ap (existsAppended z rz j).choose_spec)

lemma cover_dead (r : Relevant x) (one : ar x (Fin.last _) = 1)
    (d : LastDead x p.castSucc)
    (w : EdgeData x p.castSucc_le_succ (time x p.castSucc)
      (time x p.castSucc) (cutMap x p.castSucc)) : Covered x := by
  let z := (Y N).δ p.succ x
  have rz : Relevant z := by
    apply face_relevant r Fin.castSucc_lt_succ.ne (.inl w.2.1) w.2.2.1.symm
    intro a b l ha hb idle
    have eq : a = p.castSucc := Fin.ext (Nat.add_right_cancel ha)
    subst a
    have lt : p.castSucc < b := Fin.lt_def.mpr (by rw [Fin.val_succ] at hb; rw [Fin.val_castSucc]; omega)
    exact dead_edge x l d.dead (d.after b lt) (idle_total idle)
  by_cases last : p = Fin.last _
  · subst p; exact cover_output r one d w rz
  have ne : p.succ ≠ Fin.last _ := (Fin.succ_lt_succ_iff.mpr (Fin.lt_last_iff_ne_last.mpr last)).ne
  have dz : LastDead z p := by
    constructor
    · apply (dead_face x ne p).mpr
      rw [Fin.succAbove_succ_self]; exact d.dead
    · intro i hi
      apply mt (dead_face x ne i).mp
      apply d.after
      exact (Fin.succAbove_succ_self p).symm.trans_lt (Fin.strictMono_succAbove p.succ hi)
  have eq : inserted dz = x := by
    apply insertion_unique dz rfl
    have c : cutMap z p = cutMap x p.castSucc := by
      unfold z; rw [cut_face x ne,Fin.succAbove_succ_self]
    have t : time z p = time x p.castSucc := congrArg (time x) (Fin.succAbove_succ_self _)
    rw [t,c]; exact w
  have nd : inserted dz ∈ (Y N).nonDegenerate _ := by rw [eq]; exact r.1
  refine ⟨_,.dead rz ((end_face x ne).trans one) dz nd,⟨0,by exact Nat.zero_lt_one⟩,?_⟩
  exact congrArg (fun u : Y N _⦋m+1⦌ => (⟨m+1,u⟩ : Cell (Y N))) eq.symm

lemma cover_marked (z : Y.{v} N _⦋m⦌) (r : Relevant z) (h : Marked z) :
    Covered z := by
  obtain ⟨a,b,l,v,one,w⟩ := mark_sign r h
  cases m with
  | zero => exact (by omega : False).elim
  | succ m =>
    obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last
      (show a ≠ Fin.last _ by intro e; rw [e,Fin.val_last] at v; omega)
    have e : b = i.succ := Fin.ext v.symm
    subst b
    rcases w with ⟨d,k⟩|⟨all,o,k⟩
    · exact cover_dead r one d k
    · exact cover_active r one all o k

theorem pending (N : ℕ) : Pending.{v} N :=
  ⟨fun z r h => cover_marked z r h,fun _ h i => h.mark i,
    fun _ h i j ne _ un => h.rank i j ne un⟩

end Strings
end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing.Filtration

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing
/-- Extend a section over the fixed region by attaching the ordered blocks. -/
theorem filtration_conditional : Expected.filtration.{v} :=
  Filtration.Strings.ofMarks Filtration.Strings.pending
end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing

theorem _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Filling».«Gluing».«filtration» : _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Filling».«Gluing».«Expected».«filtration» :=
  @_root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Filling».«Gluing».«filtration_conditional»
