import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalSmall
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLerayLocal

noncomputable section
open CategoryTheory P202.Cellular P202Specs.CupProduct P202Specs.AlexanderWhitney
open JointTopology.BLerayLocal JointTopology.Bundles
namespace JointTopology.LerayHirsch
universe u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
variable {R : Type u} [CommRing R] {X Y F U W : TopCat.{w}} {t : ℕ}
  (c : NaturalCohomologyRing.{u,w} R)

def Formula (f : W ⟶ U) (d : Fin t → ℕ) (v : ∀ j, H R W (d j)) : Prop :=
  ∀ k : ℕ, ∃ e : Src R U d k ≃ₗ[R] H R W k,
    ∀ (p : ℕ) (j : Fin t) (h : p + d j = k) (a : H R U p),
      e (DirectSum.lof R _ (Coeff R U d k) ⟨(p,j), h⟩ a) =
        h ▸ (c.ring W).product p (d j) (hPullback R f p a) (v j)

lemma compH (f : X ⟶ Y) (g : Y ⟶ W) (p : ℕ) (a : H R W p) :
    hPullback R f p (hPullback R g p a) = hPullback R (f ≫ g) p a := by
  simp only [hPullback,op_comp,Functor.map_comp]
  rfl

lemma naturalProduct (f : X ⟶ Y) (p q : ℕ) (a : H R Y p) (b : H R Y q) :
    hPullback R f (p+q) ((c.ring Y).product p q a b) =
    (c.ring X).product p q (hPullback R f p a) (hPullback R f q b) := by
  letI := (c.ring X).gradedRing
  letI := (c.ring Y).gradedRing
  apply DirectSum.of_injective (β := H R X) (p+q)
  rw [← c.pullback_homogeneous, ← (c.ring Y).product_eq, ← DirectSum.of_mul_of,
    map_mul,c.pullback_homogeneous,c.pullback_homogeneous,DirectSum.of_mul_of,
    (c.ring X).product_eq]

def starEquiv (i : X ≅ Y) : HStar R Y ≃ₗ[R] HStar R X := by
  letI := (c.ring X).gradedRing
  letI := (c.ring X).algebra
  letI := (c.ring Y).gradedRing
  letI := (c.ring Y).algebra
  exact {
    (c.pullback i.hom).toLinearMap with
    invFun := c.pullback i.inv
    left_inv := fun a => by
      change c.pullback i.inv (c.pullback i.hom a) = a
      rw [pullComp,i.inv_hom_id,pullId]
    right_inv := fun a => by
      change c.pullback i.hom (c.pullback i.inv a) = a
      rw [pullComp,i.hom_inv_id,pullId] }

lemma formulaOfProduct [CWStructure F] [Finite (Σ n, Cell F n)]
    (hf : Module.Free R (HStar R F)) (hn : Module.Finite R (HStar R F))
    (f : W ⟶ U) (d : Fin t → ℕ) (v : ∀ j, H R W (d j))
    (i : productSpace U F ≅ W) (hi : i.hom ≫ f = firstProjection U F)
    (hb : ∀ x : U, ∃ b : Module.Basis (Fin t) R (HStar R F), ∀ j,
      b j = DirectSum.of (H R F) (d j)
        (hPullback R (fiber U F x ≫ i.hom) (d j) (v j))) :
    Formula c f d v := by
  intro k
  obtain ⟨e,he⟩ := localIso R U F hf hn c t d
    (fun j => hPullback R i.hom (d j) (v j)) (by
      intro x
      obtain ⟨b,hb'⟩ := hb x
      exact ⟨b,fun j => by rw [compH,hb']⟩) k
  let E := ((P202Specs.CohomologyPairs.ordinaryCohomologyFunctor R R (k : ℤ)).mapIso
    i.op).toLinearEquiv
  refine ⟨e.trans E.symm, ?_⟩
  intro p j h a
  subst k
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_eq,he p j rfl]
  change _ = hPullback R i.hom (p+d j) _
  rw [naturalProduct,compH,hi]

variable (B : OrdinaryBundle F X Y) (C : LocalChart B.proj F)

def unpack (x : C.baseSet) (z : F) : Y := (C.trivialization.symm (x,z)).val

lemma unpack_proj (x : C.baseSet) (z : F) : B.proj (unpack B C x z) = x.val := by
  rw [unpack, ← C.over_base, C.trivialization.apply_symm_apply]

def pack (y : Y) (hy : B.proj y ∈ C.baseSet) : F :=
  (C.trivialization ⟨y,hy⟩).2

lemma pack_unpack (x : C.baseSet) (z : F) (h : B.proj (unpack B C x z) ∈ C.baseSet) :
    pack B C (unpack B C x z) h = z :=
  congrArg Prod.snd (C.trivialization.apply_symm_apply (x,z))

lemma unpack_pack (y : Y) (hy : B.proj y ∈ C.baseSet) (x : C.baseSet)
    (hx : x.val = B.proj y) : unpack B C x (pack B C y hy) = y := by
  have e : x = (C.trivialization ⟨y,hy⟩).1 := Subtype.ext (hx.trans (C.over_base ⟨y,hy⟩).symm)
  unfold unpack pack
  rw [e,Prod.mk.eta,C.trivialization.symm_apply_apply]

def fibreHomeo (x : C.baseSet) : F ≃ₜ Fibre B x.val where
  toFun z := ⟨unpack B C x z, unpack_proj B C x z⟩
  invFun y := pack B C y.val (y.property.symm ▸ x.property)
  left_inv z := pack_unpack B C x z _
  right_inv y := Subtype.ext (unpack_pack B C y.val _ x y.property.symm)
  continuous_toFun := (continuous_subtype_val.comp (C.trivialization.symm.continuous.comp
    (continuous_const.prodMk continuous_id))).subtype_mk _
  continuous_invFun := continuous_snd.comp (C.trivialization.continuous.comp
    (continuous_subtype_val.subtype_mk _))

abbrev over (S : Set X) := TopCat.of (B.proj ⁻¹' S)

def restrictProj (S : Set X) : over B S ⟶ TopCat.of S :=
  TopCat.ofHom ⟨fun y => ⟨B.proj y.val,y.property⟩,
    (B.continuous_proj.comp continuous_subtype_val).subtype_mk _⟩

def subIncl {Z : TopCat.{w}} (S : Set Z) : TopCat.of S ⟶ Z :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def chartForward (S : Set X) (h : S ⊆ C.baseSet) (p : S × F) : B.proj ⁻¹' S :=
  ⟨unpack B C ⟨p.1.val,h p.1.property⟩ p.2, by
    rw [Set.mem_preimage,unpack_proj]
    exact p.1.property⟩

def chartBack (S : Set X) (h : S ⊆ C.baseSet) (y : B.proj ⁻¹' S) : S × F :=
  (⟨B.proj y.val,y.property⟩,pack B C y.val (h y.property))

def chartHomeo (S : Set X) (h : S ⊆ C.baseSet) :
    (S × F) ≃ₜ (B.proj ⁻¹' S) where
  toFun := chartForward B C S h
  invFun := chartBack B C S h
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact unpack_proj B C ⟨p.1.val,h p.1.property⟩ p.2
    · exact pack_unpack B C ⟨p.1.val,h p.1.property⟩ p.2 _
  right_inv y := by
    apply Subtype.ext
    exact unpack_pack B C y.val (h y.property) ⟨B.proj y.val,h y.property⟩ rfl
  continuous_toFun := by
    unfold chartForward unpack
    fun_prop
  continuous_invFun := by
    unfold chartBack pack
    have := B.continuous_proj
    fun_prop

variable (d : Fin t → ℕ) (v : ∀ j, H R Y (d j))

def FibreBasis : Prop := ∀ x : X, ∃ b : Module.Basis (Fin t) R (HStar R (Fibre B x)), ∀ j,
    b j = DirectSum.of (H R (Fibre B x)) (d j) (hPullback R (inclusion B x) (d j) (v j))

lemma chartFormula [CWStructure F] [Finite (Σ n, Cell F n)]
    (hf : Module.Free R (HStar R F)) (hn : Module.Finite R (HStar R F))
    (hb : FibreBasis B d v) (S : Set X) (h : S ⊆ C.baseSet) :
    Formula c (restrictProj B S) d
      (fun j => hPullback R (subIncl (Z := Y) (B.proj ⁻¹' S)) (d j) (v j)) := by
  let i : productSpace (TopCat.of S) F ≅ over B S := TopCat.isoOfHomeo (chartHomeo B C S h)
  apply formulaOfProduct c hf hn _ _ _ i
  · apply TopCat.ext
    intro p
    apply Subtype.ext
    exact unpack_proj B C ⟨p.1.val,h p.1.property⟩ p.2
  intro x
  obtain ⟨b,hb'⟩ := hb x.val
  let e : F ≅ Fibre B x.val := TopCat.isoOfHomeo (fibreHomeo B C ⟨x.val,h x.property⟩)
  refine ⟨b.map (starEquiv c e),fun j => ?_⟩
  rw [Module.Basis.map_apply,hb']
  change c.pullback e.hom _ = _
  rw [c.pullback_homogeneous,compH,compH]
  rfl

section Descent
variable {A : Type w} {D : ℕ → Type u} [∀ n, AddCommGroup (D n)]

/-- K S consists of cochains vanishing on the simplices over S.
Compatible restrictions extend by assigning arbitrary values off the union. -/
structure Restrictions (A : Type w) (D : ℕ → Type u) [∀ n, AddCommGroup (D n)] where
  δ : ∀ n, D n →+ D (n+1)
  K : Set A → ∀ n, AddSubgroup (D n)
  mono : ∀ {S T}, S ⊆ T → ∀ n, K T n ≤ K S n
  stable : ∀ S n a, a ∈ K S n → δ n a ∈ K S (n+1)
  square : ∀ n a, δ (n+1) (δ n a) = 0
  glue : ∀ n (L : Set (Set A × D n)),
    (∀ i ∈ L, ∀ j ∈ L, i.2 - j.2 ∈ K (i.1 ∩ j.1) n) →
    ∃ a, ∀ i ∈ L, a - i.2 ∈ K i.1 n

namespace Restrictions
variable (M : Restrictions A D) (P : Set (Set A))

def ExactOn (n : ℕ) (L : Set (Set A)) : Prop :=
  ∀ z : D (n+1), (∀ S ∈ L, M.δ (n+1) z ∈ M.K S (n+2)) →
    ∃ a, ∀ S ∈ L, M.δ n a - z ∈ M.K S (n+1)

/-- A difference of primitives on overlaps is itself closed. Correct the new
primitive by a global cocycle before adjoining it to a compatible family. -/
lemma extend (n : ℕ)
    (localEx : ∀ S ∈ P, M.ExactOn n {S})
    (correct : ∀ L ⊆ P, ∀ a : D n, (∀ S ∈ L, M.δ n a ∈ M.K S (n+1)) →
      ∃ b, M.δ n b = 0 ∧ ∀ S ∈ L, b - a ∈ M.K S n)
    (down : ∀ S ∈ P, ∀ T, T ⊆ S → T ∈ P) :
    M.ExactOn n P := by
  intro z hz
  let G : Set (Set (Set A × D n)) := {L |
    (∀ i ∈ L, i.1 ∈ P ∧ M.δ n i.2 - z ∈ M.K i.1 (n+1)) ∧
    ∀ i ∈ L, ∀ j ∈ L, i.2 - j.2 ∈ M.K (i.1 ∩ j.1) n}
  obtain ⟨L,hL,hmax⟩ := zorn_subset G (by
    intro C hC chain
    refine ⟨⋃₀ C, ⟨?_,?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro i ⟨s,hs,hi⟩
      exact (hC hs).1 i hi
    · rintro i ⟨s,hs,hi⟩ j ⟨t,ht,hj⟩
      rcases chain.total hs ht with h|h
      · exact (hC ht).2 i (h hi) j hj
      · exact (hC hs).2 i hi j (h hj))
  obtain ⟨a,ha⟩ := M.glue n L hL.2
  have good (i) (hi : i ∈ L) : M.δ n a - z ∈ M.K i.1 (n+1) := by
    have e := M.stable _ _ _ (ha i hi)
    rw [map_sub] at e
    simpa using (M.K i.1 _).add_mem e (hL.1 i hi).2
  refine ⟨a,fun S hS => ?_⟩
  obtain ⟨x,hx⟩ := localEx S hS z (by simpa using hz S hS)
  have ex := hx S (Set.mem_singleton S)
  let T := (fun i : Set A × D n => S ∩ i.1) '' L
  obtain ⟨b,hb,hb'⟩ := correct T (by
    rintro _ ⟨i,hi,rfl⟩
    exact down S hS _ Set.inter_subset_left) (a-x) (by
    rintro _ ⟨i,hi,rfl⟩
    rw [map_sub]
    simpa using (M.K (S ∩ i.1) _).sub_mem
      (M.mono Set.inter_subset_right _ (good i hi))
      (M.mono Set.inter_subset_left _ ex))
  have agree (i) (hi : i ∈ L) : (x+b) - i.2 ∈ M.K (S ∩ i.1) n := by
    rw [show x+b-i.2 = (b-(a-x)) + (a-i.2) by abel]
    exact (M.K _ _).add_mem (hb' _ ⟨i,hi,rfl⟩) (M.mono Set.inter_subset_right _ (ha i hi))
  have ins : insert (S,x+b) L ∈ G := by
    constructor
    · rintro i (rfl|hi)
      · exact ⟨hS,by simpa [map_add,hb] using ex⟩
      · exact hL.1 i hi
    · rintro i (rfl|hi) j (rfl|hj)
      · simp
      · exact agree j hj
      · simpa [Set.inter_comm] using (M.K _ _).neg_mem (agree i hi)
      · exact hL.2 i hi j hj
  exact good (S,x+b) (hmax ins (Set.subset_insert _ _) (Set.mem_insert _ _))

theorem descent [Subsingleton (D 0)]
    (down : ∀ S ∈ P, ∀ T, T ⊆ S → T ∈ P)
    (localEx : ∀ n S, S ∈ P → M.ExactOn n {S}) :
    ∀ n, M.ExactOn n P := by
  intro n
  induction n generalizing P with
  | zero =>
    apply M.extend P 0 (localEx 0) _ down
    intro L _ a _
    exact ⟨0,map_zero _,fun S _ => by rw [Subsingleton.elim a 0, sub_self]; exact zero_mem _⟩
  | succ n ih =>
    apply M.extend P (n+1) (localEx _) _ down
    intro L hL a ha
    let Q : Set (Set A) := {T | ∃ S ∈ L, T ⊆ S}
    have sub : Q ⊆ P := by
      rintro T ⟨S,hS,e⟩
      exact down _ (hL hS) _ e
    obtain ⟨b,hb⟩ := ih Q (by
      rintro U ⟨S,hS,e⟩ T f
      exact ⟨S,hS,f.trans e⟩) (fun m T h => localEx m T (sub h)) a (by
        rintro T ⟨S,hS,e⟩
        exact M.mono e _ (ha S hS))
    exact ⟨M.δ n b,M.square n b,fun S hS => hb S ⟨S,hS,Set.Subset.refl _⟩⟩
end Restrictions
end Descent

open P202Specs.SingularChains BLerayKunneth
open P202.CupProduct
section Cone
variable {d}

abbrev Layer (R : Type u) [CommRing R] (X : TopCat.{w}) (r n : ℕ) :=
  ∀ p : ℕ, PLift (p+r=n) → Cochain R X p
abbrev Base (R : Type u) [CommRing R] (X : TopCat.{w}) (d : Fin t → ℕ) (n : ℕ) :=
  ∀ j, Layer R X (d j + 1) n
abbrev Cone (R : Type u) [CommRing R] (X Y : TopCat.{w}) (d : Fin t → ℕ) (n : ℕ) :=
  Base R X d n × Layer R Y 2 n

variable {r n : ℕ}
def diff : Layer R X r n →+ Layer R X r (n+1) where
  toFun a
    | 0, _ => 0
    | p+1, h => delta R X p (a p ⟨by have := h.down; omega⟩)
  map_zero' := by funext p h; cases p <;> simp
  map_add' a b := by funext p h; cases p <;> simp

lemma dd (a : Layer R X r n) : diff (diff a) = 0 := by
  funext p h
  cases p with
  | zero => rfl
  | succ p =>
    cases p with
    | zero => exact map_zero (delta R X 0)
    | succ p => exact DFunLike.congr_fun (delta_squared R X p) (a p ⟨by have := h.down; omega⟩)

lemma pullDelta (f : Y ⟶ X) (p : ℕ) (a : Cochain R X p) :
    delta R Y p (P202Specs.CupProduct.pullback R f p a) =
    P202Specs.CupProduct.pullback R f (p+1) (delta R X p a) := by
  apply LinearMap.ext
  intro x
  exact congrArg a (ConcreteCategory.congr_hom ((chainMap R R f).comm (p+1) p).symm x)

variable (f : Y ⟶ X)
local notation "pb" => P202Specs.CupProduct.pullback

def term {q : ℕ} (b : Z R Y q) (a : Layer R X (q+1) n) (k : ℕ) (h : k+1=n) :
    Cochain R Y k :=
  if e : q ≤ k then
    castCochain R (Nat.sub_add_cancel e)
      (cup R Y (k-q) q (pb R f (k-q) (a (k-q) ⟨by omega⟩)) b.val)
  else 0

lemma term_eq {q : ℕ} (b : Z R Y q) (a : Layer R X (q+1) n)
    (p k : ℕ) (h : k+1=n) (e : p+q=k) :
    term f b a k h = castCochain R e (cup R Y p q (pb R f p (a p ⟨by omega⟩)) b.val) := by
  unfold term
  rw [dite_eq_left (by omega)]
  have aux (m : ℕ) (hm : m+q=k) : castCochain R hm
      (cup R Y m q (pb R f m (a m ⟨by omega⟩)) b.val) =
      castCochain R e (cup R Y p q (pb R f p (a p ⟨by omega⟩)) b.val) := by
    have : m = p := by omega
    subst m
    rfl
  exact aux _ (Nat.sub_add_cancel (by omega))

lemma castZero {p q : ℕ} (h : p=q) : castCochain R h (0 : Cochain R Y p) = 0 := by subst q; rfl

lemma term_diff {q : ℕ} (b : Z R Y q) (a : Layer R X (q+1) n)
    (k : ℕ) (h : k+1=n) :
    term f b (diff a) (k+1) (by omega) = delta R Y k (term f b a k h) := by
  by_cases e : q ≤ k
  · obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' e
    rw [term_eq f b (diff a) (p+1) _ _ (by omega),term_eq f b a p _ _ rfl]
    change castCochain R _ (cup R Y _ q (pb R f _ (delta R X p _)) b.val) = _
    rw [← pullDelta]
    exact cup_boundary_left R Y p q _ _ b.property
  rw [show term f b a k h = 0 by simp [term,e],map_zero]
  by_cases eq : q = k+1
  · subst q
    rw [term_eq f b (diff a) 0 _ _ (by omega)]
    change castCochain R _ (cup R Y _ _ (pb R f _ 0) _) = _
    rw [map_zero,map_zero,LinearMap.zero_apply]
    exact castZero _
  simp [term,show ¬q ≤ k+1 by omega]

variable (b : ∀ j, Z R Y (d j))
def mult (a : Base R X d n) : Layer R Y 2 (n+1) :=
  fun k h => ∑ j, term f (b j) (a j) k (by have := h.down; omega)

lemma mult_add (a a' : Base R X d n) :
    mult f b (a+a') = mult f b a + mult f b a' := by
  funext k h
  have hh := h.down
  simp only [mult,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : d j ≤ k
  · obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' e
    rw [term_eq _ _ _ p _ _ rfl,term_eq _ _ (a j) p _ _ rfl,term_eq _ _ (a' j) p _ _ rfl]
    simp [castCochain]
  simp [term,e]

def coneD (n : ℕ) : Cone R X Y d n →+ Cone R X Y d (n+1) where
  toFun z := (fun j => diff (z.1 j), mult f b z.1 - diff z.2)
  map_zero' := by
    have h := mult_add f b (0 : Base R X d n) 0
    rw [zero_add] at h
    have h0 : mult f b (0 : Base R X d n) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    apply Prod.ext
    · funext j; exact map_zero diff
    · change mult f b (0 : Base R X d n) - diff (0 : Layer R Y 2 n) = 0
      rw [h0,map_zero,sub_zero]
  map_add' a a' := by
    apply Prod.ext
    · funext j
      exact map_add diff _ _
    · simp only [Prod.fst_add,Prod.snd_add,mult_add,map_add]
      abel

lemma coneDD (z : Cone R X Y d n) : coneD f b (n+1) (coneD f b n z) = 0 := by
  apply Prod.ext
  · funext j
    exact dd (z.1 j)
  change mult f b (fun j => diff (z.1 j)) - diff (mult f b z.1 - diff z.2) = 0
  rw [map_sub,dd,sub_zero,sub_eq_zero]
  funext k h
  have hh := h.down
  cases k with
  | zero =>
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : d j = 0
    · rw [term_eq _ _ _ 0 _ _ (by omega)]
      change castCochain R _ (cup R Y _ _ (pb R f _ 0) _) = _
      rw [map_zero,map_zero,LinearMap.zero_apply]
      exact castZero _
    simp [term,e]
  | succ k =>
    change (∑ j, _) = delta R Y k (∑ j, _)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => term_diff f (b j) (z.1 j) k (by have := h.down; omega))

lemma diffAt (a : Layer R X r n) (h : diff a = 0) (p : ℕ) (hp : p+r=n) :
    delta R X p (a p ⟨hp⟩) = 0 :=
  congrFun (congrFun h (p+1)) ⟨by omega⟩

lemma closedLayer (a : Layer R X r n)
    (h : ∀ p hp, delta R X p (a p hp) = 0) : diff a = 0 := by
  funext p hp
  cases p with
  | zero => rfl
  | succ p => exact h p _

def atCycle (a : Layer R X r n) (h : diff a = 0) (p : ℕ) (hp : p+r=n) : Z R X p :=
  ⟨_,diffAt a h p hp⟩

lemma boundLayer (a : Layer R X r (n+1)) (h : diff a = 0) :
    (∃ y, diff y = a) ↔ ∀ p hp, cl R X p (atCycle a h p hp) = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ p hp
    cases p with
    | zero =>
      have e : atCycle (diff y) h 0 hp = 0 := Subtype.ext rfl
      rw [e,map_zero]
    | succ p => exact cl_boundary _ (y p ⟨by omega⟩) rfl
  intro hc
  have ex (p : ℕ) (hp : p+r=n) :
      ∃ x, delta R X p x = a (p+1) ⟨by omega⟩ := by
    have he := (homologyπ_eq_zero_iff_positive R X p
      (cycleOfCochain R X _ _ (diffAt a h (p+1) (by omega)))).mp (hc _ (by omega))
    simpa only [cocycleValue_cycleOfCochain] using he
  choose y hy using ex
  refine ⟨fun p hp => y p hp.down,?_⟩
  funext p hp
  have e := hp.down
  cases p with
  | succ p => exact hy p (by omega)
  | zero =>
    have he := (homologyπ_eq_zero_iff_zero R X
      ((cycleCochainEquiv R X 0).symm (atCycle a h 0 e))).mp (hc _ e)
    have hh := (map_eq_zero_iff _ (cycleCochainEquiv R X 0).symm.injective).mp he
    exact (congrArg Subtype.val hh).symm

def Closed (a : Base R X d n) := ∀ j, diff (a j) = 0

lemma idxInj (d : Fin t → ℕ) (k : ℕ) :
    Function.Injective (fun i : Index d k => i.val.2) := by
  rintro ⟨⟨p,j⟩,hp⟩ ⟨⟨q,l⟩,hq⟩ e
  change j = l at e
  subst l
  change p + d j = k at hp
  change q + d j = k at hq
  have : p=q := by omega
  subst q
  rfl

local instance idxFinite (d : Fin t → ℕ) (k : ℕ) : Fintype (Index d k) :=
  Fintype.ofInjective _ (idxInj d k)

def srcClass (a : Base R X d (n+1)) (h : Closed a) : Src R X d n :=
  (DirectSum.linearEquivFunOnFintype R _ (Coeff R X d n)).symm fun i =>
    cl R X i.val.1 (atCycle (a i.val.2) (h _) _ (by have := i.property; omega))

lemma srcAt (a : Base R X d (n+1)) (h : Closed a) (p j) (hp : p + d j = n) :
    srcClass a h ⟨(p,j),hp⟩ = cl R X p (atCycle (a j) (h j) p (by omega)) := by
  exact congrFun ((DirectSum.linearEquivFunOnFintype R _ (Coeff R X d n)).apply_symm_apply
    (fun i => cl R X i.val.1 (atCycle (a i.val.2) (h _) _ (by have := i.property; omega)))) ⟨(p,j),hp⟩

set_option maxHeartbeats 120000 in
lemma srcSurj (x : Src R X d n) : ∃ a : Base R X d (n+1), ∃ h : Closed a, srcClass a h = x := by
  choose z hz using fun i : Index d n => cl_surj R X i.val.1 (x i)
  let a : Base R X d (n+1) := fun j p hp => (z ⟨(p,j),by
    have := hp.down; change p + d j = n; omega⟩).val
  have h : Closed a := fun j => closedLayer (a j) (fun p hp =>
    (z ⟨(p,j),by have := hp.down; change p + d j = n; omega⟩).property)
  refine ⟨a,h,?_⟩
  apply DirectSum.ext
  rintro ⟨⟨p,j⟩,hp⟩
  rw [srcAt]
  exact hz ⟨(p,j),hp⟩

lemma srcBound (a : Base R X d (n+1)) (h : Closed a) :
    (∃ y : Base R X d n, ∀ j, diff (y j) = a j) ↔ srcClass a h = 0 := by
  constructor
  · rintro ⟨y,hy⟩
    apply DirectSum.ext
    rintro ⟨⟨p,j⟩,hp⟩
    rw [srcAt]
    exact (boundLayer _ (h j)).mp ⟨_,hy j⟩ _ _
  intro he
  have ex (j) : ∃ y, diff y = a j := by
    apply (boundLayer _ (h j)).mpr
    intro p hp
    rw [← srcAt a h p j (by omega), he]
    rfl
  exact Classical.axiomOfChoice ex

def tgtClass (a : Layer R Y 2 (n+2)) (h : diff a = 0) : H R Y n :=
  cl R Y n (atCycle a h n rfl)

lemma tgtBound (a : Layer R Y 2 (n+2)) (h : diff a = 0) :
    (∃ y, diff y = a) ↔ tgtClass a h = 0 := by
  rw [boundLayer a h]
  constructor
  · exact fun e => e n rfl
  intro e p hp
  have : p=n := by omega
  subst p
  exact e

lemma tgtSurj (x : H R Y n) : ∃ a : Layer R Y 2 (n+2), ∃ h : diff a = 0, tgtClass a h = x := by
  obtain ⟨z,hz⟩ := cl_surj R Y n x
  let a : Layer R Y 2 (n+2) := fun p hp => (show p=n by have := hp.down; omega).symm ▸ z.val
  have h : diff a = 0 := by
    apply closedLayer
    intro p hp
    have : p=n := by have := hp.down; omega
    subst p
    exact z.property
  exact ⟨a,h,hz⟩

def comparison (v : ∀ j, H R Y (d j)) (n : ℕ) : Src R X d n →ₗ[R] H R Y n :=
  DirectSum.toModule R _ _ fun i => by
    rcases i with ⟨⟨p,j⟩,e⟩
    change p+d j=n at e
    subst n
    exact (((c.ring Y).product p (d j)).flip (v j)).comp (hPullback R f p)

lemma comparison_lof (v : ∀ j, H R Y (d j)) (p j) (e : p + d j = n) (x : H R X p) :
    comparison c f v n (DirectSum.lof R _ (Coeff R X d n) ⟨(p,j),e⟩ x) =
    e ▸ (c.ring Y).product p (d j) (hPullback R f p x) (v j) := by
  subst n
  rw [comparison,DirectSum.toModule_lof]
  rfl

lemma formula_iff (v : ∀ j, H R Y (d j)) :
    Formula c f d v ↔ ∀ n, Function.Bijective (comparison c f v n) := by
  constructor
  · intro h n
    obtain ⟨e,he⟩ := h n
    have eq : comparison c f v n = e.toLinearMap := by
      apply DirectSum.linearMap_ext
      rintro ⟨⟨p,j⟩,hp⟩
      apply LinearMap.ext
      intro a
      exact (comparison_lof c f v p j hp a).trans (he p j hp a).symm
    rw [eq]
    exact e.bijective
  exact fun h n => ⟨LinearEquiv.ofBijective _ (h n),comparison_lof c f v⟩

lemma productRep {p q : ℕ} (x : Z R X p) (y : Z R Y q) :
    ∃ z : Z R Y (p+q), z.val = cup R Y p q (pb R f p x.val) y.val ∧
      cl R Y _ z = (c.ring Y).product p q (hPullback R f p (cl R X p x)) (cl R Y q y) := by
  let A := (cycleCochainEquiv R X p).symm x
  let B' := (cycleCochainEquiv R Y q).symm y
  obtain ⟨z,hz,hc⟩ := (c.ring Y).represents p q
    (HomologicalComplex.cyclesMap ((P202Specs.CohomologyPairs.ordinaryCochainFunctor R R).map f.op)
      (p : ℤ) A) B'
  refine ⟨cycleCochainEquiv R Y (p+q) z,?_,?_⟩
  · change cocycleValue R Y _ z = _
    rw [hz,cocycleValue_pullback]
    have ha : cocycleValue R X p A = x.val :=
      congrArg Subtype.val ((cycleCochainEquiv R X p).apply_symm_apply x)
    have hb : cocycleValue R Y q B' = y.val :=
      congrArg Subtype.val ((cycleCochainEquiv R Y q).apply_symm_apply y)
    rw [ha,hb]
  · simp only [cl,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rw [hPullback_homologyπ]
    exact hc.symm

def values (j : Fin t) := cl R Y (d j) (b j)

lemma multClass (a : Base R X d (n+1)) (h : Closed a) :
    ∃ hm : diff (mult f b a) = 0,
      tgtClass (mult f b a) hm = comparison c f (values b) n (srcClass a h) := by
  have ex (i : Index d n) :
      ∃ z : Z R Y n, z.val = term f (b i.val.2) (a i.val.2) n rfl ∧
        cl R Y n z = comparison c f (values b) n
          (DirectSum.lof R _ (Coeff R X d n) i (srcClass a h i)) := by
    rcases i with ⟨⟨p,j⟩,e⟩
    change p+d j=n at e
    subst n
    obtain ⟨z,hz,hc⟩ := productRep c f (atCycle (a j) (h j) p (by omega)) (b j)
    refine ⟨z,?_,?_⟩
    · dsimp only
      rw [term_eq _ _ _ p _ _ rfl]
      exact hz
    rw [comparison_lof,srcAt]
    exact hc
  choose z hz hc using ex
  have he : (∑ i, z i : Z R Y n).val = mult f b a n ⟨rfl⟩ := by
    rw [Submodule.coe_sum]
    apply Fintype.sum_of_injective _ (idxInj d n) _ _ _ hz
    intro j hj
    have e : ¬d j ≤ n := fun e => hj ⟨⟨(n-d j,j),Nat.sub_add_cancel e⟩,rfl⟩
    simp [term,e]
  have hm : diff (mult f b a) = 0 := by
    apply closedLayer
    intro p hp
    have : p=n := by have := hp.down; omega
    subst p
    rw [← he]
    exact (∑ i, z i : Z R Y n).property
  refine ⟨hm,?_⟩
  have eq : atCycle (mult f b a) hm n rfl = ∑ i, z i := Subtype.ext he.symm
  rw [tgtClass,eq,map_sum]
  simp only [hc,← map_sum]
  exact congrArg (comparison c f (values b) n) (DirectSum.sum_univ_of (srcClass a h))

lemma tgtSub (x y : Layer R Y 2 (n+2)) (hx : diff x = 0) (hy : diff y = 0) :
    (∃ u, diff u = x-y) ↔ tgtClass x hx = tgtClass y hy := by
  have h : diff (x-y) = 0 := by rw [map_sub,hx,hy,sub_zero]
  rw [tgtBound _ h,tgtClass,tgtClass,tgtClass]
  have he : atCycle (x-y) h n rfl = atCycle x hx n rfl - atCycle y hy n rfl := Subtype.ext rfl
  rw [he,map_sub (cl R Y n),sub_eq_zero]

lemma multZero : mult f b (0 : Base R X d n) = 0 := by
  have h := mult_add f b (0 : Base R X d n) 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma multDiff (a : Base R X d n) :
    mult f b (fun j => diff (a j)) = diff (mult f b a) := by
  have h := congrArg Prod.snd (coneDD f b (a,(0 : Layer R Y 2 n)))
  change mult f b (fun j => diff (a j)) - diff (mult f b a - diff (0 : Layer R Y 2 n)) = 0 at h
  rwa [map_zero,sub_zero,sub_eq_zero] at h

def ExactCone : Prop := ∀ n (z : Cone R X Y d (n+1)), coneD f b _ z = 0 →
    ∃ y, coneD f b n y = z

lemma pureTarget (Hf : Formula c f d (values b)) (u : Layer R Y 2 (n+1))
    (hu : diff u = 0) : ∃ y, coneD f b n y = (0,u) := by
  cases n with
  | zero =>
    refine ⟨0,?_⟩
    have : u = 0 := by funext p h; have := h.down; omega
    rw [map_zero,this]; rfl
  | succ n =>
    obtain ⟨x,hx⟩ := ((formula_iff c f _).mp Hf n).surjective (tgtClass u hu)
    obtain ⟨a,ha,rfl⟩ := srcSurj x
    obtain ⟨hm,he⟩ := multClass c f b a ha
    obtain ⟨v,hv⟩ := (tgtSub _ _ hm hu).mpr (he.trans hx)
    refine ⟨(a,v),Prod.ext (funext ha) ?_⟩
    change mult f b a - diff v = u
    rw [hv,sub_sub_cancel]

lemma exactOfFormula (hf : Formula c f d (values b)) : ExactCone f b := by
  rintro n ⟨a,u⟩ hz
  have ha : Closed a := congrFun (congrArg Prod.fst hz)
  have hu : mult f b a = diff u := sub_eq_zero.mp (congrArg Prod.snd hz)
  obtain ⟨hm,he⟩ := multClass c f b a ha
  have h0 : srcClass a ha = 0 := by
    apply ((formula_iff c f _).mp hf n).injective
    rw [map_zero,← he]
    exact (tgtBound _ hm).mp ⟨u,hu.symm⟩
  obtain ⟨y,hy⟩ := (srcBound a ha).mpr h0
  have hd : diff (u - mult f b y) = 0 := by
    rw [map_sub,← multDiff,funext hy,hu,sub_self]
  obtain ⟨w,hw⟩ := pureTarget c f b hf _ hd
  refine ⟨(y,0)+w,?_⟩
  rw [map_add,hw]
  apply Prod.ext
  · exact (add_zero _).trans (funext hy)
  change mult f b y - diff (0 : Layer R Y 2 n) + (u - mult f b y) = u
  rw [map_zero,sub_zero,add_sub_cancel]

lemma formulaOfExact (he : ExactCone f b) : Formula c f d (values b) := by
  apply (formula_iff c f _).mpr
  intro n
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,ha,rfl⟩ := srcSurj x
    obtain ⟨hm,hm'⟩ := multClass c f b a ha
    obtain ⟨u,hu⟩ := (tgtBound _ hm).mpr (hm'.trans hx)
    obtain ⟨y,hy⟩ := he n (a,u) (Prod.ext (funext ha) (sub_eq_zero.mpr hu.symm))
    exact (srcBound _ ha).mp ⟨y.1,congrFun (congrArg Prod.fst hy)⟩
  intro x
  obtain ⟨u,hu,rfl⟩ := tgtSurj x
  obtain ⟨⟨a,v⟩,hy⟩ := he (n+1) (0,u) (by
    apply Prod.ext
    · funext j; exact map_zero diff
    change mult f b (0 : Base R X d (n+2)) - diff u = 0
    rw [multZero,hu,sub_zero])
  have ha : Closed a := congrFun (congrArg Prod.fst hy)
  obtain ⟨hm,hm'⟩ := multClass c f b a ha
  refine ⟨srcClass a ha,hm'.symm.trans ((tgtSub _ _ hm hu).mp ⟨v,?_⟩)⟩
  have hv : mult f b a - diff v = u := congrArg Prod.snd hy
  rw [← hv,sub_sub_cancel]
open scoped Simplicial
open Opposite
def onSub (S : Set X) (s : Simplex (TopCat.of S) n) : Simplex X n :=
  (TopCat.toSSet.map (subIncl S)).app (op ⦋n⦌) s

lemma onSub_inj (S : Set X) : Function.Injective (onSub (n := n) S) := by
  intro s t h
  have e := congrArg (simplexEquiv X n) h
  unfold onSub at e
  rw [P202.SingularChains.simplexEquiv_postcomp,P202.SingularChains.simplexEquiv_postcomp] at e
  apply (simplexEquiv _ _).injective
  ext x
  exact DFunLike.congr_fun e x

lemma onSub_range (S : Set X) (s : Simplex X n) :
    s ∈ Set.range (onSub S) ↔ ∀ x, simplexEquiv X n s x ∈ S := by
  constructor
  · rintro ⟨a,rfl⟩ x
    rw [onSub,P202.SingularChains.simplexEquiv_postcomp]
    exact (simplexEquiv _ _ a x).property
  intro h
  refine ⟨(simplexEquiv _ _).symm ⟨fun x => ⟨simplexEquiv X n s x,h x⟩,
    (simplexEquiv X n s).continuous.subtype_mk _⟩,?_⟩
  apply (simplexEquiv _ _).injective
  rw [onSub,P202.SingularChains.simplexEquiv_postcomp,Equiv.apply_symm_apply]
  rfl

lemma restrictAt (S : Set X) (a : Cochain R X n) (s : Simplex (TopCat.of S) n) :
    pb R (subIncl S) n a (Finsupp.single s 1) = a (Finsupp.single (onSub S s) 1) := by
  change a (((chainMap R R (subIncl S)).f n).hom (Finsupp.single s 1)) = _
  rw [P202.SingularChains.chainMap_single]
  rfl

lemma pbZero (S : Set X) (a : Cochain R X n) :
    pb R (subIncl S) n a = 0 ↔ ∀ s : Simplex X n,
      (∀ x, simplexEquiv X n s x ∈ S) → a (Finsupp.single s 1) = 0 := by
  constructor
  · intro h s hs
    obtain ⟨t,rfl⟩ := (onSub_range _ _).mpr hs
    rw [← restrictAt,h]; rfl
  intro h
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R (TopCat.of S) n)).ext
  intro s
  rw [show (Finsupp.basisSingleOne : Module.Basis _ R (Chains R (TopCat.of S) n)) s = Finsupp.single s 1 from rfl,restrictAt]
  exact h _ ((onSub_range _ _).mp ⟨s,rfl⟩)

lemma extendCochain (S : Set X) (a : Cochain R (TopCat.of S) n) :
    ∃ x, pb R (subIncl S) n x = a := by
  classical
  let bundle := (Finsupp.basisSingleOne : Module.Basis _ R (Chains R X n))
  refine ⟨bundle.constr R (Function.extend (onSub S) (fun s => a (Finsupp.single s 1)) 0),?_⟩
  apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R (TopCat.of S) n)).ext
  intro s
  rw [show (Finsupp.basisSingleOne : Module.Basis _ R (Chains R (TopCat.of S) n)) s = Finsupp.single s 1 from rfl,restrictAt]
  change bundle.constr R _ (bundle (onSub S s)) = _
  rw [Module.Basis.constr_basis, (onSub_inj S).extend_apply]

lemma glueCochain {ι : Type*} (S : ι → Set X) (a : ι → Cochain R X n)
    (h : ∀ i j, pb R (subIncl (S i ∩ S j)) n (a i - a j) = 0) :
    ∃ b, ∀ i, pb R (subIncl (S i)) n (b - a i) = 0 := by
  classical
  let bundle := (Finsupp.basisSingleOne : Module.Basis _ R (Chains R X n))
  let V (s : Simplex X n) := ∃ i, ∀ x, simplexEquiv X n s x ∈ S i
  refine ⟨bundle.constr R (fun s => if e : V s then a e.choose (bundle s) else 0),fun i => ?_⟩
  apply (pbZero _ _).mpr
  intro s hs
  have e : V s := ⟨i,hs⟩
  have he := (pbZero _ _).mp (h e.choose i) s (fun x => ⟨e.choose_spec x,hs x⟩)
  rw [LinearMap.sub_apply]
  change bundle.constr R _ (bundle s) - a i (bundle s) = 0
  rw [Module.Basis.constr_basis,dite_eq_left e]
  exact he

def cut (S : Set X) : Layer R X r n →+ Layer R (TopCat.of S) r n where
  toFun a p h := pb R (subIncl S) p (a p h)
  map_zero' := by funext p h; exact map_zero _
  map_add' _ _ := by funext p h; exact map_add _ _ _

lemma cutDiff (S : Set X) (a : Layer R X r n) : cut S (diff a) = diff (cut S a) := by
  funext p h
  cases p with
  | zero => exact map_zero (pb R (subIncl S) 0)
  | succ p => exact (pullDelta _ p _).symm

lemma cutMono {S T : Set X} (e : S ⊆ T) (a : Layer R X r n) (h : cut T a = 0) :
    cut S a = 0 := by
  funext p hp
  apply (pbZero S (a p hp)).mpr
  intro s hs
  exact (pbZero T (a p hp)).mp (congrFun (congrFun h p) hp) s (fun x => e (hs x))

lemma cutSurj (S : Set X) (a : Layer R (TopCat.of S) r n) : ∃ y, cut S y = a := by
  choose y hy using fun p h => extendCochain S (a p h)
  exact ⟨y,funext fun p => funext (hy p)⟩

lemma cutGlue {ι : Type*} (S : ι → Set X) (a : ι → Layer R X r n)
    (h : ∀ i j, cut (S i ∩ S j) (a i - a j) = 0) :
    ∃ b, ∀ i, cut (S i) (b - a i) = 0 := by
  choose y hy using fun p hp => glueCochain S (fun i => a i p hp)
    (fun i j => congrFun (congrFun (h i j) p) hp)
  exact ⟨y,fun i => funext fun p => funext fun hp => hy p hp i⟩

def resZ (S : Set Y) (x : Z R Y n) : Z R (TopCat.of S) n :=
  ⟨pb R (subIncl S) n x.val,by
    rw [LinearMap.mem_ker,pullDelta,show delta R Y n x.val = 0 from x.property,map_zero]⟩

lemma resClass (S : Set Y) (x : Z R Y n) :
    cl R _ n (resZ S x) = hPullback R (subIncl S) n (cl R Y n x) := by
  unfold cl
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [hPullback_homologyπ]
  apply congrArg
  apply (cycleCochainEquiv R _ n).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change _ = cocycleValue R _ _ _
  rw [cocycleValue_pullback]
  have e : cocycleValue R Y n ((cycleCochainEquiv R Y n).symm x) = x.val :=
    congrArg Subtype.val ((cycleCochainEquiv R Y n).apply_symm_apply x)
  rw [e]
  rfl

lemma pbComp (g : W ⟶ Y) (a : Cochain R X n) :
    pb R g n (pb R f n a) = pb R (g ≫ f) n a := by
  unfold P202Specs.CupProduct.pullback
  rw [P202.SingularChains.chainMap_comp]
  rfl

abbrev pre (bundle : OrdinaryBundle F X Y) (S : Set X) := bundle.proj ⁻¹' S

variable (bundle : OrdinaryBundle F X Y)

def restrictCone (S : Set X) (d : Fin t → ℕ) (n : ℕ) :
    Cone R X Y d n →+ Cone R (TopCat.of S) (over bundle S) d n where
  toFun z := (fun j => cut S (z.1 j),cut (pre bundle S) z.2)
  map_zero' := Prod.ext (funext fun _ => map_zero (cut S)) (map_zero (cut (pre bundle S)))
  map_add' _ _ := Prod.ext (funext fun _ => map_add (cut S) _ _) (map_add (cut (pre bundle S)) _ _)

lemma coneSurj (S : Set X) (z : Cone R (TopCat.of S) (over bundle S) d n) :
    ∃ y, restrictCone bundle S d n y = z := by
  choose a ha using fun j => cutSurj S (z.1 j)
  obtain ⟨v,hv⟩ := cutSurj (pre bundle S) z.2
  exact ⟨(a,v),Prod.ext (funext ha) hv⟩

def resB (S : Set X) (j : Fin t) : Z R (over bundle S) (d j) := resZ (pre bundle S) (b j)

lemma cutMult (S : Set X) (a : Base R X d n) :
    cut (pre bundle S) (mult (projection bundle) b a) =
    mult (restrictProj bundle S) (resB b bundle S) (fun j => cut S (a j)) := by
  funext k h
  change pb R (subIncl (pre bundle S)) k (∑ j, _) = ∑ j, _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : d j ≤ k
  · obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' e
    rw [term_eq _ _ _ p _ _ rfl,term_eq _ _ _ p _ _ rfl]
    simp only [castCochain,P202.CupProduct.cup_natural,pbComp]
    change _ = cup R (over bundle S) p (d j)
      (pb R (restrictProj bundle S) p (pb R (subIncl S) p (a j p ⟨by have := h.down; omega⟩))) _
    rw [pbComp]
    rfl
  simp [term,e]

lemma cutConeD (S : Set X) (z : Cone R X Y d n) :
    restrictCone bundle S d (n+1) (coneD (projection bundle) b n z) =
      coneD (restrictProj bundle S) (resB b bundle S) n (restrictCone bundle S d n z) := by
  apply Prod.ext
  · exact funext fun j => cutDiff S (z.1 j)
  change cut (pre bundle S) (mult (projection bundle) b z.1 - diff z.2) = _
  rw [map_sub,cutMult,cutDiff]
  rfl

def system : Restrictions X (Cone R X Y d) where
  δ := coneD (projection bundle) b
  K S n := (restrictCone bundle S d n).ker
  mono := by
    intro S T h n z hz
    change restrictCone bundle T d n z = 0 at hz
    exact show restrictCone bundle S d n z = 0 from Prod.ext
      (funext fun j => cutMono h (z.1 j) (congrFun (congrArg Prod.fst hz) j))
      (cutMono (Set.preimage_mono h) z.2 (congrArg Prod.snd hz))
  stable := by
    intro S n a ha
    change restrictCone bundle S d n a = 0 at ha
    change restrictCone bundle S d _ _ = 0
    rw [cutConeD,ha,map_zero]
  square := fun _ _ => coneDD _ _ _
  glue := by
    intro n L h
    have e (i j : L) : restrictCone bundle (i.val.1 ∩ j.val.1) d n (i.val.2 - j.val.2) = 0 :=
      h _ i.property _ j.property
    choose a ha using fun k => cutGlue (fun i : L => i.val.1) (fun i => i.val.2.1 k)
      (fun i j => congrFun (congrArg Prod.fst (e i j)) k)
    obtain ⟨v,hv⟩ := cutGlue (fun i : L => pre bundle i.val.1) (fun i => i.val.2.2)
      (fun i j => congrArg Prod.snd (e i j))
    refine ⟨(a,v),fun i hi => ?_⟩
    change restrictCone bundle i.1 d n ((a,v)-i.2) = 0
    exact Prod.ext (funext fun j => ha j ⟨i,hi⟩) (hv ⟨i,hi⟩)

def patches : Set (Set X) := {S | ∃ C : LocalChart bundle.proj F, S ⊆ C.baseSet}

local instance coneZero : Subsingleton (Cone R X Y d 0) := by
  constructor
  intro x y
  apply Prod.ext
  · funext j p h; have := h.down; omega
  · funext p h; have := h.down; omega

include c in
lemma smallExact [CWStructure F] [Finite (Σ n, Cell F n)]
    (hf : Module.Free R (HStar R F)) (hn : Module.Finite R (HStar R F))
    (hb : FibreBasis bundle d (values b)) : ∀ n, (system b bundle).ExactOn n (patches bundle) := by
  apply Restrictions.descent
  · rintro S ⟨C,hC⟩ T hT
    exact ⟨C,hT.trans hC⟩
  rintro n S ⟨C,hC⟩ z hz
  have hf' : Formula c (restrictProj bundle S) d (values (resB b bundle S)) := by
    have e : values (resB b bundle S) = fun j => hPullback R (subIncl (pre bundle S)) (d j) (values b j) :=
      funext fun j => resClass (pre bundle S) (b j)
    rw [e]
    exact chartFormula c bundle C d (values b) hf hn hb S hC
  have he : restrictCone bundle S d _ (coneD (projection bundle) b _ z) = 0 := hz S (by simp)
  rw [cutConeD] at he
  obtain ⟨a,ha⟩ := exactOfFormula c _ _ hf' n _ he
  obtain ⟨y,rfl⟩ := coneSurj bundle S a
  refine ⟨y,?_⟩
  rintro T (rfl : T = S)
  change restrictCone bundle T d _ (coneD (projection bundle) b _ y - z) = 0
  rw [map_sub,cutConeD,ha,sub_self]

open P202Specs.SmallChainHomology (OpenCover)
open JointTopology.LocalSystems (constant RelativeCochain relativeCoboundary)
open JointTopology.LocalSmall (nullPart)
abbrev trivialCoeffs (R : Type u) [CommRing R] (X : TopCat.{w}) :=
  constant X (ModuleCat.of R R)

abbrev RC (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℕ) :=
  RelativeCochain (DCupSpec.empty X) (trivialCoeffs R X) n

def ordinary (a : RC R X n) : Cochain R X n := Compare.evaluate X (ModuleCat.of R R) n a.val

lemma ordinaryInj : Function.Injective (ordinary (R := R) (X := X) (n := n)) :=
  fun _ _ h => Subtype.ext ((Compare.evaluate X (ModuleCat.of R R) n).injective h)

lemma ordinarySurj (a : Cochain R X n) : ∃ y : RC R X n, ordinary y = a := by
  let E := Compare.evaluate X (ModuleCat.of R R) n
  refine ⟨⟨E.symm a,?_⟩,E.apply_symm_apply a⟩
  intro s hs
  exact False.elim (hs (Top03Specs.LocalSingular.initial _))

lemma ordinaryZero : ordinary (0 : RC R X n) = 0 :=
  map_zero (Compare.evaluate X (ModuleCat.of R R) n)

lemma ordinaryD (a : RC R X n) :
    ordinary (relativeCoboundary (DCupSpec.empty X) (trivialCoeffs R X) n a) =
      delta R X n (ordinary a) := by
  apply LinearMap.ext
  exact ((Compare.constants (ModuleCat.of R R) n).1 X).2.2.2 a.val

variable {ι : Type w} (U' : OpenCover X ι)

def Vanishes (a : Cochain R X n) : Prop := ∀ i, pb R (subIncl (U'.sets i)) n a = 0

lemma ordinaryNull (a : RC R X n) :
    a ∈ nullPart (DCupSpec.empty X) U' (trivialCoeffs R X) n ↔ Vanishes U' (ordinary a) := by
  have ev (s : Simplex X n) : ordinary a (Finsupp.single s 1) = a.val s :=
    ((Compare.constants (ModuleCat.of R R) n).1 X).2.1 a.val s
  constructor
  · intro h i
    apply (pbZero _ _).mpr
    intro s hs
    rw [ev]
    exact h s ⟨i,hs⟩
  · intro h s hs
    obtain ⟨i,hi⟩ := hs
    rw [← ev]
    exact (pbZero _ _).mp (h i) s hi

lemma nullPrimitive (a : Cochain R X (n+1)) (ha : delta R X (n+1) a = 0)
    (h : Vanishes U' a) : ∃ y, delta R X n y = a ∧ Vanishes U' y := by
  obtain ⟨x,rfl⟩ := ordinarySurj a
  obtain ⟨_,p,k,_,hk,hp,_,_,he⟩ :=
    (LocalSmall.comparison (DCupSpec.empty X) U' (trivialCoeffs R X)).2
  have hδ : relativeCoboundary (DCupSpec.empty X) (trivialCoeffs R X) (n+1) x = 0 := by
    apply ordinaryInj
    rw [ordinaryD,ha,ordinaryZero]
  have eq := he n x
  rw [hp _ x ((ordinaryNull U' x).mpr h),hδ,map_zero,add_zero,sub_zero] at eq
  refine ⟨ordinary (k n x),?_,(ordinaryNull U' _).mp (hk _ _)⟩
  rw [← ordinaryD,← eq]

lemma nullZero (a : Cochain R X 0) (ha : delta R X 0 a = 0)
    (h : Vanishes U' a) : a = 0 := by
  obtain ⟨x,rfl⟩ := ordinarySurj a
  obtain ⟨_,p,k,_,_,hp,_,he,_⟩ :=
    (LocalSmall.comparison (DCupSpec.empty X) U' (trivialCoeffs R X)).2
  have hδ : relativeCoboundary (DCupSpec.empty X) (trivialCoeffs R X) 0 x = 0 := by
    apply ordinaryInj
    rw [ordinaryD,ha,ordinaryZero]
  have eq := he x
  rw [hp _ x ((ordinaryNull U' x).mpr h),hδ,map_zero,sub_zero] at eq
  rw [eq,ordinaryZero]

lemma nullLayer (a : Layer R X r (n+1)) (ha : diff a = 0)
    (h : ∀ i, cut (U'.sets i) a = 0) :
    ∃ y, diff y = a ∧ ∀ i, cut (U'.sets i) y = 0 := by
  have hv (p hp) : Vanishes U' (a p hp) := fun i => congrFun (congrFun (h i) p) hp
  choose y hy hy' using fun p (hp : PLift (p+r=n)) =>
    nullPrimitive U' (a (p+1) ⟨by have := hp.down; omega⟩)
      (diffAt a ha _ (by have := hp.down; omega)) (hv _ _)
  refine ⟨y,?_,fun i => funext fun p => funext fun hp => hy' p hp i⟩
  funext p hp
  have e := hp.down
  cases p with
  | zero => exact (nullZero U' _ (diffAt a ha 0 e) (hv _ _)).symm
  | succ p => exact hy p ⟨by omega⟩

def baseCover : OpenCover X X where
  sets x := (bundle.covers x).choose.baseSet
  isOpen x := (bundle.covers x).choose.isOpen_baseSet
  covers x := ⟨x,(bundle.covers x).choose_spec.2⟩

def totalCover : OpenCover Y X where
  sets x := pre bundle ((baseCover bundle).sets x)
  isOpen x := ((baseCover bundle).isOpen x).preimage bundle.continuous_proj
  covers y := (baseCover bundle).covers (bundle.proj y)

lemma nullCone (z : Cone R X Y d (n+1)) (hz : coneD (projection bundle) b _ z = 0)
    (h : ∀ x, restrictCone bundle ((baseCover bundle).sets x) d _ z = 0) :
    ∃ y, coneD (projection bundle) b n y = z := by
  choose a ha ha' using fun j => nullLayer (baseCover bundle) (z.1 j)
    (congrFun (congrArg Prod.fst hz) j) (fun x => congrFun (congrArg Prod.fst (h x)) j)
  have hu : mult (projection bundle) b z.1 = diff z.2 := sub_eq_zero.mp (congrArg Prod.snd hz)
  have hd : diff (mult (projection bundle) b a - z.2) = 0 := by
    rw [map_sub,← multDiff,funext ha,hu,sub_self]
  obtain ⟨v,hv,_⟩ := nullLayer (totalCover bundle) _ hd (by
    intro x
    let S := (baseCover bundle).sets x
    have ea : (fun j => cut S (a j)) = 0 := funext fun j => ha' j x
    have ez : cut (pre bundle S) z.2 = 0 := congrArg Prod.snd (h x)
    change cut (pre bundle S) _ = 0
    rw [map_sub,cutMult,ea,multZero,ez,sub_zero])
  refine ⟨(a,v),Prod.ext (funext ha) ?_⟩
  change mult (projection bundle) b a - diff v = z.2
  rw [hv,sub_sub_cancel]

include c in
lemma globalExact [CWStructure F] [Finite (Σ n, Cell F n)]
    (hf : Module.Free R (HStar R F)) (hn : Module.Finite R (HStar R F))
    (hb : FibreBasis bundle d (values b)) : ExactCone (projection bundle) b := by
  intro n z hz
  obtain ⟨y,hy⟩ := smallExact c b bundle hf hn hb n z (by
    intro S _
    change restrictCone bundle S d _ (coneD (projection bundle) b _ z) = 0
    rw [hz,map_zero])
  obtain ⟨w,hw⟩ := nullCone b bundle (coneD (projection bundle) b n y - z)
    (by rw [map_sub,coneDD,hz,sub_zero])
    (fun x => hy _ ⟨(bundle.covers x).choose,Set.Subset.refl _⟩)
  exact ⟨y-w,by rw [map_sub,hw,sub_sub_cancel]⟩

/-- Leray–Hirsch for arbitrary locally trivial bundles with finite CW fibre
and finite free fibre cohomology. -/
theorem lerayHirsch : Expected.lerayHirsch.{u,w} := by
  intro R _ X Y F _ _ hf hn B t d v hb
  refine ⟨(BLerayKunneth.kunneth R X F hf hn).1,?_⟩
  intro c
  choose b h using fun j => cl_surj R Y (d j) (v j)
  have hv : values b = v := funext h
  change Formula c (projection B) d v
  rw [← hv]
  apply formulaOfExact c
  apply globalExact c b B hf hn
  rw [hv]
  exact hb

end Cone
end JointTopology.LerayHirsch
