import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.LongExact
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_ATTACHING
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompactSections
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.BlockGenerators
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OPERATIONS
import Mathlib.Topology.UnitInterval

noncomputable section
open TopologicalSpace Set
namespace FourVolumes.AN05.BlockGenerators
open Operations Attaching

variable {X : TopCat.{0}} {R : Rings X} {F : Modules R} {K L : Set X}

lemma Generated.mono (h : Generated F K) (l : L ⊆ K) : Generated F L := by
  obtain ⟨U,p,s,a,b⟩ := h
  exact ⟨U,p,s,l.trans a,fun V i t x hx => b V i t x (l hx)⟩

lemma small (hf : locallyFG F) (hk : K.Subsingleton) : Generated F K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨⊤,0,Fin.elim0,empty_subset _,fun _ _ _ _ h => False.elim h⟩
  obtain ⟨U,hU,p,s,g⟩ := hf x
  exact ⟨U,p,s,fun y hy => (hk hx hy) ▸ hU,fun V i t y _ => g V i t y⟩

lemma zeroDim {m : ℕ} {B : Set (Cn m)} (h : ProductDim B 0) : B.Subsingleton := by
  rintro x hx y hy
  funext j
  rcases h with ⟨Q,rfl,h⟩ | ⟨Q,rfl,h⟩
  · have a := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun _ _ => Nat.zero_le _)).mp (show blockDim Q = 0 from h.symm) j (Finset.mem_univ _)
    have b := Q.property j
    have c := hx j
    have d := hy j
    apply Complex.ext
    · split_ifs at a <;> simp [mem_Icc] at a c d <;> linarith
    · split_ifs at a <;> simp [mem_Icc] at a c d <;> linarith
  · have a : Module.finrank ℝ (vectorSpan ℝ (Q j).val) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (fun _ _ => Nat.zero_le _)).mp (show planarBlockDim Q = 0 from h.symm) j (Finset.mem_univ _)
    exact ((vectorSpan_eq_bot_iff_subsingleton ℝ).mp (Submodule.finrank_eq_zero.mp a)) (hx j) (hy j)

lemma spread (hf : locallyFG F) (g : Generated F K) :
    ∃ D : Set X, IsOpen D ∧ K ⊆ D ∧ Generated F D := by
  obtain ⟨U,p,s,ku,hs⟩ := g
  let D := {x : X | ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧
    generates F (fun i => restrict F h (s i))}
  refine ⟨D,isOpen_iff_forall_mem_open.mpr ?_,?_,U,p,s,?_,?_⟩
  · rintro x ⟨V,h,hx,gen⟩
    exact ⟨V,fun _ hy => ⟨V,h,hy,gen⟩,V.isOpen,hx⟩
  · intro x hx
    obtain ⟨V,hv,n,t,ht⟩ := hf x
    let W := U ⊓ V
    have hw : x ∈ W := ⟨ku hx,hv⟩
    have u : W ≤ U := inf_le_left
    have v : W ≤ V := inf_le_right
    obtain ⟨T,k,xt,b,hb⟩ := common hw (fun T => Vec R T p)
      (fun i T l a => familyMap F s (l.trans u) a = restrict F (l.trans v) (t i))
      (by
        intro i T l a ha Z r
        exact ⟨restrictTuple R r a,by rw [← familyMap_restrict _ s (l.trans u) r,ha,rr]⟩)
      (fun i => by simpa only [rr] using hs W u (restrict F v (t i)) x hx hw)
    refine ⟨T,k.trans u,xt,?_⟩
    have gen := smaller ht (k.trans v)
    simp_rw [← hb] at gen
    intro A l z y hy
    obtain ⟨B,r,hy',a,ha⟩ := gen A l z y hy
    rw [comb] at ha
    exact ⟨B,r,hy',_,by rw [shrink]; exact ha⟩
  · rintro x ⟨V,h,hx,_⟩
    exact h hx
  · intro A l t x hx hx'
    obtain ⟨V,h,hv,gen⟩ := hx
    have i : A ⊓ V ≤ A := inf_le_left
    have j : A ⊓ V ≤ V := inf_le_right
    obtain ⟨B,r,hb,a,ha⟩ := gen _ j (restrict F i t) x ⟨hx',hv⟩
    rw [shrink,rr] at ha
    exact ⟨B,r.trans i,hb,a,ha⟩

lemma bySlabs (hf : locallyFG F) (hk : IsCompact K) (f : X → ℝ) (hc : Continuous f)
    (slice : ∀ t, Generated F (K ∩ f ⁻¹' {t}))
    (join : ∀ a c b : ℝ, a ≤ c → c ≤ b →
      Generated F (K ∩ f ⁻¹' Icc a c) → Generated F (K ∩ f ⁻¹' Icc c b) →
      Generated F (K ∩ f ⁻¹' Icc a b)) : Generated F K := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact small hf subsingleton_empty
  obtain ⟨a,ha₀⟩ := (hk.image hc).bddBelow
  obtain ⟨b,hb₀⟩ := (hk.image hc).bddAbove
  have hab : f '' K ⊆ Icc a b := fun _ h => ⟨ha₀ h,hb₀ h⟩
  obtain ⟨x,hx⟩ := ne
  have ab := (hab (mem_image_of_mem f hx)).1.trans (hab (mem_image_of_mem f hx)).2
  choose D op sub gen using fun t => spread hf (slice t)
  let C : ℝ → Set (Icc a b) := fun t => Subtype.val ⁻¹' (f '' (K \ D t))ᶜ
  have co : ∀ t, IsOpen (C t) := fun t =>
    (((hk.diff (op t)).image hc).isClosed.isOpen_compl).preimage continuous_subtype_val
  have cov : univ ⊆ ⋃ t, C t := by
    intro y _
    refine mem_iUnion.mpr ⟨y.val,?_⟩
    rintro ⟨z,⟨hz,hn⟩,e⟩
    exact hn (sub _ ⟨hz,e⟩)
  obtain ⟨t,ha,mt,⟨m,hm⟩,ht⟩ := exists_monotone_Icc_subset_open_cover_Icc ab co cov
  have step (n : ℕ) : Generated F (K ∩ f ⁻¹' Icc (t n).val (t (n+1)).val) := by
    obtain ⟨i,hi⟩ := ht n
    apply (gen i).mono
    rintro z ⟨hz,he⟩
    by_contra hn
    exact hi (a := ⟨f z,hab (mem_image_of_mem f hz)⟩) he ⟨z,⟨hz,hn⟩,rfl⟩
  have all (n : ℕ) : Generated F (K ∩ f ⁻¹' Icc a (t n).val) := by
    induction n with
    | zero => rw [ha,Icc_self]; exact slice _
    | succ n ih => exact join _ _ _ (t n).property.1 (mt (Nat.le_succ n)) ih (step n)
  have last := all m
  rw [hm m le_rfl] at last
  exact last.mono (fun _ hz => ⟨hz,hab (mem_image_of_mem f hz)⟩)

open CategoryTheory Godement

lemma liftSections (S : ShortComplex (AbSheaf X)) (hs : stalkShort S)
    (hv : Subsingleton ((H X 1).obj S.X₁)) :
    Function.Surjective ((globalSections X).map S.g) := by
  obtain ⟨h,_,ex⟩ := longExact S hs
  obtain ⟨i⟩ := zeroIso X
  intro y
  obtain ⟨z,hz⟩ := ((ex 0).2.1 (i.hom.app S.X₃ y)).mp (hv.elim _ _)
  refine ⟨i.inv.app S.X₂ z,?_⟩
  rw [← AddCommGrpCat.comp_apply,← i.inv.naturality,AddCommGrpCat.comp_apply,hz,
    ← AddCommGrpCat.comp_apply,i.hom_inv_id_app]
  rfl

open Slab Topology
variable {n : ℕ} {P : TopCat.LocalPredicate (fun _ : X => ℂ)} {O : FunctionRingSheaf P}

lemma joinSlabs {G : Modules O.ring} (hg : coherent G)
    (e : X → Space n) (he : IsOpenEmbedding e) (chart : Chart O e)
    (D : Set ℂ) (T : Set (Cn n)) (hd : IsCompact D) (cv : Convex ℝ D) (ht : IsCompact T)
    (ek : e '' K = D ×ˢ T)
    (lift : ∀ c : ℝ, ∀ (U : Opens X) (p : ℕ) (s : Fin p → Sections G U),
      GeneratesOn G s (K ∩ {x | (e x).1.re = c}) →
      SurjectsOn G s (K ∩ {x | (e x).1.re = c}))
    (a c b : ℝ) (ac : a ≤ c) (cb : c ≤ b)
    (left : Generated G (K ∩ {x | (e x).1.re ∈ Icc a c}))
    (right : Generated G (K ∩ {x | (e x).1.re ∈ Icc c b})) :
    Generated G (K ∩ {x | (e x).1.re ∈ Icc a b}) := by
  let L := K ∩ {x | (e x).1.re ∈ Icc a c}
  let M := K ∩ {x | (e x).1.re ∈ Icc c b}
  let A := D ∩ {z | z.re ∈ Icc a b}
  have closedA : IsCompact A := hd.inter_right (isClosed_Icc.preimage Complex.continuous_re)
  have convexA : Convex ℝ A := cv.inter ((convex_Icc a b).linear_preimage Complex.reLm)
  have eqL : e '' L = (A ∩ {z | z.re ≤ c}) ×ˢ T := by
    ext y
    simp only [L,A,mem_image,mem_inter_iff,mem_ofPred_eq,mem_prod]
    constructor
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      have hy : e x ∈ D ×ˢ T := ek ▸ mem_image_of_mem e hx
      exact ⟨⟨⟨hy.1,h.1,h.2.trans cb⟩,h.2⟩,hy.2⟩
    · rintro ⟨⟨⟨h,h'⟩,h''⟩,ht'⟩
      obtain ⟨x,hx,rfl⟩ := (show y ∈ e '' K by rw [ek]; exact ⟨h,ht'⟩)
      exact ⟨x,⟨hx,h'.1,h''⟩,rfl⟩
  have eqM : e '' M = (A ∩ {z | c ≤ z.re}) ×ˢ T := by
    ext y
    simp only [M,A,mem_image,mem_inter_iff,mem_ofPred_eq,mem_prod]
    constructor
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      have hy : e x ∈ D ×ˢ T := ek ▸ mem_image_of_mem e hx
      exact ⟨⟨⟨hy.1,ac.trans h.1,h.2⟩,h.1⟩,hy.2⟩
    · rintro ⟨⟨⟨h,h'⟩,h''⟩,ht'⟩
      obtain ⟨x,hx,rfl⟩ := (show y ∈ e '' K by rw [ek]; exact ⟨h,ht'⟩)
      exact ⟨x,⟨hx,h'',h'.2⟩,rfl⟩
  have face : L ∩ M = K ∩ {x | (e x).1.re = c} := by
    ext x
    simp only [L,M,mem_inter_iff,mem_ofPred_eq,mem_Icc]
    grind
  obtain ⟨U,p,s,hs⟩ := left
  obtain ⟨V,q,t,ht'⟩ := right
  apply Generated.mono (K := L ∪ M)
  · apply attaching e he O chart G hg A T c closedA convexA ht L M eqL eqM U V p q s t hs ht'
    · rw [face]; apply lift; rw [← face]
      exact ⟨inter_subset_left.trans hs.1,fun W i r x h => hs.2 W i r x h.1⟩
    · rw [face]; apply lift; rw [← face]
      exact ⟨inter_subset_right.trans ht'.1,fun W i r x h => ht'.2 W i r x h.2⟩
  · rintro x ⟨h,h₁,h₂⟩
    exact (le_total (e x).1.re c).imp (fun l => ⟨h,h₁,l⟩) (fun l => ⟨h,l,h₂⟩)

open Module
lemma spanLevel {D : Set ℂ} (l : ℂ →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ z ∈ D, l z = c) :
    vectorSpan ℝ D ≤ LinearMap.ker l := by
  rw [vectorSpan_def,Submodule.span_le]
  rintro _ ⟨x,hx,y,hy,rfl⟩
  change l (x-y) = 0
  rw [map_sub,h x hx,h y hy,sub_self]

lemma rectRank (x y : ℂ) :
    finrank ℝ (vectorSpan ℝ {z : ℂ | z.re ∈ Icc x.re y.re ∧ z.im ∈ Icc x.im y.im}) ≤
      (if x.re < y.re then 1 else 0) + (if x.im < y.im then 1 else 0) := by
  let D := {z : ℂ | z.re ∈ Icc x.re y.re ∧ z.im ∈ Icc x.im y.im}
  have one (l : ℂ →ₗ[ℝ] ℝ) (z : ℂ) (hz : l z ≠ 0) (h : ∀ w ∈ D, l w = l x) :
      finrank ℝ (vectorSpan ℝ D) ≤ 1 := by
    have lt : vectorSpan ℝ D < ⊤ :=
      lt_of_le_of_ne le_top fun e => hz (spanLevel l _ h (e.symm ▸ (show z ∈ (⊤ : Submodule ℝ ℂ) from trivial)))
    have key := Submodule.finrank_lt_finrank_of_lt lt
    rw [finrank_top,Complex.finrank_real_complex] at key
    omega
  split_ifs with h k k
  · simpa using (Submodule.finrank_le (vectorSpan ℝ D))
  · apply one Complex.imLm Complex.I (by simp)
    rintro w ⟨_,a,b⟩
    change w.im = x.im
    linarith
  · apply one Complex.reLm 1 (by simp)
    rintro w ⟨⟨a,b⟩,_⟩
    change w.re = x.re
    linarith
  · apply le_of_eq
    apply Submodule.finrank_eq_zero.mpr
    apply vectorSpan_of_subsingleton
    rintro u ⟨⟨a,b⟩,c,d⟩ v ⟨⟨e,f⟩,g,i⟩
    apply Complex.ext <;> linarith

lemma rectangle (x y : ℂ) :
    IsPlanarFactor {z : ℂ | z.re ∈ Icc x.re y.re ∧ z.im ∈ Icc x.im y.im} := by
  refine ⟨?_,((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm),?_⟩
  · exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  · refine ⟨4,![{z | x.re ≤ z.re},{z | z.re ≤ y.re},{z | x.im ≤ z.im},{z | z.im ≤ y.im}],?_,?_⟩
    · intro i
      right
      fin_cases i
      · exact ⟨-1,0,-x.re,by simp,by ext; simp⟩
      · exact ⟨1,0,y.re,by simp,by ext; simp⟩
      · exact ⟨0,-1,-x.im,by simp,by ext; simp⟩
      · exact ⟨0,1,y.im,by simp,by ext; simp⟩
    · ext z
      simp [Fin.forall_fin_succ,mem_Icc,and_assoc]

lemma planar {m d : ℕ} {B : Set (Cn m)} (h : ProductDim B d) :
    ∃ Q : PlanarBlock m, B = planarBlockSet Q ∧ planarBlockDim Q ≤ d := by
  rcases h with ⟨Q,rfl,rfl⟩ | ⟨Q,rfl,rfl⟩
  · exact ⟨fun j => ⟨_,rectangle (Q.val.1 j) (Q.val.2 j)⟩,rfl,
      Finset.sum_le_sum fun j _ => rectRank _ _⟩
  · exact ⟨Q,rfl,le_rfl⟩

lemma levelFactor {D : Set ℂ} (hd : IsPlanarFactor D) (l : ℂ →ₗ[ℝ] ℝ)
    (x y : ℂ) (hne : l x ≠ l y) (c : ℝ) : IsPlanarFactor (D ∩ {z | l z = c}) := by
  obtain ⟨h,cv,n,S,hs,rfl⟩ := hd
  have formula (z : ℂ) : l z = l 1 * z.re + l Complex.I * z.im := by
    have e : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    calc
      _ = l (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg l e
      _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm z.re,mul_comm z.im]
  have ne : l 1 ≠ 0 ∨ l Complex.I ≠ 0 := by
    by_contra! hn
    exact hne (by rw [formula x,formula y,hn.1,hn.2]; ring)
  refine ⟨h.inter_right (isClosed_eq l.continuous_of_finiteDimensional continuous_const),
    cv.inter ((convex_singleton c).linear_preimage l),n+2,
    Fin.cons {z | l z ≤ c} (Fin.cons {z | c ≤ l z} S),?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact Or.inr ⟨l 1,l Complex.I,c,ne,by ext z; simp [formula z]⟩
    · exact Or.inr ⟨-l 1,-l Complex.I,-c,by simpa,by ext z; simp only [Fin.cons_succ,Fin.cons_zero,mem_ofPred_eq,formula z,neg_mul]; constructor <;> intro <;> linarith⟩
    · simpa using hs k
  · ext z
    simp [Fin.forall_fin_succ]
    grind

lemma sliceDim (Q : PlanarBlock n) (j : Fin n) (l : ℂ →ₗ[ℝ] ℝ)
    {x y : Cn n} (hx : x ∈ planarBlockSet Q) (hy : y ∈ planarBlockSet Q)
    (hne : l (x j) ≠ l (y j)) (c : ℝ) :
    ∃ d < planarBlockDim Q, ProductDim (planarBlockSet Q ∩ {z | l (z j) = c}) d := by
  let A : {D : Set ℂ // IsPlanarFactor D} := ⟨_,levelFactor (Q j).property l _ _ hne c⟩
  let B : PlanarBlock n := Function.update Q j A
  have bj : B j = A := Function.update_self _ _ _
  have other (i) (h : i ≠ j) : B i = Q i := Function.update_of_ne h _ _
  refine ⟨planarBlockDim B,?_,Or.inr ⟨B,?_,rfl⟩⟩
  · have lt : vectorSpan ℝ A.val < vectorSpan ℝ (Q j).val := by
      refine ⟨vectorSpan_mono ℝ inter_subset_left,fun bad => hne ?_⟩
      have k := spanLevel (D := A.val) l c (fun _ h => h.2)
        (bad (vsub_mem_vectorSpan ℝ (hx j) (hy j)))
      change l (x j - y j) = 0 at k
      exact sub_eq_zero.mp ((map_sub l _ _).symm.trans k)
    unfold planarBlockDim
    apply Finset.sum_lt_sum
    · intro i _
      by_cases e : i = j
      · rw [e,bj]; exact (Submodule.finrank_lt_finrank_of_lt lt).le
      · rw [other i e]
    · exact ⟨j,Finset.mem_univ _,by rw [bj]; exact Submodule.finrank_lt_finrank_of_lt lt⟩
  · ext z
    constructor
    · rintro ⟨hz,hc⟩ i
      by_cases e : i = j
      · rw [e,bj]; exact ⟨hz j,hc⟩
      · simpa [other i e] using hz i
    · intro hz
      have w := hz j
      rw [bj] at w
      refine ⟨fun i => ?_,w.2⟩
      by_cases e : i = j
      · exact e.symm ▸ (show z j ∈ (Q j).val from w.1)
      · simpa [other i e] using hz i

def splitCoord (j : Fin (n+1)) (r : ℂ ≃L[ℂ] ℂ) : Cn (n+1) ≃L[ℂ] Space n :=
  let e : Cn (n+1) ≃ₗ[ℂ] Space n :=
    { (Fin.insertNthEquiv (fun _ => ℂ) j).symm with
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  e.toContinuousLinearEquiv.trans (r.prodCongr (ContinuousLinearEquiv.refl ℂ _))

lemma splitImage (Q : PlanarBlock (n+1)) (j : Fin (n+1)) (r : ℂ ≃L[ℂ] ℂ) :
    splitCoord j r '' planarBlockSet Q =
    (r '' (Q j).val) ×ˢ {z : Cn n | ∀ i, z i ∈ (Q (j.succAbove i)).val} := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z j,hz j,rfl⟩,fun i => hz _⟩
  · rintro ⟨⟨z,hz,eq⟩,hw⟩
    refine ⟨j.insertNth z w.2,?_,?_⟩
    · unfold planarBlockSet
      simp [j.forall_iff_succAbove,hz,show ∀ i, w.2 i ∈ (Q (j.succAbove i)).val from hw]
    · refine Prod.ext ?_ (funext fun i => ?_)
      · change r (j.insertNth (α := fun _ => ℂ) z w.2 j) = w.1
        simpa using eq
      · change j.insertNth (α := fun _ => ℂ) z w.2 (j.succAbove i) = w.2 i
        simp

def Lifts (d : ℕ) {m : ℕ} (e : X → Cn m) (G : Modules O.ring) : Prop :=
  ∀ S : Set X, (∃ j < d, ProductDim (e '' S) j) →
    ∀ (U : Opens X) (p : ℕ) (s : Fin p → Sections G U),
      GeneratesOn G s S → SurjectsOn G s S

lemma inductionStep {m d : ℕ} (ih : ∀ j < d, CartanAt j true)
    (e : X → Cn m) (he : IsOpenEmbedding e)
    (chart : ∀ (U : Opens X) (f : U → ℂ), P.pred (U := U) f ↔
      ∃ g : Cn m → ℂ, HolomorphicOn g (e '' (U : Set X)) ∧ ∀ x : U, g (e x.val) = f x)
    (G : Modules O.ring) (hg : coherent G) (hk : ProductDim (e '' K) d)
    (lift : Lifts d e G) : Generated G K := by
  by_cases sub : (e '' K).Subsingleton
  · exact small hg.1 (fun _ ha _ hb => he.injective (sub (mem_image_of_mem e ha) (mem_image_of_mem e hb)))
  obtain ⟨Q,eq,dim⟩ := planar hk
  rw [eq] at sub
  obtain ⟨x,hx,y,hy,ne⟩ := Set.not_subsingleton_iff.mp sub
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  cases m with
  | zero => exact Fin.elim0 j
  | succ n =>
    obtain ⟨r,hr⟩ : ∃ r : ℂ ≃L[ℂ] ℂ, (r (x j)).re ≠ (r (y j)).re := by
      by_cases h : (x j).re = (y j).re
      · refine ⟨(LinearEquiv.smulOfNeZero ℂ ℂ Complex.I Complex.I_ne_zero).toContinuousLinearEquiv,?_⟩
        change (Complex.I * x j).re ≠ (Complex.I * y j).re
        simpa [Complex.mul_re] using (show (x j).im ≠ (y j).im from fun i => hj (Complex.ext h i))
      · exact ⟨ContinuousLinearEquiv.refl ℂ _,h⟩
    let l := Complex.reLm.comp (r.toLinearEquiv.toLinearMap.restrictScalars ℝ)
    let E := splitCoord j r ∘ e
    let f : X → ℝ := fun z => (E z).1.re
    have emb : IsOpenEmbedding E := (splitCoord j r).toHomeomorph.isOpenEmbedding.comp he
    have cut (c : ℝ) : ∃ k < d, ProductDim (e '' (K ∩ f ⁻¹' {c})) k := by
      obtain ⟨k,lt,hk'⟩ := sliceDim Q j l hx hy hr c
      refine ⟨k,lt.trans_le dim,?_⟩
      rw [← eq,← image_inter_preimage] at hk'
      exact hk'
    apply bySlabs hg.1 (he.isEmbedding.isCompact_iff.mpr (eq.symm ▸
      isCompact_pi_infinite (fun i => (Q i).property.1))) f
      (Complex.continuous_re.comp emb.continuous.fst)
    · intro c
      obtain ⟨k,lt,hk'⟩ := cut c
      exact (ih k lt e he O chart G hg _ hk').1
    · have img : E '' K = (r '' (Q j).val) ×ˢ
          {z : Cn n | ∀ i, z i ∈ (Q (j.succAbove i)).val} := by
        rw [← splitImage,← eq,image_image]; rfl
      exact joinSlabs hg E emb (chart_of_coordinates e he _ chart) _ _
        ((Q j).property.1.image r.continuous)
        ((Q j).property.2.1.linear_image (r.toLinearEquiv.toLinearMap.restrictScalars ℝ))
        (isCompact_pi_infinite fun i => (Q (j.succAbove i)).property.1) img
        (fun c => lift _ (cut c))

lemma generationZero : CartanAt 0 false := by
  intro m X e he P O chart G hg K hk
  exact ⟨small hg.1 fun _ ha _ hb => he.injective
    (zeroDim hk (mem_image_of_mem e ha) (mem_image_of_mem e hb)),by simp⟩

open CompactSections TopCat.Presheaf Opposite
open private stalk_apply from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompactSections

lemma liftGerm [T2Space X] [LocallyCompactSpace X] (hk : IsCompact K)
    {A B : AbSheaf X} (g : A ⟶ B)
    (surj : Function.Surjective ((globalSections (TopCat.of K)).map (pullMap K g)))
    (U : Opens X) (ku : K ⊆ U) (t : B.obj.obj (op U)) :
    ∃ (W : Opens X) (_ : K ⊆ W) (i : W ≤ U) (a : A.obj.obj (op W)),
      g.hom.app (op W) a = B.obj.map (homOfLE i).op t := by
  obtain ⟨b,hb,_⟩ := (comparison B K hk).2.1 U ku t
  obtain ⟨a,ha⟩ := surj b
  obtain ⟨V,kv,s,hs⟩ := (comparison A K hk).1 a
  have rep : Represents B K b V kv (g.hom.app (op V) s) := by
    intro x
    rw [← stalkFunctor_map_germ_apply V x.val (kv x.property) g.hom s,
      stalk_apply K g x,hs x]
    refine (stalkFunctor_map_germ_apply ⊤ x trivial (pullMap K g).hom a).trans ?_
    exact congrArg (fun z => (inverseImage K B).presheaf.germ ⊤ x trivial z) ha
  obtain ⟨W,kw,i,j,he⟩ := (comparison B K hk).2.2 b V kv _ U ku t rep hb
  refine ⟨W,kw,j.le,A.obj.map i.op s,?_⟩
  exact (AddCommGrpCat.comp_apply _ _ _).symm.trans
    ((congrArg (fun f : A.obj.obj (op V) ⟶ B.obj.obj (op W) => f s)
      (g.hom.naturality i.op)).trans ((AddCommGrpCat.comp_apply _ _ _).trans he))


set_option backward.isDefEq.respectTransparency false in
lemma shortOnCompact (S : ShortComplex (AbSheaf X))
    (hs : ∀ x ∈ K, (S.map (atPoint x)).ShortExact) :
    ∃ w : pullMap K S.f ≫ pullMap K S.g = 0,
      stalkShort (ShortComplex.mk _ _ w) := by
  have van (x : TopCat.of K) (a : (inverseImage K S.X₁).presheaf.stalk x) :
      (stalkFunctor AddCommGrpCat x).map (pullMap K S.g).hom
        ((stalkFunctor AddCommGrpCat x).map (pullMap K S.f).hom a) = 0 := by
    obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K S.X₁ x).hom).2 a
    rw [← stalk_apply,← stalk_apply]
    have eq := (ShortComplex.ab_exact_iff_function_exact _).mp (hs x.val x.property).exact
    exact (congrArg (fun u => (inverseImageStalk K S.X₃ x).hom u)
      ((eq _).mpr ⟨z,rfl⟩)).trans (map_zero (inverseImageStalk K S.X₃ x).hom.hom)
  have w : pullMap K S.f ≫ pullMap K S.g = 0 := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    apply ConcreteCategory.hom_ext
    intro a
    change (pullMap K S.g).hom.app (op V.unop) ((pullMap K S.f).hom.app (op V.unop) a) = 0
    apply section_ext (inverseImage K S.X₃) V.unop
    intro x hx
    rw [← stalkFunctor_map_germ_apply V.unop x hx (pullMap K S.g).hom,
      ← stalkFunctor_map_germ_apply V.unop x hx (pullMap K S.f).hom,van]
    exact (map_zero ((inverseImage K S.X₃).presheaf.germ V.unop x hx).hom).symm
  refine ⟨w,fun x => ?_⟩
  have h := hs x.val x.property
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr ?_)
    ((AddCommGrpCat.mono_iff_injective _).mpr ?_)
    ((AddCommGrpCat.epi_iff_surjective _).mpr ?_)
  · change ∀ b : (inverseImage K S.X₂).presheaf.stalk x,
      (stalkFunctor AddCommGrpCat x).map (pullMap K S.g).hom b = 0 →
      ∃ a, (stalkFunctor AddCommGrpCat x).map (pullMap K S.f).hom a = b
    intro b hb
    obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K S.X₂ x).hom).2 b
    obtain ⟨a,ha⟩ := (ShortComplex.ab_exact_iff _).mp h.exact z
      ((ConcreteCategory.bijective_of_isIso (inverseImageStalk K S.X₃ x).hom).1
        ((stalk_apply K S.g x z).trans (hb.trans (map_zero (inverseImageStalk K S.X₃ x).hom.hom).symm)))
    exact ⟨(inverseImageStalk K S.X₁ x).hom a,(stalk_apply K S.f x a).symm.trans
      (congrArg (fun u => (inverseImageStalk K S.X₂ x).hom u) ha)⟩
  · change Function.Injective ((stalkFunctor AddCommGrpCat x).map (pullMap K S.f).hom)
    intro a b
    obtain ⟨u,rfl⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K S.X₁ x).hom).2 a
    obtain ⟨v,rfl⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K S.X₁ x).hom).2 b
    rw [← stalk_apply,← stalk_apply]
    exact fun e => congrArg _ ((AddCommGrpCat.mono_iff_injective _).mp h.mono_f
      ((ConcreteCategory.bijective_of_isIso (inverseImageStalk K S.X₂ x).hom).1 e))
  · change Function.Surjective ((stalkFunctor AddCommGrpCat x).map (pullMap K S.g).hom)
    intro b
    obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K S.X₃ x).hom).2 b
    obtain ⟨a,ha⟩ := (AddCommGrpCat.epi_iff_surjective _).mp h.epi_g z
    exact ⟨(inverseImageStalk K S.X₂ x).hom a,(stalk_apply K S.g x a).symm.trans
      (congrArg (fun u => (inverseImageStalk K S.X₃ x).hom u) ha)⟩


theorem liftOnCompact [T2Space X] [LocallyCompactSpace X] (hk : IsCompact K)
    (S : ShortComplex (AbSheaf X)) (hs : ∀ x ∈ K, (S.map (atPoint x)).ShortExact)
    (hv : Subsingleton ((H (TopCat.of K) 1).obj (inverseImage K S.X₁)))
    (U : Opens X) (ku : K ⊆ U) (t : S.X₃.obj.obj (op U)) :
    ∃ (W : Opens X) (_ : K ⊆ W) (i : W ≤ U) (a : S.X₂.obj.obj (op W)),
      S.g.hom.app (op W) a = S.X₃.obj.map (homOfLE i).op t := by
  obtain ⟨w,h⟩ := shortOnCompact S hs
  exact liftGerm hk S.g (liftSections _ h hv) U ku t

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {p : ℕ} {U V W : Opens X}

def tuplesPre (R : Rings X) (p : ℕ) : X.Presheaf AddCommGrpCat where
  obj U := AddCommGrpCat.of (Vec R U.unop p)
  map f := AddCommGrpCat.ofHom
    { toFun := restrictTuple R f.unop.le
      map_zero' := by funext i; exact map_zero (R.obj.map f).hom
      map_add' := by intro a b; funext i; exact map_add (R.obj.map f).hom _ _ }
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro a
    exact funext fun i => rid (F := reg R) (a i)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    exact (rt (R := R) a f.unop.le g.unop.le).symm

def tuples (R : Rings X) (p : ℕ) : AbSheaf X :=
  ⟨tuplesPre R p,by
    apply (isSheaf_iff_isSheafUniqueGluing _).mpr
    intro ι D s h
    have a (j : Fin p) : ∃! t : Scalars R (iSup D), ∀ i,
        restrict (reg R) (le_iSup D i) t = s i j := by
      apply TopCat.Sheaf.existsUnique_gluing' (C := RingCat) R D (iSup D)
        (fun i => homOfLE (le_iSup D i)) le_rfl (fun i => s i j)
      exact fun i k => congrFun (h i k) j
    choose t ht using fun j => (a j).exists
    refine ⟨t,fun i => funext fun j => ht j i,?_⟩
    intro u hu
    exact funext fun j => (a j).unique (fun i => congrFun (hu i) j) (ht j)⟩

variable {B : AbSheaf X} (g : tuples R p ⟶ B)

def kernelPre : X.Presheaf AddCommGrpCat where
  obj U := AddCommGrpCat.of (g.hom.app U).hom.ker
  map {U V} f := AddCommGrpCat.ofHom
    { toFun := fun a => ⟨restrictTuple R f.unop.le a.val,by
        change g.hom.app V ((tuples R p).obj.map f a.val) = 0
        rw [← AddCommGrpCat.comp_apply,g.hom.naturality,AddCommGrpCat.comp_apply,
          show g.hom.app U a.val = 0 from a.property]
        exact map_zero (B.obj.map f).hom⟩
      map_zero' := by apply Subtype.ext; exact map_zero ((tuples R p).obj.map f).hom
      map_add' := by intro a b; apply Subtype.ext; exact map_add ((tuples R p).obj.map f).hom _ _ }
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    exact funext fun i => rid (F := reg R) (a.val i)
  map_comp f h := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (rt (R := R) a.val f.unop.le h.unop.le).symm

def kerSheaf : AbSheaf X :=
  ⟨kernelPre g,by
    apply (isSheaf_iff_isSheafUniqueGluing _).mpr
    intro ι D s h
    obtain ⟨a,ha,ua⟩ := TopCat.Sheaf.existsUnique_gluing (tuples R p) D
      (fun i => (s i).val) (fun i j => congrArg Subtype.val (h i j))
    have z : g.hom.app (op (iSup D)) a = 0 := by
      apply TopCat.Sheaf.eq_of_locally_eq' B D _ (Opens.leSupr D) le_rfl
      intro i
      rw [← AddCommGrpCat.comp_apply,← g.hom.naturality,AddCommGrpCat.comp_apply,ha i]
      exact (show g.hom.app (op (D i)) (s i).val = 0 from (s i).property).trans
        (map_zero (B.obj.map (Opens.leSupr D i).op).hom).symm
    exact ⟨⟨a,z⟩,fun i => Subtype.ext (ha i),fun b hb =>
      Subtype.ext (ua b.val fun i => congrArg Subtype.val (hb i))⟩⟩

def rowSequence : ShortComplex (AbSheaf X) :=
  ShortComplex.mk (X₁ := kerSheaf g)
    ⟨{ app := fun U => AddCommGrpCat.ofHom (g.hom.app U).hom.ker.subtype
       naturality := by intros; rfl }⟩ g (by
        apply CategoryTheory.Sheaf.hom_ext
        apply NatTrans.ext
        funext U
        apply ConcreteCategory.hom_ext
        intro a
        exact a.property)

lemma rowShort (x : X)
    (lift : ∀ U : Opens X, x ∈ U → ∀ b : B.obj.obj (op U),
      ∃ (V : Opens X) (i : V ≤ U), x ∈ V ∧
        ∃ a, g.hom.app (op V) a = B.obj.map (homOfLE i).op b) :
    ((rowSequence g).map (atPoint x)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr ?_)
    ((AddCommGrpCat.mono_iff_injective _).mpr ?_)
    ((AddCommGrpCat.epi_iff_surjective _).mpr ?_)
  · change ∀ b : (tuples R p).presheaf.stalk x,
      (stalkFunctor AddCommGrpCat x).map g.hom b = 0 →
      ∃ a, (stalkFunctor AddCommGrpCat x).map (rowSequence g).f.hom a = b
    intro b hb
    obtain ⟨D,hD,t,rfl⟩ := exists_germ_eq (tuples R p).obj b
    rw [stalkFunctor_map_germ_apply] at hb
    obtain ⟨W,hw,i,j,h⟩ := germ_eq B.obj x hD hD _ 0
      (hb.trans (map_zero (B.presheaf.germ D x hD).hom).symm)
    rw [← AddCommGrpCat.comp_apply,← g.hom.naturality,AddCommGrpCat.comp_apply] at h
    let s : (kerSheaf g).obj.obj (op W) :=
      ⟨(tuples R p).obj.map i.op t,h.trans (map_zero (B.obj.map j.op).hom)⟩
    refine ⟨germ (kerSheaf g).obj W x hw s,?_⟩
    refine (stalkFunctor_map_germ_apply W x hw (rowSequence g).f.hom s).trans ?_
    exact germ_res_apply (tuples R p).obj i x hw t
  · exact stalkFunctor_map_injective_of_app_injective
      (f := (rowSequence g).f.hom) (fun _ => Subtype.val_injective) x
  · change Function.Surjective ((stalkFunctor AddCommGrpCat x).map g.hom)
    intro z
    obtain ⟨D,hD,t,rfl⟩ := exists_germ_eq B.obj z
    obtain ⟨W,i,hw,a,ha⟩ := lift D hD t
    exact ⟨germ (tuples R p).obj W x hw a,by
      rw [stalkFunctor_map_germ_apply,ha,germ_res_apply]⟩

def ClosedKernel : Prop := ∀ (U : Opens X) (r : Scalars R U) (a : Vec R U p),
  g.hom.app (op U) a = 0 → g.hom.app (op U) (r • a) = 0

variable (cl : ClosedKernel g)

def kerSub (cl : ClosedKernel g) (U : Opens X) : Submodule (Scalars R U) (Vec R U p) :=
  { (g.hom.app (op U)).hom.ker with smul_mem' := fun r _ h => cl U r _ h }

def kerModule (cl : ClosedKernel g) : Modules R := by
  letI : ∀ U, Module (R.obj.obj U) ((kernelPre g).obj U) :=
    fun U => inferInstanceAs (Module (Scalars R U.unop) (kerSub g cl U.unop))
  exact ⟨PresheafOfModules.ofPresheaf (R := R.obj) (kernelPre g) (by
    intro U V f r a
    apply Subtype.ext
    funext i
    exact map_mul (R.obj.map f).hom r (a.val i)),(kerSheaf g).property⟩

lemma kernelComb (cl : ClosedKernel g) (s : Fin n → Sections (kerModule g cl) U)
    (h : V ≤ U) (a : Vec R V n) :
    (familyMap (kerModule g cl) s h a).val = mix (fun i => (s i).val) h a := by
  change (kerSub g cl V).subtype (∑ i, a i • restrict (kerModule g cl) h (s i)) = _
  rw [map_sum]
  rfl

lemma kerCoherent (cl : ClosedKernel g) (fg : locallyFG (kerModule g cl))
    (hr : coherent (reg R)) : coherent (kerModule g cl) := by
  refine ⟨fg,?_⟩
  intro U n s x hx
  let t : Fin n → Vec R U p := fun i => (s i).val
  obtain ⟨V,h,hv,m,b,zero,gen⟩ := simultaneous hr t Finset.univ x hx
  have eq (W : Opens X) (l : W ≤ U) (a : Vec R W n) :
      a ∈ relations (kerModule g cl) s l ↔ ∀ i ∈ Finset.univ, mix t l a i = 0 := by
    change familyMap (kerModule g cl) s l a = 0 ↔ _
    constructor
    · intro e i _
      unfold t; rw [← kernelComb g cl s,e]
      rfl
    · intro e
      apply Subtype.ext
      rw [kernelComb]
      exact funext fun i => e i (Finset.mem_univ _)
  refine ⟨V,h,hv,m,fun i => ⟨b i,(eq _ h _).mpr (zero i)⟩,?_⟩
  intro W k a
  exact gen W k a.val ((eq _ _ _).mp a.property)

def AnalyticChart {n : ℕ} (e : X → Cn n) (P : TopCat.LocalPredicate (fun _ : X => ℂ)) :=
  ∀ (U : Opens X) (f : U → ℂ), P.pred (U := U) f ↔
    ∃ g : Cn n → ℂ, HolomorphicOn g (e '' (U : Set X)) ∧ ∀ x : U, g (e x.val) = f x

inductive Single (a : OpenPartialHomeomorph X (Cn n)) :
    ∀ m, OpenPartialHomeomorph X (Cn m) → Prop
  | self : Single a n a

def atlas [Nonempty X] (e : X → Cn n) (he : IsOpenEmbedding e) : ComplexAtlas X where
  hausdorff := he.isEmbedding.t2Space
  charts := Single (he.toOpenPartialHomeomorph e)
  cover x := ⟨n,_,Single.self,trivial⟩
  change := by
    intro i j a b ha hb
    change Single _ _ a at ha
    change Single _ _ b at hb
    cases ha
    cases hb
    let d := he.toOpenPartialHomeomorph e
    apply (holomorphicMapIff (d.continuousOn_symm.isOpen_inter_preimage d.open_target d.open_source)).mpr
    exact differentiableOn_id.congr (fun z hz => d.right_inv hz.1)

lemma atlasChart [Nonempty X] (e : X → Cn n) (he : IsOpenEmbedding e) :
    AnalyticChart e (holomorphicPredicate (atlas e he)) := by
  intro U f
  constructor
  · intro h
    let a : U → Cn n := fun x => e x.val
    let g := Function.extend a f 0
    have eg : ∀ x : U, g (e x.val) = f x :=
      fun x => (he.injective.comp Subtype.val_injective).extend_apply f 0 x
    refine ⟨g,(holomorphicIff (he.isOpenMap _ U.isOpen)).mpr ?_,eg⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨b,⟨r,c,hc⟩,V,hv,hb⟩ := h ⟨x,hx⟩ n _ Single.self trivial
    have hxr : e x ∈ polydisc (e x) r := fun j => by simpa using r.property j
    apply DifferentiableAt.differentiableWithinAt
    refine ((Power.base hc).df hxr).1.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [(he.isOpenMap _ (U.isOpen.inter V.isOpen)).mem_nhds
      (mem_image_of_mem e (show x ∈ (U : Set X) ∩ V from ⟨hx,hv⟩))] with z hz
    obtain ⟨y,⟨hy,hy'⟩,rfl⟩ := hz
    exact (eg ⟨y,hy⟩).trans (hb ⟨y,hy⟩ hy')
  · rintro ⟨g,hg,eg⟩ x m d hd _
    change Single (he.toOpenPartialHomeomorph e) _ d at hd
    cases hd
    obtain ⟨r,_,c,hc⟩ := hg _ (mem_image_of_mem e x.property)
    exact ⟨g,⟨r,c,hc⟩,⊤,trivial,fun y _ => (eg y).symm⟩

lemma chartCoherent [Nonempty X] (e : X → Cn n) (he : IsOpenEmbedding e)
    (ho : AnalyticChart e P) (O : FunctionRingSheaf P) : coherent (reg O.ring) := by
  let A : HolomorphicRingSheaf (atlas e he) :=
    { O with image := fun U f => (O.image U f).trans ((ho U f).trans (atlasChart e he U f).symm) }
  exact Oka.okaManifold A

abbrev domain (U : Opens X) := TopCat.of U

def big (U : Opens X) (V : Opens (domain U)) : Opens X :=
  ⟨Subtype.val '' (V : Set U),U.isOpen.isOpenMap_subtype_val _ V.isOpen⟩

lemma inside (U : Opens X) (V : Opens (domain U)) : big U V ≤ U := by
  rintro _ ⟨y,_,rfl⟩
  exact y.property

lemma push {D E : Opens (domain U)} (h : D ≤ E) : big U D ≤ big U E :=
  image_mono h

lemma shrinkOpen {D : Opens (domain U)} (i : V ≤ big U D) :
    ∃ E : Opens (domain U), E ≤ D ∧ big U E = V := by
  refine ⟨⟨Subtype.val ⁻¹' (V : Set X),V.isOpen.preimage continuous_subtype_val⟩,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,eq⟩ := i hx
    exact (show y = x from Subtype.ext eq) ▸ hy
  · ext x
    constructor
    · rintro ⟨y,h,rfl⟩
      exact h
    · intro h
      exact ⟨⟨x,inside _ _ (i h)⟩,h,rfl⟩

lemma down {D : Opens (domain U)} {x : domain U} (hx : x.val ∈ big U D) : x ∈ D := by
  obtain ⟨y,hy,eq⟩ := hx
  exact (show y = x from Subtype.ext eq) ▸ hy

abbrev onDomain (R : Rings X) (U : Opens X) : Rings (domain U) :=
  (U.sheafRestrict (C := RingCat)).obj R

abbrev abDomain (F : Modules R) (U : Opens X) : AbSheaf (domain U) :=
  (U.sheafRestrict (C := AddCommGrpCat)).obj (underlying F)

def rowMap (s : Fin p → Sections F U) : tuples (onDomain R U) p ⟶ abDomain F U :=
  ⟨{ app := fun V => AddCommGrpCat.ofHom (familyMap F s (inside U V.unop)).toAddMonoidHom
     naturality := by
       intro D E i
       apply ConcreteCategory.hom_ext
       intro a
       exact (familyMap_restrict F s (inside U D.unop) (push i.unop.le) a).symm }⟩

lemma rowClosed (s : Fin p → Sections F U) : ClosedKernel (rowMap s) := by
  intro D r a h
  change Scalars R (big U D) at r
  change Vec R (big U D) p at a
  change familyMap F s (inside U D) a = 0 at h
  change familyMap F s (inside U D) (r • a) = 0
  rw [map_smul,h,smul_zero]

lemma rowFG (s : Fin p → Sections F U) (hf : coherent F) :
    locallyFG (kerModule (rowMap s) (rowClosed s)) := by
  intro x
  obtain ⟨V,h,hx,n,b,gen⟩ := hf.2 U p s x.val x.property
  obtain ⟨D,_,rfl⟩ := shrinkOpen (D := ⊤) (U := U)
    (show V ≤ big U ⊤ from fun y hy => ⟨⟨y,h hy⟩,trivial,rfl⟩)
  let t : Fin n → Sections (kerModule (rowMap s) (rowClosed s)) D :=
    fun i => ⟨(b i).val,(b i).property⟩
  refine ⟨D,down hx,n,t,?_⟩
  intro E i a y hy
  obtain ⟨W,k,hw,c,hc⟩ := gen (big U E) (push i) ⟨a.val,a.property⟩ y.val ⟨y,hy,rfl⟩
  obtain ⟨Z,l,rfl⟩ := shrinkOpen k
  refine ⟨Z,l,down hw,c,?_⟩
  apply Subtype.ext
  rw [kernelComb]
  exact hc

lemma rowShortAt {s : Fin p → Sections F U} (hs : GeneratesOn F s K)
    (x : domain U) (hx : x.val ∈ K) :
    ((rowSequence (rowMap s)).map (atPoint x)).ShortExact := by
  apply rowShort
  intro D hd b
  obtain ⟨W,k,hw,a,ha⟩ := hs.2 (big U D) (inside U D) b x.val hx ⟨x,hd,rfl⟩
  obtain ⟨E,l,rfl⟩ := shrinkOpen k
  exact ⟨E,l,down hw,a,ha⟩

def upPoint {D : Opens (domain U)} (x : D) : big U D := ⟨x.val.val,x.val,x.property,rfl⟩

lemma upSurj (D : Opens (domain U)) : Function.Surjective (upPoint (D := D)) := by
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

def embedding (e : X → Cn n) (U : Opens X) : domain U → Cn n := e ∘ Subtype.val

lemma embOpen {e : X → Cn n} (he : IsOpenEmbedding e) (U : Opens X) :
    IsOpenEmbedding (embedding e U) :=
  he.comp U.isOpen.isOpenEmbedding_subtypeVal

def localO [Nonempty (domain U)] (e : X → Cn n) (he : IsOpenEmbedding e)
    (ho : AnalyticChart e P) (O : FunctionRingSheaf P) :
    HolomorphicRingSheaf (atlas (embedding e U) (embOpen he U)) where
  ring := onDomain O.ring U
  eval D := RingHom.pi fun x => value O (upPoint x)
  inj D := by
    intro a b h
    apply O.inj (big U D)
    funext x
    obtain ⟨y,rfl⟩ := upSurj D x
    exact congrFun h y
  res i s x := O.res (homOfLE (push i.le)) s (upPoint x)
  image D f := by
    rw [atlasChart _ _ D f]
    have eq : embedding e U '' (D : Set (domain U)) = e '' (big U D : Set X) :=
      (image_image e Subtype.val _).symm
    rw [eq]
    constructor
    · rintro ⟨s,rfl⟩
      obtain ⟨g,hg,h⟩ := (ho (big U D) _).mp ((O.image _ _).mp ⟨s,rfl⟩)
      exact ⟨g,hg,fun x => h (upPoint x)⟩
    · rintro ⟨g,hg,h⟩
      obtain ⟨s,hs⟩ := (O.image (big U D) (fun x => g (e x.val))).mpr
        ((ho _ _).mpr ⟨g,hg,fun _ => rfl⟩)
      exact ⟨s,funext fun x => (congrFun hs (upPoint x)).trans (h x)⟩

lemma compactProduct {d : ℕ} {A : Set (Cn n)} (h : ProductDim A d) : IsCompact A := by
  obtain ⟨Q,rfl,_⟩ := planar h
  exact isCompact_pi_infinite fun j => (Q j).property.1

lemma liftRow {d : ℕ} (ih : CartanAt d true)
    (e : X → Cn n) (he : IsOpenEmbedding e) (ho : AnalyticChart e P)
    {G : Modules O.ring} (hg : coherent G) (hk : ProductDim (e '' K) d)
    {s : Fin p → Sections G U} (hs : GeneratesOn G s K) :
    SurjectsOn G s K := by
  apply surjectsOn_of_single _ hs.1
  intro V kv t
  rcases K.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · refine ⟨⊥,bot_le,bot_le,empty_subset _,0,?_⟩
    apply section_ext (underlying G) ⊥
    intro y hy
    exact False.elim hy
  letI : Nonempty (domain U) := ⟨⟨x,hs.1 hx⟩⟩
  let L : Set (domain U) := Subtype.val ⁻¹' K
  let r := embedding e U
  have hr := embOpen he U
  letI : T2Space (domain U) := hr.isEmbedding.t2Space
  letI : LocallyCompactSpace (domain U) := hr.locallyCompactSpace
  have eq : r '' L = e '' K := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hs.1 hy⟩,hy,rfl⟩
  have hL : ProductDim (r '' L) d := eq.symm ▸ hk
  have cL := hr.isEmbedding.isCompact_iff.mpr (compactProduct hL)
  let A := localO (U := U) e he ho O
  have coh := kerCoherent (rowMap s) (rowClosed s) (rowFG s hg) (Oka.okaManifold A)
  have van := (ih r hr A (atlasChart r hr) _ coh L hL).2 rfl 1 Nat.one_pos
  let D : Opens (domain U) := ⟨Subtype.val ⁻¹' (V : Set X),V.isOpen.preimage continuous_subtype_val⟩
  have dv : big U D ≤ V := by
    rintro _ ⟨y,hy,rfl⟩
    exact hy
  have ld : L ⊆ D := fun _ h => kv h
  obtain ⟨E,leD,i,a,ha⟩ := liftOnCompact cL (rowSequence (rowMap s))
    (fun y hy => rowShortAt hs y hy) van D ld (restrict G dv t)
  refine ⟨big U E,inside U E,(push i).trans dv,fun y hy =>
    ⟨⟨y,hs.1 hy⟩,leD (show (⟨y,hs.1 hy⟩ : domain U) ∈ L from hy),rfl⟩,a,?_⟩
  exact ha.trans (rr (F := G) dv (push i) t)

theorem generation : statement := by
  intro d ih m X e he P O ho G hg K hk
  refine ⟨inductionStep ih e he ho G hg hk ?_,by simp⟩
  rintro S ⟨j,lt,hj⟩ U p s hs
  exact liftRow (ih j lt) e he ho hg hj hs

end FourVolumes.AN05.BlockGenerators
