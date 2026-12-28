import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMorseFilter
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFiltrationRanks
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.MorseInequalities
open SmoothManifolds ModelData MorseData FiltrationRanks MorseFilter SlabHomology
open CategoryTheory P202Specs.RelativeSingularChains Filter Topology Set
open private gap cont from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMorseFilter
universe u v
variable (K : Type u) [Field K] {n : ℕ} {a : ModelKind} {M : Type v}
  [TopologicalSpace M] {S : Manifold n a M} {f : M → ℝ}

/-- A finite sequence of pairs from A to the whole manifold with prescribed index counts. -/
private def Chain (n : ℕ) (A : Set M) (m : ℕ → ℕ) : Prop :=
  ∃ (l : ℕ) (X : ℕ → TopCat.{v}) (P : ℕ → Pair.{v}) (t : ℕ → Option ℕ),
    Nonempty (TopCat.of A ≅ X 0) ∧ X l = TopCat.of M ∧
    (∀ i < l, Nonempty ((P i).sub ≅ X i) ∧ Nonempty ((P i).space ≅ X (i+1)) ∧
      Step K n (P i) (t i)) ∧ counts t l = m

private def push {α : Type*} (x : α) (y : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => y i

private lemma prepend {A B : Set M} {m : ℕ → ℕ} {t : Option ℕ}
    (ab : A ⊆ B) (s : Step K n (regionPair A B) t) (h : Chain K n B m) :
    Chain K n A (fun j => m j + countStep t j) := by
  obtain ⟨l,X,P,c,⟨e⟩,hl,hs,rfl⟩ := h
  let g : {x : B // x.val ∈ A} ≃ₜ A :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,ab x.property⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_inclusion ab).subtype_mk _ }
  refine ⟨l+1,push (TopCat.of A) X,push (regionPair A B) P,push t c,
    ⟨Iso.refl _⟩,hl,?_,?_⟩
  · rintro (_|i) hi
    · exact ⟨⟨TopCat.isoOfHomeo g⟩,⟨e⟩,s⟩
    · exact hs i (Nat.lt_of_succ_lt_succ hi)
  · funext j
    unfold counts
    rw [Finset.sum_range_succ']
    rfl

private lemma uniqueIndex {p : M} {i j : ℕ} (hi : HasIndex S f p i)
    (hj : HasIndex S f p j) : i = j := by
  obtain ⟨c,g,_,⟨hc,rfl⟩,rfl⟩ := hi
  obtain ⟨d,h,_,⟨hd,rfl⟩,rfl⟩ := hj
  exact (Hessian.change S f p c d g h hd hc.1).2.2.1

private lemma indexBound {p : M} {i : ℕ} (hi : HasIndex S f p i) : i ≤ n := by
  obtain ⟨_,_,H,_,rfl⟩ := hi
  obtain ⟨V,he,_⟩ := (Morse.negativeIndex_isGreatest H).1
  change Morse.negativeIndex H ≤ n
  rw [← he]
  simpa [ModelData.Euclidean] using V.finrank_le

variable [CompactSpace M]

/-- Choose the radius before constructing the filtration, so every smaller
critical slab satisfies the field homology calculation. -/
private lemma radius (hm : IsMorse S f) (hb : boundary S = ∅) (hs : Separated S f)
    (p : M) : ∃ d : ℝ, 0 < d ∧ ∀ i, HasIndex S f p i →
    ∀ r : ℝ, 0 < r → r < d →
      Step K n (regionPair (sublevel f (f p - r)) (sublevel f (f p + r))) (some i) := by
  by_cases hp : IsCritical S f p
  · obtain ⟨i,hi⟩ : ∃ i, HasIndex S f p i := by
      obtain ⟨c,g,H,h,_⟩ := hm.2 p hp
      exact ⟨_,c,g,H,h,rfl⟩
    have cf := cont hm.1
    obtain ⟨δ,hδ,hgap⟩ := gap (hs.1.sdiff (t := {p})).isCompact
      (cf.sub (continuous_const (y := f p))).abs (by
        intro x hx
        exact abs_pos.mpr (sub_ne_zero.mpr fun e => hx.2 (hs.2 hx.1 hp e)))
    have h := SlabHomology.critical K S f p (δ/2) hm.1 (hm.2 p hp) hi (by positivity)
      ((isClosed_Icc.preimage cf).isCompact) (by
        intro z hz
        refine ⟨by simp [hb],fun hc => ?_⟩
        by_contra ne
        have hg : δ ≤ |f z - f p| := hgap z ⟨hc,ne⟩
        have lt : |f z - f p| < δ := abs_lt.mpr
          ⟨by linarith [hz.1],by linarith [hz.2]⟩
        exact lt.not_ge hg)
    obtain ⟨d,hd,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    refine ⟨d,hd,?_⟩
    intro j hj r hr rd k
    obtain ⟨yes,no⟩ := (small (show r ∈ Ioo 0 d from ⟨hr,rd⟩)).2.2
      ((isClosed_le cf continuous_const).isCompact) k
    rw [uniqueIndex hj hi]
    exact ⟨fun e => ⟨Option.some.inj e ▸ indexBound hi,yes (Option.some.inj e).symm⟩,
      fun e => ModuleCat.subsingleton_of_isZero (no (fun eq => e (congrArg some eq.symm)))⟩
  · refine ⟨1,one_pos,?_⟩
    rintro i ⟨c,g,H,h,_⟩
    exact (hp ⟨c,g,h.1⟩).elim

private lemma regularPrepend (hm : IsMorse S f) (hb : boundary S = ∅)
    {l r : ℝ} {m : ℕ → ℕ} (lr : l < r)
    (free : ∀ x ∈ slab f l r, ¬ IsCritical S f x)
    (h : Chain K n (sublevel f r) m) : Chain K n (sublevel f l) m := by
  have z := SlabHomology.interior K S f l r (by simp [hb]) lr hm.1
    ((isClosed_Icc.preimage (cont hm.1)).isCompact) free
  have s : Step K n (regionPair (sublevel f l) (sublevel f r)) none :=
    fun j => ⟨by simp,fun _ => ModuleCat.subsingleton_of_isZero (z j)⟩
  simpa [countStep] using prepend K (A := sublevel f l) (fun x hx => le_trans hx lr.le) s h

private def tally (S : Manifold n a M) (f : M → ℝ) (L : List (M × ℕ)) (j : ℕ) :=
  {x | x ∈ L.map Prod.fst ∧ HasIndex S f x j}.ncard

omit [CompactSpace M] in
private lemma tallyCons {p : M} {i : ℕ} {L : List (M × ℕ)}
    (hp : p ∉ L.map Prod.fst) (hi : HasIndex S f p i) :
    tally S f ((p,i)::L) = fun j => tally S f L j + countStep (some i) j := by
  funext j
  unfold tally
  simp only [List.map_cons, List.mem_cons, countStep, Option.some.injEq]
  let A := {x | x ∈ L.map Prod.fst ∧ HasIndex S f x j}
  have fin : A.Finite := (L.map Prod.fst).finite_toSet.subset fun _ hx => hx.1
  by_cases e : i = j
  · have hj : HasIndex S f p j := e ▸ hi
    have eq : {x | (x = p ∨ x ∈ L.map Prod.fst) ∧ HasIndex S f x j} = insert p A := by
      ext x
      by_cases hx : x = p <;> simp [hx,A,hj]
    rw [eq, ncard_insert_of_notMem (fun h => hp h.1) fin, ite_eq_left e]
  · have hj : ¬ HasIndex S f p j := fun h => e (uniqueIndex hi h)
    have eq : {x | (x = p ∨ x ∈ L.map Prod.fst) ∧ HasIndex S f x j} = A := by
      ext x
      by_cases hx : x = p <;> simp [hx,A,hj]
    rw [eq,ite_eq_right e,Nat.add_zero]

/-- Work backwards, prepending the critical change and then its regular approach. -/
private lemma assemble (hm : IsMorse S f) (hb : boundary S = ∅)
    {bound : M → ℝ} (small : ∀ p i, HasIndex S f p i →
      ∀ r : ℝ, 0 < r → r < bound p →
        Step K n (regionPair (sublevel f (f p - r)) (sublevel f (f p + r))) (some i))
    {l b : ℝ} (top : sublevel f b = univ) {L : List (M × ℕ)}
    (steps : Steps S f bound b l L) (nd : (L.map Prod.fst).Nodup) :
    Chain K n (sublevel f l) (tally S f L) := by
  induction steps with
  | finish lt _ _ free =>
    apply regularPrepend K hm hb lt free
    rw [top]
    refine ⟨0,fun _ => TopCat.of M,fun _ => regionPair (∅ : Set M) univ,fun _ => none,
      ⟨TopCat.isoOfHomeo (Homeomorph.Set.univ M)⟩,rfl,by simp,?_⟩
    ext j
    simp [counts,tally]
  | @next l p i r tail pos sm lt _ _ _ free _ hi _ _ ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rw [tallyCons nd.1 hi]
    apply regularPrepend K hm hb lt free
    exact prepend K (fun x hx => le_trans hx (by linarith : f p - r ≤ f p + r))
      (small p i hi r pos sm) (ih nd.2)

omit [CompactSpace M] in
private lemma indexedCritical {p : M} {j : ℕ} (h : HasIndex S f p j) :
    IsCritical S f p := by
  obtain ⟨c,g,_,h,_⟩ := h
  exact ⟨c,g,h.1⟩

private lemma separatedChain (hm : IsMorse S f) (hb : boundary S = ∅)
    (hs : Separated S f) : Chain K n (∅ : Set M) (criticalCount S f) := by
  let W : HandleData.Closed n :=
    { X := M, kind := a, smooth := S, closed := ⟨inferInstance,hb⟩ }
  obtain ⟨l,b,bot,top,_,_,_,fil⟩ := closedFiltration W f hm hs
  choose d hd good using radius K hm hb hs
  obtain ⟨L,nd,mem,st⟩ := fil d (fun p _ => hd p)
  have h := assemble K hm hb good top st nd
  have eq : tally S f L = criticalCount S f := by
    funext j
    have e : {x | x ∈ L.map Prod.fst ∧ HasIndex S f x j} = {x | HasIndex S f x j} := by
      ext x
      exact ⟨fun hx => hx.2,fun hx => ⟨(mem x).mpr (indexedCritical hx),hx⟩⟩
    unfold tally
    rw [e]
    rfl
  change sublevel f l = ∅ at bot
  rwa [bot,eq] at h

private lemma eulerSign (m : ℕ → ℕ) (n : ℕ) :
    eulerSum m n = (-1 : ℤ)^n * signedSum m n := by
  unfold eulerSum signedSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [← mul_assoc, ← pow_add, show n + (n-j) = j + 2*(n-j) by omega,
    pow_add, pow_mul]
  simp

/-- Strong and weak Morse inequalities for arbitrary field coefficients. -/
theorem inequalities : inequalitiesType.{u,v} := by
  intro K _ n a M _ _ S f hb hm
  obtain ⟨fin,sep⟩ := (Differential.morseGeneric S hb).2.2 ⟨f,hm.1⟩ hm
  obtain ⟨g,_,hg,inj,same,idx⟩ := sep univ Filter.univ_mem
  have hs : Separated S g.val := ⟨fin.subset (fun x hx => (same x).mp hx),inj⟩
  have eq : criticalCount S g.val = criticalCount S f := by
    funext j
    have e : {x | HasIndex S g.val x j} = {x | HasIndex S f x j} :=
      Set.ext fun x => idx x j
    change Nat.card ↥{x | HasIndex S g.val x j} = _
    rw [e]
    rfl
  have h := separatedChain K hg hb hs
  rw [eq] at h
  obtain ⟨l,X,P,t,⟨e⟩,last,steps,count⟩ := h
  have empty : IsEmpty (X 0) := ⟨fun x => (e.inv x).property⟩
  obtain ⟨finite,_,_,Q,_,zero,coeff,alt⟩ := ranks K n l X P t empty steps
  have lastFin := finite l le_rfl
  rw [last] at lastFin
  rw [count,last] at coeff alt
  have diff (r : ℕ) : signedSum (criticalCount S f) r - signedSum (b K (TopCat.of M)) r =
      Q.coeff r := by
    simpa only [signedSum,mul_sub,Finset.sum_sub_distrib] using alt r
  have equality := sub_eq_zero.mp ((diff n).trans (by rw [zero n le_rfl,Nat.cast_zero]))
  refine ⟨fun j => ⟨fin.subset (fun _ hx => indexedCritical hx),lastFin j⟩,
    ⟨Q,zero,coeff⟩,?_,?_,equality,?_⟩
  · intro j
    exact (coeff j).symm ▸ (by omega)
  · intro r _
    exact sub_nonneg.mp ((diff r).symm ▸ (Int.natCast_nonneg (Q.coeff r)))
  · rw [eulerSign,eulerSign,equality]

end JointTopology.MorseInequalities
