import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MargolisQuotient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MargolisCore
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP05.MargolisLine
open MargolisLineSpec Cartan Resolution Exterior Periodic Restriction
open UniversalHomologySpec MilnorConvolutionSpec MilnorConvolution
open MilnorSpec (tower)
open scoped Classical
open private eval_zero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MargolisCore
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {p : ℕ} {A : Steenrod p} {S : Set (Op p)} {x : Op p} {r : ℕ}

def Selected {p : ℕ} := @MargolisQuotientSpec.choice p

theorem exists_selected {p : ℕ} (hp : p.Prime) {A : Steenrod p} {S : Set (Op p)} (h : FiniteHopf A S)
    (hn : ∃ i ∈ S, 0 < i.1) : ∃ x r, Selected A S x r := by
  have : Fact p.Prime := ⟨hp⟩
  let P := fun t => ∃ i ∈ S, t ∈ i.2.val.1 ∨ t ∈ i.2.val.2
  have hex : ∃ t, P t := by
    obtain ⟨i,hi,hd⟩ := hn
    by_contra he
    have e : i = oneOp p := Profile.op_ext _ _ (Prod.ext
      (List.eq_nil_iff_forall_not_mem.mpr fun t ht => he ⟨t,i,hi,.inl ht⟩)
      (List.eq_nil_iff_forall_not_mem.mpr fun t ht => he ⟨t,i,hi,.inr ht⟩))
    exact hd.ne' (congrArg Sigma.fst e)
  let t := Nat.find hex
  have lo (i) (hi : i ∈ S) : (∀ u ∈ i.2.val.1, t ≤ u) ∧ (∀ k ∈ i.2.val.2, t ≤ k) :=
    ⟨fun _ hu => Nat.find_min' hex ⟨i,hi,.inl hu⟩,fun _ hk => Nat.find_min' hex ⟨i,hi,.inr hk⟩⟩
  by_cases ht : ∃ i ∈ S, t ∈ i.2.val.1
  · obtain ⟨i,hi,ht⟩ := ht
    have pos := i.2.property.1 t ht
    obtain ⟨j,hj,hm⟩ := h.1.toFinset.exists_max_image (fun i : Op p => i.2.val.1.count t) ⟨i,by simpa⟩
    replace hj : j ∈ S := by simpa using hj
    have ub (k) (hk : k ∈ S) : k.2.val.1.count t ≤ j.2.val.1.count t :=
      hm k (by simpa using hk)
    let s := Nat.log p (j.2.val.1.count t)
    obtain ⟨b,hb,_⟩ := Profile.repr_power (p := p) t s pos
    refine ⟨b,p,h.2.2.2 j hj b ?_ ?_,.inr ⟨t,s,pos,hb,rfl,fun k hk =>
      ⟨(lo k hk).1,(lo k hk).2,(ub k hk).trans_lt (Nat.lt_pow_succ_log_self hp.one_lt _)⟩⟩⟩
    · rw [hb]
      exact List.replicate_sublist_iff.mpr (Nat.pow_log_le_self _ (ne_of_gt
        ((List.count_pos_iff.mpr ht).trans_le (ub i hi))))
    · rw [hb]; exact List.nil_sublist _
  · obtain ⟨i,hi,hu⟩ := Nat.find_spec hex
    have hv : t ∈ i.2.val.2 := hu.resolve_left fun e => ht ⟨i,hi,e⟩
    have h2 : p ≠ 2 := fun e => by rw [i.2.property.2.2.2.1 e] at hv; contradiction
    let b : Op p := ⟨_,([],[t]),by simp,by simp,by simp,fun e => (h2 e).elim,rfl⟩
    exact ⟨b,2,h.2.2.2 i hi b (List.nil_sublist _) (List.singleton_sublist.mpr hv),
      .inl ⟨t,h2,rfl,rfl,fun k hk => ⟨fun u hu => lt_of_le_of_ne ((lo k hk).1 u hu)
        (fun e => ht ⟨k,hk,e.symm ▸ hu⟩),(lo k hk).2⟩⟩⟩


namespace Selected
variable [Fact p.Prime]

theorem pos (h : Selected A S x r) : 0 < x.1 := by
  by_contra! hn
  have e : x.2.val = ([],[]) := congrArg (fun i : Op p => i.2.val)
    (op_zero Fact.out x (by omega))
  rcases h.2 with ⟨j,_,hx,_⟩ | ⟨t,s,_,hx,_⟩
  · simp [hx] at e
  · have := congrArg (fun z : List ℕ × List ℕ => z.1.length) (hx.symm.trans e)
    simp [(Fact.out : p.Prime).ne_zero] at this

/-- Every proper nonempty prefix of the selected tower is a scaled tower at a missing polynomial index. -/
theorem cuts (h : Selected A S x r) :
    ∃ w, ev x = delta p w ∧ ∀ a b : Word, w = a ++ b → a ≠ [] → b ≠ [] →
      ∃ l : Op p, ev l = delta p a ∧ l ∉ S := by
  have hp : p.Prime := Fact.out
  have aux (t s : ℕ) (m : ℕ) (lo : ∀ i ∈ S, ∀ u ∈ i.2.val.1, m ≤ u)
      (a b : Word) (e : (tower p t).map (p^s * ·) = a ++ b) (ha : a ≠ []) (hb : t-b.length < m) :
      ∃ l : Op p, ev l = delta p a ∧ l ∉ S := by
    have hlen := congrArg List.length e
    simp only [List.length_map,Milnor.Pair.tower_len,List.length_append] at hlen
    have hl := List.length_pos_iff.mpr ha

    have he : (tower p t).map (p^s * ·) =
        (tower p (t-b.length)).map (p^(s+b.length) * ·) ++ (tower p b.length).map (p^s * ·) := by
      have cut := congrArg (List.map (p^s * ·)) (Milnor.Pair.cut p t b.length (by omega))
      simpa [Milnor.Pair.high,List.map_map,Function.comp_def,pow_add,mul_assoc] using cut.symm
    have ea := (List.append_inj (e.symm.trans he) (by simp [Milnor.Pair.tower_len];omega)).1
    obtain ⟨i,hi,hi'⟩ := Profile.repr_power (p := p) (t-b.length) (s+b.length) (by omega)
    refine ⟨i,hi'.trans (by rw [← ea]),fun hm => ?_⟩
    have := lo i hm (t-b.length) (by rw [hi]; simp [hp.ne_zero])
    omega
  rcases h.2 with ⟨j,h2,hx,_,lo⟩ | ⟨t,s,ht,hx,_,lo⟩
  · refine ⟨tower p j ++ [0],?_,?_⟩
    · unfold ev test
      rw [hx]
      change C p (U p) (C p (T p j) (U p)) = T p j
      rw [right_unit _ (fun e => (h2 e).elim),left_unit _ (fun e => (h2 e).elim)]
    intro a b e ha hb
    cases b using List.reverseRecOn with
    | nil => contradiction
    | append_singleton b k =>
      rw [← List.append_assoc] at e
      have ea := List.append_inj_left' e rfl
      have len := congrArg List.length ea
      simp [Milnor.Pair.tower_len] at len
      have := List.length_pos_iff.mpr ha
      exact aux j 0 (j+1) (fun i hi => (lo i hi).1) a b
        (by simpa using ea) ha (by omega)
  · obtain ⟨i,hi,he⟩ := Profile.repr_power (p := p) t s ht
    rw [← Profile.op_ext i x (hi.trans hx.symm)]
    exact ⟨_,he,fun a b e ha hb => aux t s t (fun i hi => (lo i hi).1) a b e ha (by
      have := List.length_pos_iff.mpr hb; omega)⟩


/-- The prefix calculation allows an arbitrary right factor in the full algebra. -/
theorem primitive (h : Selected A S x r) {i : Op p} (hi : i ∈ S) (hn : i ≠ oneOp p)
    (v : Alg p) : A.mul (basis p i) v x = v (oneOp p) * basis p i x := by
  obtain ⟨w,hw,cut⟩ := h.cuts
  apply by_words A ((Finsupp.lapply x).comp (A.mul (basis p i)))
    ((Finsupp.lapply (oneOp p)).smulRight (basis p i x)) _ v
  intro b hb
  change A.mul (basis p i) (A.word b) x = A.word b (oneOp p) * basis p i x
  have unit (a : Word) (ha : valid p a) : A.word a (oneOp p) = delta p [] a := by
    rw [A.pairing _ ha]; exact congrFun one_ev _
  rw [unit b hb]
  by_cases eb : b = []
  · subst b
    have e : A.mul (basis p i) (A.word []) = basis p i := by
      apply by_words A (A.mul.flip (A.word [])) LinearMap.id _ _
      intro a ha
      exact (A.composite a [] (by simpa using ha)).trans (by simp)
    rw [e]; simp [delta]
  rw [show delta p [] b = 0 from ite_eq_right eb,zero_mul]
  let L := (Finsupp.lapply x : Alg p →ₗ[ZMod p] ZMod p).comp (A.mul.flip (A.word b))
  have aux (a : Word) (ha : valid p a) : L (A.word a) = delta p w (a++b) := by
    have hv : valid p (a++b) := fun e => by simp [ha e,hb e]
    change A.mul (A.word a) (A.word b) x = _
    rw [A.composite _ _ hv,A.pairing _ hv]
    exact congrFun hw _
  by_cases he : ∃ a, w = a ++ b
  · obtain ⟨a,ha⟩ := he
    obtain ⟨l,hl,ne⟩ : ∃ l : Op p, ev l = delta p a ∧ l ≠ i := by
      by_cases e : a = []
      · subst a; exact ⟨oneOp p,one_ev,Ne.symm hn⟩
      obtain ⟨l,hl,hn'⟩ := cut a b ha e eb
      exact ⟨l,hl,by rintro rfl; contradiction⟩
    have eq : L (basis p i) = basis p i l := by
      apply by_words A L (Finsupp.lapply l) _ _
      intro u hu
      rw [aux u hu,Finsupp.lapply_apply,A.pairing _ hu]
      change _ = ev l u
      rw [hl,ha]; simp [delta]
    exact eq.trans (by simp [basis,ne])
  · apply by_words A L 0 _ (basis p i)
    intro u hu
    rw [aux u hu]
    exact ite_eq_right (fun e => he ⟨u,e.symm⟩)

/-- Contraction against the selected dual monomial on the first tensor factor. -/
def D (A : Steenrod p) (x : Op p) : Module.End (ZMod p) (Alg p) :=
  (Finsupp.lcomapDomain (Prod.mk x) (fun _ _ e => congrArg Prod.snd e)).comp (diag A)

theorem D_apply (v : Alg p) (j : Op p) : D A x v j = diag A v (x,j) := rfl

def sign (x i : Op p) := (-1:ZMod p)^(i.1*x.1)

theorem D_basis (h : Selected A S x r) (hc : FiniteHopf A S) {i : Op p} (hi : i ∈ S)
    (v : Alg p) : D A x (A.mul (basis p i) v) =
    A.mul (D A x (basis p i)) v + sign x i • A.mul (basis p i) (D A x v) := by
  ext k
  rw [D_apply,diag_mul]
  let E : Square p →ₗ[ZMod p] ZMod p := Finsupp.lapply (x,k)
  let R := Finsupp.lcomapDomain (R := ZMod p) (M := ZMod p) (Prod.mk x)
    (show Function.Injective (Prod.mk x : Op p → _) from fun _ _ e => congrArg Prod.snd e)
  let F := (E.comp ((box A).flip (diag A v))) -
    (Finsupp.lapply k).comp ((A.mul.flip v).comp R)
  have eq : F (diag A (basis p i)) = F (basis p (oneOp p,i)) := by
    rw [← sub_eq_zero,← map_sub]
    apply eval_zero
    intro a ha
    have ne : a.1 ≠ oneOp p := fun e =>
      ((diagonal A).counitLeft i a ha).ne' (congrArg Sigma.fst e)
    have hd : diag A (basis p i) a ≠ 0 := by
      rw [Finsupp.sub_apply,show basis p (oneOp p,i) a = 0 by
        simp [basis,show a ≠ (oneOp p,i) from fun e => ne (congrArg Prod.fst e)],
        sub_zero] at ha
      exact ha
    have sub := Profile.support_left A i a hd
    have hm := hc.2.2.2 i hi a.1 sub.1 sub.2
    have er : R (basis p a) = basis p a.1 x • basis p a.2 := by
      ext j
      change basis p a (x,j) = _
      cases a
      rw [Finsupp.smul_apply]; simp [basis,Finsupp.single_apply,ite_and]; split_ifs <;> rfl
    change box A (basis p a) (diag A v) (x,k) - A.mul (R (basis p a)) v k = 0
    rw [er,map_smul,LinearMap.smul_apply,sub_eq_zero]
    let T := Finsupp.lcomapDomain (R := ZMod p) (M := ZMod p) (Prod.mk (oneOp p))
      (show Function.Injective (Prod.mk (oneOp p) : Op p → _) from fun _ _ e => congrArg Prod.snd e)
    have et : T (diag A v) = v := by ext j; exact (counit A j v).2
    refine (Cartan.agree (E.comp (box A (basis p a)))
      ((Finsupp.lapply k).comp (basis p a.1 x • ((A.mul (basis p a.2)).comp T))) (diag A v) ?_).trans ?_
    · rintro ⟨b,c⟩ _
      have tb : T (basis p (b,c)) = basis p b (oneOp p) • basis p c := by
        ext j
        change basis p (b,c) (oneOp p,j) = _
        rw [Finsupp.smul_apply]; simp [basis,Finsupp.single_apply,ite_and]; split_ifs <;> rfl
      simp only [E,LinearMap.comp_apply,box,lin_basis,cross,Finsupp.lapply_apply,
        tensor_apply,h.primitive hm ne,tb,map_smul,LinearMap.smul_apply]
      by_cases eb : b = oneOp p
      · subst b; simp [oneOp,basis]
      · simp [basis,Ne.symm eb]
    · simp [et]
  have nx : x ≠ oneOp p := fun e => h.pos.ne' (congrArg Sigma.fst e)
  have er : R (basis p (oneOp p,i)) = 0 := by
    ext j
    change basis p (oneOp p,i) (x,j) = 0
    simp [basis,nx]
  have last : box A (basis p (oneOp p,i)) (diag A v) (x,k) =
      sign x i • A.mul (basis p i) (R (diag A v)) k := by
    apply Cartan.agree (E.comp (box A (basis p (oneOp p,i))))
      ((Finsupp.lapply k).comp (sign x i • ((A.mul (basis p i)).comp R))) (diag A v)
    rintro ⟨b,c⟩ _
    have tb : R (basis p (b,c)) = basis p b x • basis p c := by
      ext j
      change basis p (b,c) (x,j) = _
      rw [Finsupp.smul_apply]; simp [basis,Finsupp.single_apply,ite_and]; split_ifs <;> rfl
    simp only [E,LinearMap.comp_apply,box,lin_basis,cross,Finsupp.lapply_apply,
      tensor_apply,(A.unit _).1,tb,map_smul,LinearMap.smul_apply]
    by_cases eb : x = b
    · subst b; simp [sign,basis]
    · simp [basis,eb]
  simp only [F,E,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.flip_apply,
    Finsupp.lapply_apply,er,map_zero,sub_zero,last] at eq
  rw [Finsupp.add_apply,Finsupp.smul_apply,add_comm]
  exact sub_eq_iff_eq_add.mp eq


theorem D_word (A : Steenrod p) (x : Op p) (L : Alg p →ₗ[ZMod p] ZMod p)
    (f : Fn p) (hf : ∀ w, valid p w → L (A.word w) = f w)
    (w : Word) (hw : valid p w) : L (D A x (A.word w)) = C p (ev x) f w := by
  let R := Finsupp.lcomapDomain (R := ZMod p) (M := ZMod p) (Prod.mk x)
    (show Function.Injective (Prod.mk x : Op p → _) from fun _ _ e => congrArg Prod.snd e)
  change (L.comp R) (diag A (A.word w)) = _
  rw [diag_word A w hw,W,eval_split]
  apply split_congr w hw
  intro a b ha hb
  have e : R (tensor (A.word a) (A.word b)) = A.word a x • A.word b := by
    ext j
    rw [Finsupp.smul_apply]; exact tensor_apply _ _ x j
  rw [LinearMap.comp_apply,e,map_smul,hf _ hb,A.pairing _ ha]
  rfl

theorem D_rest {i : Op p} (hi : ¬ divides x i) : D A x (basis p i) = 0 := by
  ext j
  exact by_contra fun hn => hi (Profile.support_left A i (x,j) hn)

/-- Iterating contraction multiplies the dual tests. The resulting test is zero for an exterior generator and is the excluded next power in the polynomial case. -/
theorem D_nil (h : Selected A S x r) {i : Op p} (hi : i ∈ S) :
    (D A x ^ r) (basis p i) = 0 := by
  have hp : p.Prime := Fact.out
  have rowW (b k : Op p) (w : Word) (hw : valid p w) :
      D A b (A.word w) k = C p (ev b) (ev k) w :=
    D_word A b (Finsupp.lapply k) (ev k) (fun a ha => A.pairing a ha k) w hw
  rcases h.2 with ⟨j,h2,hx,rfl,_⟩ | ⟨t,s,ht,hx,hr,lo⟩
  · have et : ev x = T p j := by
      unfold ev test
      rw [hx]
      change C p (U p) (C p (T p j) (U p)) = T p j
      rw [right_unit _ (fun e => (h2 e).elim),left_unit _ (fun e => (h2 e).elim)]
    ext k
    refine by_words A ((Finsupp.lapply k : Alg p →ₗ[ZMod p] ZMod p).comp (D A x ^ 2)) 0 ?_ (basis p i)
    intro w hw
    rw [sq,LinearMap.comp_apply,Module.End.mul_apply]
    exact (D_word A x ((Finsupp.lapply k : Alg p →ₗ[ZMod p] ZMod p).comp (D A x)) _ (rowW x k) w hw).trans
      (by rw [← Cartan.assoc,et,sq_T h2,map_zero,LinearMap.zero_apply]; rfl)
  · rw [hr]
    let f := fun n => prod p (X p) (List.replicate (p^s*n) t)
    have e (b : Op p) (n : ℕ) (hb : b.2.val = (List.replicate (p^s*n) t,[])) :
        ev b = f n := by
      unfold ev test
      rw [hb]
      exact right_unit _ (fun _ => cleanX hp _)
    have ex := e x 1 (by simpa using hx)
    have aux (n : ℕ) (k : Op p) (w : Word) (hw : valid p w) :
        (D A x ^ n) (A.word w) k = C p (f n) (ev k) w := by
      induction n generalizing w with
      | zero =>
        rw [show f 0 = U p by simp [f]; rfl,left_unit _ (ev_clean k)]
        exact A.pairing _ hw _
      | succ n ih =>
        rw [pow_succ,Module.End.mul_apply]
        refine (D_word A x ((Finsupp.lapply k : Alg p →ₗ[ZMod p] ZMod p).comp (D A x ^ n)) _ ih w hw).trans ?_
        rw [← Cartan.assoc,ex]
        have cat : C p (f 1) (f n) = f (n+1) := by
          unfold f
          rw [cat_prod _ _ _ (fun _ j _ => cleanDelta (noZero hp j)),← List.replicate_add,
            Nat.mul_one,Nat.mul_succ,Nat.add_comm]
        rw [cat]
    obtain ⟨b,hb,_⟩ := Profile.repr_power (p := p) t (s+1) ht
    have eb := e b p (by rw [hb,pow_succ])
    have hn : ¬ divides b i := by
      intro hd
      have hl := hd.1
      rw [hb] at hl
      exact (lo i hi).2.2.not_ge (List.replicate_sublist_iff.mp hl)
    rw [← D_rest (A := A) hn]
    ext k
    refine by_words A ((Finsupp.lapply k : Alg p →ₗ[ZMod p] ZMod p).comp (D A x ^ p))
      ((Finsupp.lapply k : Alg p →ₗ[ZMod p] ZMod p).comp (D A b)) ?_ (basis p i)
    intro w hw
    exact (aux p k w hw).trans (by rw [← eb]; exact (rowW b k w hw).symm)


theorem Dx (A : Steenrod p) (x : Op p) : D A x (basis p x) = basis p (oneOp p) := by
  ext j
  by_cases hj : j = oneOp p
  · subst j; rw [D_apply,(counit A x _).1]; simp [basis]
  rw [show basis p (oneOp p) j = 0 by simp [basis,hj]]
  by_contra hn
  have := diag_degree A (show diag A (basis p x) (x,j) ≠ 0 from hn)
  exact hj (op_zero Fact.out _ (by omega))

abbrev L (A : Steenrod p) (x : Op p) : Module.End (ZMod p) (Alg p) := A.mul (basis p x)

theorem DX (h : Selected A S x r) (hc : FiniteHopf A S) (v : Alg p) :
    D A x (L A x v) = v + sign x x • L A x (D A x v) := by
  unfold L
  rw [h.D_basis hc h.1,Dx,(A.unit _).1]

theorem rest_hopf (h : Selected A S x r) (hc : FiniteHopf A S) : FiniteHopf A (rest S x) := by
  refine ⟨hc.1.subset (fun _ hi => hi.1),⟨hc.2.1,fun hd => h.pos.not_ge (Profile.degree_mono hd)⟩,?_,?_⟩
  · intro i hi j hj k hk
    refine ⟨hc.2.2.1 i hi.1 j hj.1 k hk,fun hd => hk (row_kernel (A := A) ?_ hd)⟩
    intro l
    change D A x _ l = 0
    rw [h.D_basis hc hi.1,D_rest hi.2,D_rest hj.2,map_zero,map_zero]
    simp
  · intro i hi j hj hj'
    exact ⟨hc.2.2.2 i hi.1 j hj hj',fun hd => hi.2 ⟨hd.1.trans hj,hd.2.trans hj'⟩⟩

def coeff (q : ZMod p) : ℕ → ZMod p
  | 0 => 0
  | n+1 => 1 + q * coeff q n

theorem numbers (h : Selected A S x r) :
    1 < r ∧ coeff (sign x x) r = 0 ∧ ∀ n, 0 < n → n < r → coeff (sign x x) n ≠ 0 := by
  have hp : p.Prime := Fact.out
  have deg := x.2.property.2.2.2.2
  rcases h.2 with ⟨j,h2,hx,hr,_⟩ | ⟨t,s,ht,hx,hr,_⟩
  · rw [hx] at deg
    simp [MilnorSpec.tauDeg] at deg
    have odd : Odd x.1 := by
      refine ⟨p^j-1,?_⟩
      have := pow_pos hp.pos j
      omega
    have es : sign x x = -1 := (odd.mul odd).neg_one_pow
    rw [hr,es]
    refine ⟨by decide,by simp [coeff],fun n hn he => ?_⟩
    rw [show n = 1 by omega]; simp [coeff]
  · have es : sign x x = 1 := by
      by_cases h2 : p = 2
      · have e : (-1:ZMod p) = 1 := by
          rw [neg_eq_iff_add_eq_zero,one_add_one_eq_two]
          simpa [h2] using (ZMod.natCast_self p)
        simp [sign,e]
      rw [hx] at deg
      simp [MilnorSpec.xiDeg,h2] at deg
      have even : Even x.1 := by
        rw [← deg]
        exact Even.mul_left (even_two.mul_right _) _
      exact (even.mul_right _).neg_one_pow
    have e (n : ℕ) : coeff (1 : ZMod p) n = n := by
      induction n with
      | zero => simp [coeff]
      | succ n ih => simp [coeff,ih,add_comm]
    rw [hr,es,e]
    refine ⟨hp.one_lt,by simp,fun n hn he => ?_⟩
    rw [e]
    exact fun hz => he.not_ge (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff _ _).mp hz))


theorem DXpow (h : Selected A S x r) (hc : FiniteHopf A S) (n : ℕ) (v : Alg p) :
    D A x ((L A x ^ (n+1)) v) =
      coeff (sign x x) (n+1) • (L A x ^ n) v +
      sign x x ^ (n+1) • (L A x ^ (n+1)) (D A x v) := by
  induction n with
  | zero => simpa [coeff] using h.DX hc v
  | succ n ih =>
    rw [pow_succ' (L A x) (n+1),Module.End.mul_apply,h.DX hc,ih,map_add,map_smul,map_smul,
      smul_add,smul_smul,smul_smul,← add_assoc,← Module.End.mul_apply,← pow_succ',
      show coeff (sign x x) (n+1+1) = 1 + sign x x * coeff (sign x x) (n+1) from rfl,add_smul,one_smul,pow_succ' (sign x x) (n+1),Module.End.mul_apply]

theorem DpowX (h : Selected A S x r) (hc : FiniteHopf A S) (n : ℕ) (v : Alg p) :
    (D A x ^ (n+1)) (L A x v) =
      coeff (sign x x) (n+1) • (D A x ^ n) v +
      sign x x ^ (n+1) • L A x ((D A x ^ (n+1)) v) := by
  induction n generalizing v with
  | zero => simpa [coeff] using h.DX hc v
  | succ n ih =>
    rw [pow_succ (D A x) (n+1),Module.End.mul_apply,h.DX hc,map_add,map_smul,ih,
      smul_add,smul_smul,smul_smul,← add_assoc,← Module.End.mul_apply,← pow_succ,
      show coeff (sign x x) (n+1+1) = 1 + sign x x * coeff (sign x x) (n+1) from rfl,add_smul,one_smul,pow_succ' (sign x x) (n+1),Module.End.mul_apply]

def space (S : Set (Op p)) : Submodule (ZMod p) (Alg p) where
  carrier := {v | ∀ i, v i ≠ 0 → i ∈ S}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i hi
    by_contra hn
    have ea : a i = 0 := by_contra fun h => hn (ha i h)
    have eb : b i = 0 := by_contra fun h => hn (hb i h)
    simp [ea,eb] at hi
  smul_mem' := by
    intro c a ha i hi
    exact ha i (fun hz => hi (by simp [hz]))

theorem basic {i : Op p} (hi : i ∈ S) : basis p i ∈ space S := by
  intro j hj
  by_cases e : j = i
  · exact e.symm ▸ hi
  · simp [basis,e] at hj

theorem D_mem (hc : FiniteHopf A S) (x : Op p) {v : Alg p} (hv : v ∈ space S) :
    D A x v ∈ space S := by
  refine (show v ∈ (space S).comap (D A x) from basis_span v ?_)
  intro i hi j hj
  have hd := diag_right A (show diag A (basis p i) (x,j) ≠ 0 from hj)
  exact hc.2.2.2 i (hv i hi) j hd.1 hd.2

theorem L_mem (hc : FiniteHopf A S) (hx : x ∈ S) {v : Alg p} (hv : v ∈ space S) :
    L A x v ∈ space S := by
  refine (show v ∈ (space S).comap (L A x) from basis_span v ?_)
  intro i hi
  exact hc.2.2.1 x hx i (hv i hi)

theorem L_zero (hx : 0 < x.1) (v : Alg p) : L A x v (oneOp p) = 0 := by
  apply eval_zero ((Finsupp.lapply (oneOp p)).comp (L A x)) v
  intro i _
  by_contra hn
  have := A.graded x i (oneOp p) hn
  change 0 = _ at this
  omega

abbrev P (A : Steenrod p) (S : Set (Op p)) : Submodule (ZMod p) (Alg p) :=
  Tor.pos (regular A) S

theorem kernel_mem {v : Alg p} (hv : v ∈ space S) (hz : v (oneOp p) = 0)
    (hd : D A x v = 0) (w : Alg p) : A.mul v w ∈ P A (rest S x) := by
  refine (show v ∈ (P A (rest S x)).comap (A.mul.flip w) from basis_span v ?_)
  intro i hi
  have hp : 0 < i.1 := Nat.pos_of_ne_zero fun e => hi (by rw [op_zero Fact.out _ e,hz])
  have hr : i ∈ rest S x := ⟨hv i hi,fun h => hi (row_kernel (A := A)
    (fun j => show D A x v j = 0 by rw [hd]; rfl) h)⟩
  exact Submodule.subset_span ⟨i,hr,hp,w,rfl⟩

/-- For a vector killed by D^(n+1), subtract X D v divided by the nth coefficient to obtain a vector killed by D^n. The last remainder lies in the kernel of D. -/
theorem generated (h : Selected A S x r) (hc : FiniteHopf A S) :
    P A S = P A (rest S x) ⊔ LinearMap.range (L A x) := by
  let U := P A (rest S x) ⊔ LinearMap.range (L A x)
  have aux (n : ℕ) (hn : n ≤ r) (v : Alg p) (hv : v ∈ space S) (hz : v (oneOp p) = 0)
      (hd : (D A x ^ n) v = 0) (w : Alg p) : A.mul v w ∈ U := by
    induction n generalizing v with
    | zero =>
      change v = 0 at hd
      rw [hd,map_zero]; exact U.zero_mem
    | succ n ih =>
      cases n with
      | zero =>
        rw [pow_one] at hd
        exact Submodule.mem_sup_left (kernel_mem hv hz hd w)
      | succ n =>
        let c := coeff (sign x x) (n+1)
        have cn : c ≠ 0 := h.numbers.2.2 _ (by omega) (by omega)
        let u := c⁻¹ • L A x (D A x v)
        have hu : u ∈ space S := (space S).smul_mem _ (L_mem hc h.1 (D_mem hc x hv))
        have zu : u (oneOp p) = 0 := by simp [u,L_zero h.pos]
        have de : (D A x ^ (n+1)) (v-u) = 0 := by
          unfold u
          rw [map_sub,map_smul,h.DpowX hc,← Module.End.mul_apply,← pow_succ,
            show (D A x ^ (n+1)) (D A x v) = 0 by rw [← Module.End.mul_apply,← pow_succ,hd],map_zero,smul_zero,add_zero,
            inv_smul_smul₀ cn,sub_self]
        have prev := ih (by omega) _ ((space S).sub_mem hv hu)
          (by rw [Finsupp.sub_apply,hz,zu,sub_zero]) de
        have into : A.mul u w ∈ U := by
          unfold u L
          rw [map_smul,LinearMap.smul_apply,A.assoc]
          exact U.smul_mem _ (Submodule.mem_sup_right ⟨_,rfl⟩)
        rw [map_sub,LinearMap.sub_apply] at prev
        simpa using U.add_mem prev into
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,hp,v,rfl⟩
    have ne : oneOp p ≠ i := fun e => hp.ne (congrArg Sigma.fst e)
    exact aux r le_rfl _ (basic hi) (by simp [basis,ne]) (h.D_nil hi) v
  · refine sup_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i,hi,hp,v,rfl⟩
      exact Submodule.subset_span ⟨i,hi.1,hp,v,rfl⟩
    · rintro _ ⟨v,rfl⟩
      exact Submodule.subset_span ⟨x,h.1,h.pos,v,rfl⟩


theorem D_stable (h : Selected A S x r) (hc : FiniteHopf A S) {v : Alg p}
    (hv : v ∈ P A (rest S x)) : D A x v ∈ P A (rest S x) := by
  suffices P A (rest S x) ≤ (P A (rest S x)).comap (D A x) from this hv
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,hp,w,rfl⟩
  change D A x (A.mul (basis p i) w) ∈ P A (rest S x)
  rw [h.D_basis hc hi.1,D_rest hi.2,map_zero,LinearMap.zero_apply,zero_add]
  exact (P A (rest S x)).smul_mem _ (Submodule.subset_span ⟨i,hi,hp,_,rfl⟩)

/-- The signed commutator of x with each positive element of the smaller stage is positive and killed by D. -/
theorem L_stable (h : Selected A S x r) (hc : FiniteHopf A S) {v : Alg p}
    (hv : v ∈ P A (rest S x)) : L A x v ∈ P A (rest S x) := by
  let U := P A (rest S x)
  suffices U ≤ U.comap (L A x) from this hv
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,hp,w,rfl⟩
  change L A x (A.mul (basis p i) w) ∈ U
  let a := L A x (basis p i)
  let b := (sign x i)⁻¹ • L A i (basis p x)
  have hm : a - b ∈ space S := (space S).sub_mem (L_mem hc h.1 (basic hi.1))
    ((space S).smul_mem _ (L_mem hc hi.1 (basic h.1)))
  have hz : (a-b) (oneOp p) = 0 := by
    simp [a,b,L_zero h.pos,L_zero hp]
  have hd : D A x (a-b) = 0 := by
    have hn : sign x i ≠ 0 := by simp [sign]
    unfold a b
    rw [map_sub,h.DX hc,map_smul,h.D_basis hc hi.1,D_rest hi.2,Dx,
      map_zero,map_zero,LinearMap.zero_apply,zero_add,(A.unit _).2,inv_smul_smul₀ hn,
      smul_zero,add_zero,sub_self]
  have he := kernel_mem hm hz hd w
  have hb : A.mul b w ∈ U := by
    unfold b L
    rw [map_smul,LinearMap.smul_apply,A.assoc]
    exact U.smul_mem _ (Submodule.subset_span ⟨i,hi,hp,_,rfl⟩)
  rw [map_sub,LinearMap.sub_apply] at he
  have ha : A.mul a w ∈ U := by simpa using U.add_mem he hb
  unfold a L at ha
  rw [A.assoc] at ha
  exact ha

theorem L_nil (h : Selected A S x r) (hc : FiniteHopf A S) (w : Alg p) :
    (L A x ^ r) w ∈ P A (rest S x) := by
  let e := basis p (oneOp p)
  have he : D A x e = 0 := D_rest fun hd => h.pos.not_ge (Profile.degree_mono hd)
  have hm (m : ℕ) : (L A x ^ m) e ∈ space S := by
    induction m with
    | zero => exact basic hc.2.1
    | succ m ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact L_mem hc h.1 ih
  have eq (m : ℕ) : (L A x ^ m) w = A.mul ((L A x ^ m) e) w := by
    induction m with
    | zero => exact (A.unit _).1.symm
    | succ m ih =>
      rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
      exact (A.assoc _ _ _).symm
  rw [eq]
  refine kernel_mem (hm r) ?_ ?_ w
  · obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (lt_trans Nat.zero_lt_one h.numbers.1))
    rw [en,pow_succ',Module.End.mul_apply,L_zero h.pos]
  · have hc0 := h.numbers.2.1
    obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (lt_trans Nat.zero_lt_one h.numbers.1))
    rw [en] at hc0 ⊢
    rw [h.DXpow hc,hc0,zero_smul,he,map_zero,smul_zero,add_zero]

/-- If Xv vanishes modulo the smaller stage and v is represented by X^n w, differentiating X^(n+1) w exhibits v in the next image. -/
theorem exact_pair (h : Selected A S x r) (hc : FiniteHopf A S) :
    ExactPair (regular A) (rest S x) x 1 (r-1) := by
  let U := P A (rest S x)
  let X := L A x
  have hr := h.numbers.1
  intro v
  unfold op augmented
  rw [pow_one]
  change X v ∈ U ↔ v ∈ U ⊔ LinearMap.range (X ^ (r-1))
  constructor
  · intro hv
    have aux (n : ℕ) (hn : n < r) : v ∈ U ⊔ LinearMap.range (X ^ n) := by
      induction n with
      | zero => exact Submodule.mem_sup_right ⟨v,rfl⟩
      | succ n ih =>
        obtain ⟨a,ha,_,⟨w,rfl⟩,eq⟩ := Submodule.mem_sup.mp (ih (by omega))
        have hx : (X ^ (n+1)) w ∈ U := by
          rw [← eq,map_add] at hv
          rw [pow_succ',Module.End.mul_apply]
          have ha' : X a ∈ U := h.L_stable hc ha
          simpa using U.sub_mem hv ha'
        have hd := h.D_stable hc hx
        unfold X at hd
        rw [h.DXpow hc] at hd
        let T := U ⊔ LinearMap.range (X ^ (n+1))
        have ht : coeff (sign x x) (n+1) • (X ^ n) w ∈ T := by
          have hm : sign x x ^ (n+1) • (X ^ (n+1)) (D A x w) ∈ T :=
            T.smul_mem _ (Submodule.mem_sup_right ⟨_,rfl⟩)
          simpa [X] using T.sub_mem (Submodule.mem_sup_left hd) hm
        rw [← eq]
        apply T.add_mem (Submodule.mem_sup_left ha)
        have hnz := h.numbers.2.2 (n+1) (by omega) hn
        simpa only [inv_smul_smul₀ hnz] using T.smul_mem (coeff (sign x x) (n+1))⁻¹ ht
    exact aux _ (by omega)
  · intro hv
    obtain ⟨a,ha,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add,← Module.End.mul_apply,← pow_succ',show r-1+1 = r by omega]
    exact U.add_mem (h.L_stable hc ha) (h.L_nil hc w)

theorem quotient {p : ℕ} (hp : p.Prime) {A : Steenrod p} {S : Set (Op p)}
    {x : Op p} {r : ℕ} (hc : FiniteHopf A S) (h : Selected A S x r) :
    0 < x.1 ∧ rest S x ⊂ S ∧ FiniteHopf A (rest S x) ∧ Cyclic A (rest S x) S x (r-1) := by
  have : Fact p.Prime := ⟨hp⟩
  have he := h.exact_pair hc
  refine ⟨h.pos,⟨fun _ hi => hi.1,fun hs => (hs h.1).2 ⟨.refl _,.refl _⟩⟩,
    h.rest_hopf hc,?_,he,reverse_pair he⟩
  rw [augmented,op,pow_one]
  exact h.generated hc

end Selected
end IndexGeometry.TOP05.MargolisLine
