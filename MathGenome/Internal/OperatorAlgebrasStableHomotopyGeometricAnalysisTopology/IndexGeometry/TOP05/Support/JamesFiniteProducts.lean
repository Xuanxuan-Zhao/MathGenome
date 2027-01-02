import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Factorization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesFiniteProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesFilteredPowers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesPowerColumns

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering
open MilnorSpec Lowering
variable {p k i : ℕ} [hp : Fact p.Prime]

/-- Drop in degree for each positive polynomial letter. -/
def dropSize (p : ℕ) := if p = 2 then 1 else 2 * (p-1)

lemma degree_succ (r : ℕ) :
    xiDeg p (r+1) = p * xiDeg p r + dropSize p := by
  have h := hp.out.two_le
  have h₁ := Nat.one_le_pow r p (by omega)
  by_cases e : p = 2
  · subst p
    simp only [xiDeg,dropSize,ite_true,pow_succ]
    omega
  simp only [xiDeg,dropSize,ite_eq_right e,pow_succ]
  have h₂ : 1 ≤ p^r*p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  zify [h₁,h₂,show 1 ≤ p by omega]
  ring

omit hp in
lemma copies_sorted {t : List ℕ} (hs : t.Pairwise (· ≤ ·)) :
    (copies p t).Pairwise (· ≤ ·) := by
  induction t with
  | nil => simp [copies]
  | cons a l ih =>
    rw [List.pairwise_cons] at hs
    change (List.replicate p a ++ copies p l).Pairwise _
    refine List.pairwise_append.mpr ⟨List.pairwise_replicate_of_refl,ih hs.2,?_⟩
    intro x hx y hy
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    rw [(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2]
    exact hs.1 b hb

lemma decompose (l : List ℕ) (pos : ∀ a ∈ l, 0 < a) (hs : l.Pairwise (· ≤ ·)) :
    ∃ r, ∃ t : List ℕ, l = List.replicate r 1 ++ t.map Nat.succ ∧
      (∀ a ∈ t, 0 < a) ∧ t.Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact ⟨0,[],by simp⟩
  | cons a l ih =>
    have ha := pos a (by simp)
    rw [List.pairwise_cons] at hs
    by_cases e : a = 1
    · obtain ⟨r,t,h,ht⟩ := ih (fun b hb => pos b (by simp [hb])) hs.2
      exact ⟨r+1,t,by rw [List.replicate_succ,List.cons_append,← h,e],ht⟩
    refine ⟨0,(a::l).map Nat.pred,?_,?_,?_⟩
    · simp only [List.replicate_zero,List.nil_append,List.map_map]
      symm
      exact List.map_congr_left (fun b hb => Nat.succ_pred_eq_of_pos (pos b hb)) |>.trans
        (List.map_id _)
    · intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      change 0 < b - 1
      rcases List.mem_cons.mp hb with rfl|hb
      · omega
      · have := hs.1 b hb
        omega
    · exact List.pairwise_map.mpr ((List.pairwise_cons.mpr hs).imp
        (fun h => Nat.pred_le_pred h))

lemma lowered_degree (r : ℕ) (t : List ℕ) :
    let l := List.replicate r 1 ++ t.map Nat.succ
    (l.map (xiDeg p)).sum = ((copies p t).map (xiDeg p)).sum + l.length * dropSize p := by
  dsimp
  have h : ((t.map Nat.succ).map (xiDeg p)).sum =
      ((copies p t).map (xiDeg p)).sum + t.length * dropSize p := by
    induction t with
    | nil => simp [copies]
    | cons a t ih =>
      change xiDeg p (a+1) + ((t.map Nat.succ).map (xiDeg p)).sum =
        ((List.replicate p a ++ copies p t).map (xiDeg p)).sum + (t.length+1)*dropSize p
      rw [degree_succ,ih,List.map_append,List.map_replicate,List.sum_append,
        List.sum_replicate,smul_eq_mul,Nat.add_mul,one_mul]
      omega
  have h1 : xiDeg p 1 = dropSize p := by
    simpa [show xiDeg p 0 = 0 by simp [xiDeg]] using degree_succ (p := p) 0
  rw [List.map_append,List.sum_append,h,List.map_replicate,List.sum_replicate,
    smul_eq_mul,h1,List.length_append,List.length_map,List.length_replicate,Nat.add_mul]
  omega

lemma power_step (j : Index p k) (h : 0 < j.val.1.length) :
    let d := k - j.val.1.length * dropSize p
    d < k ∧ ∃ z : Index p d, Step j.val.1.length j z := by
  obtain ⟨r,t,e,ht,hs⟩ := decompose j.val.1 j.property.1 j.property.2.1
  have hd := lowered_degree (p := p) r t
  dsimp only at hd ⊢
  rw [← e] at hd
  have he := j.property.2.2.2.2
  rw [hd] at he
  have hp' := hp.out.two_le
  have ht' := Nat.mul_pos h (show 0 < dropSize p by unfold dropSize; split <;> omega)
  refine ⟨by omega,⟨(copies p t,j.val.2),?_,copies_sorted hs,j.property.2.2.1,
    j.property.2.2.2.1,?_⟩,rfl,?_⟩
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp ha
    exact (List.mem_replicate.mp hb').2.symm ▸ ht b hb
  · dsimp
    omega
  · rw [ite_eq_right h.ne']
    exact ⟨rfl,r,t,e,rfl⟩

omit hp in
lemma exterior_nonempty (j : Index p k) (h : j.val.1.length = 0) (hk : 0 < k) :
    j.val.2 ≠ [] := by
  intro e
  have he := j.property.2.2.2.2
  simp [List.length_eq_zero_iff.mp h,e] at he
  omega

def exteriorTarget (j : Index p k) (h : j.val.1.length = 0)
    (a : {r // r ∈ j.val.2}) : Index p (k-1) := by
  have hn : p ≠ 2 := fun e => by
    have := a.property
    simp [j.property.2.2.2.1 e] at this
  refine ⟨(betaLetter a.val,j.val.2.erase a.val),?_,?_,
    j.property.2.2.1.sublist List.erase_sublist,fun e => (hn e).elim,?_⟩
  · simp only [betaLetter]; split <;> simp_all [Nat.pos_of_ne_zero]
  · simp only [betaLetter]; split <;> simp
  · have he := j.property.2.2.2.2
    rw [List.length_eq_zero_iff.mp h,((List.perm_cons_erase a.property).map (tauDeg p)).sum_eq] at he
    have ha : tauDeg p a.val = ((betaLetter a.val).map (xiDeg p)).sum + 1 := by
      have hp' := Nat.one_le_pow a.val p hp.out.pos
      unfold betaLetter
      split
      · rename_i hz; simp [hz,tauDeg]
      · simp [tauDeg,xiDeg,hn]; omega
    simp only [List.map_cons,List.sum_cons,ha,List.map_nil,List.sum_nil] at he
    dsimp
    omega

lemma exteriorTarget_step (j : Index p k) (h : j.val.1.length = 0)
    (a : {r // r ∈ j.val.2}) : Step 0 j (exteriorTarget j h a) := by
  exact ⟨h,by rw [ite_eq_left rfl]; exact ⟨a.val,List.perm_cons_erase a.property,rfl⟩⟩

lemma exteriorTarget_injective (j : Index p k) (h : j.val.1.length = 0) :
    Function.Injective (exteriorTarget j h) := by
  intro a b e
  have he : betaLetter a.val = betaLetter b.val := congrArg (fun z => z.val.1) e
  apply Subtype.ext
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
    simp [betaLetter,ha,hb] at he ⊢
  exact he

/-- Nonzero coefficients on distinct outputs give a vector with exactly
these terms, even when evaluated on a linearly dependent family. -/
lemma collect {d m : ℕ} {A G : Type*} [AddCommGroup G] (j : Index p k)
    (v : Index p d → G) (s : Finset A) (hs : s.Nonempty)
    (z : A → Index p d) (hz : Function.Injective z)
    (step : ∀ a, Step m j (z a)) (c : A → ZMod p) (hc : ∀ a, c a ≠ 0) :
    ∃ b : Vec p d, Pattern m j b ∧
      ∑ a ∈ s, (c a).val • v (z a) = ∑ t ∈ b.support, (b t).val • v t := by
  classical
  let b : Vec p d := ∑ a ∈ s, Finsupp.single (z a) (c a)
  have entry (a) (ha : a ∈ s) : b (z a) = c a := by
    unfold b
    rw [Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem a ha,Finsupp.single_eq_same]
    intro a' _ hne
    exact Finsupp.single_eq_of_ne (hz.ne hne.symm)
  have supp : b.support = s.image z := by
    ext t
    rw [Finsupp.mem_support_iff,Finset.mem_image]
    constructor
    · contrapose!
      intro h
      unfold b
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero (fun a ha => Finsupp.single_eq_of_ne (h a ha).symm)
    · rintro ⟨a,ha,rfl⟩
      rw [entry a ha]
      exact hc a
  refine ⟨b,⟨fun _ => Finsupp.support_nonempty_iff.mp (supp.symm ▸ hs.image z),?_⟩,?_⟩
  · rw [supp]
    intro t ht
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
    exact step a
  · rw [supp,Finset.sum_image hz.injOn]
    exact Finset.sum_congr rfl (fun a ha => by rw [entry a ha])

section
variable {D : Type 1} [Category.{1} D] [MonoidalCategory D] [Preadditive D]
  {E X : D} {S : ℤ → D}
  (v : ∀ k, Index p k → (S (k : ℕ) ⟶ E ⊗ X))

/-- A Bockstein expansion with arbitrary nonzero orientation coefficients. -/
def BetaExpansion (i : ℕ) : Prop :=
  ∀ k, 0 < k → k ≤ i → p ≠ 2 →
    ∃ (T : D) (_ : (tensorLeft T).Additive)
      (a : S ↑(k-1 : ℕ) ⟶ T ⊗ S k) (b : T ⊗ E ⟶ E),
      ∀ j : Index p k, ∀ h : j.val.1.length = 0,
        ∃ c : {r // r ∈ j.val.2.toFinset} → ZMod p, (∀ r, c r ≠ 0) ∧
          act (S := S) X a b (v k j) =
            ∑ r ∈ j.val.2.toFinset.attach, (c r).val •
              v (k-1) (exteriorTarget j h ⟨r.val,List.mem_toFinset.mp r.property⟩)

/-- All polynomial factors must be selected in a maximal Cartan term. -/
def powerTarget (j : Index p k) (m : ℕ) (hm : 0 < m) (e : j.val.1.length = m) :
    Index p (k-m*dropSize p) := by
  subst m
  exact (power_step j hm).2.choose

lemma powerTarget_step (j : Index p k) (m : ℕ) (hm : 0 < m) (e : j.val.1.length = m) :
    Step m j (powerTarget j m hm e) := by
  subst m
  exact (power_step j hm).2.choose_spec

/-- The individual terms here correspond to applying the first power to
the selected factors and the identity to the rest. Only the term selecting
all factors needs to be evaluated. -/
def PowerExpansion (i : ℕ) : Prop :=
  ∀ k, 0 < k → k ≤ i → ∀ m : ℕ, ∀ hm : 0 < m, m * dropSize p ≤ k →
    let d := k-m*dropSize p
    ∃ (T : D) (_ : (tensorLeft T).Additive)
      (a : S ↑d ⟶ T ⊗ S k) (b : T ⊗ E ⟶ E),
      ∀ j : Index p k,
        ∃ f : Finset ℕ → (S ↑d ⟶ E ⊗ X),
          act (S := S) X a b (v k j) =
            ∑ s ∈ (Finset.range j.val.1.length).powersetCard m, f s ∧
          ∀ e : j.val.1.length = m, ∃ c : ZMod p, c ≠ 0 ∧
            f (Finset.range m) = c.val • v d (powerTarget j m hm e)

lemma rules_of_expansions (hb : BetaExpansion v i) (hpw : PowerExpansion v i) :
    Rules p i E X S v := by
  classical
  intro k hk hi l
  by_cases h : l.val.1.length = 0
  · have hn : p ≠ 2 := fun e => exterior_nonempty l h hk (l.property.2.2.2.1 e)
    obtain ⟨T,add,a,b,H⟩ := hb k hk hi hn
    letI := add
    have ex (j : Index p k) : ∃ w : Vec p (k-1), j.val.1.length ≤ l.val.1.length →
        Pattern l.val.1.length j w ∧
        act (S := S) X a b (v k j) = ∑ z ∈ w.support, (w z).val • v (k-1) z := by
      by_cases hj : j.val.1.length = 0
      · obtain ⟨c,hc,he⟩ := H j hj
        let g : ↥j.val.2.toFinset → {r // r ∈ j.val.2} :=
          fun r => ⟨r.val,List.mem_toFinset.mp r.property⟩
        have hg : Function.Injective g := fun _ _ e => Subtype.ext (congrArg (fun u : {r // r ∈ j.val.2} => u.val) e)
        have hs : j.val.2.toFinset.attach.Nonempty := by
          obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ (exterior_nonempty j hj hk)
          exact ⟨⟨r,List.mem_toFinset.mpr hr⟩,Finset.mem_attach _ _⟩
        obtain ⟨w,hw,hw'⟩ := collect j (v (k-1)) _ hs (exteriorTarget j hj ∘ g)
          ((exteriorTarget_injective j hj).comp hg) (fun r => exteriorTarget_step j hj (g r)) c hc
        exact ⟨w,fun _ => ⟨h.symm ▸ hw,he.trans hw'⟩⟩
      exact ⟨0,fun _ => by omega⟩
    choose w hw using ex
    exact ⟨k-1,by omega,T,add,a,b,w,hw⟩
  · let m := l.val.1.length
    have hm : 0 < m := Nat.pos_of_ne_zero h
    have hbound : m * dropSize p ≤ k := by
      obtain ⟨r,t,e,_⟩ := decompose l.val.1 l.property.1 l.property.2.1
      have hd := lowered_degree (p := p) r t
      dsimp only at hd
      rw [← e] at hd
      have he := l.property.2.2.2.2
      unfold m
      omega
    let d := k-m*dropSize p
    obtain ⟨T,add,a,b,H⟩ := hpw k hk hi m hm hbound
    letI := add
    have ex (j : Index p k) : ∃ w : Vec p d, j.val.1.length ≤ m →
        Pattern m j w ∧
        act (S := S) X a b (v k j) = ∑ z ∈ w.support, (w z).val • v d z := by
      obtain ⟨f,hf,he⟩ := H j
      by_cases hj : j.val.1.length = m
      · obtain ⟨c,hc,hc'⟩ := he hj
        let z := powerTarget j m hm hj
        refine ⟨Finsupp.single z c,fun _ => ⟨⟨fun _ => by simp [hc],?_⟩,?_⟩⟩
        · rw [Finsupp.support_single _ hc]
          intro t ht
          rw [Finset.mem_singleton.mp ht]
          exact powerTarget_step j m hm hj
        · have eq : (Finset.range m).powersetCard m = {Finset.range m} := by
            simpa using Finset.powersetCard_self (Finset.range m)
          rw [hf,hj,eq,
            Finset.sum_singleton,hc',Finsupp.support_single _ hc,Finset.sum_singleton,
            Finsupp.single_eq_same]
      refine ⟨0,fun hle => ⟨⟨fun e => (hj e).elim,by simp⟩,?_⟩⟩
      rw [hf,Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_range]; omega)]
      simp
    choose w hw using ex
    exact ⟨d,(power_step l hm).1,T,add,a,b,w,hw⟩
end

open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open TriangleSpec JamesPowerOperationsSpec TheoriesSpec ModOperationsSpec
open JamesPowerColumns JamesPowerColumns.Cells JamesPowerColumns.Cells.Sequence Bar
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- The comparison can also detect boundaries. This uses injectivity of
the steps strictly below the preceding diagonal, and exactness there. -/
def ExactColumns (p n d : ℕ) [Fact p.Prime] (G : Type*) [AddCommGroup G] :=
  ∃ q : cycles p n d →+ G, Function.Surjective q ∧
    ∀ f, q f = 0 ↔ ∃ g : Word → ZMod p, ∀ w, Pure n d w → f.val w = δ g w

section
variable (P : Presentation.{0}) [Preadditive Ho.{0}]
  (R : ConvenientSpectrum.{0}) (s n : ℕ) (S : ℤ → Ho.{0})
  (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
  (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))

def toZero (n : ℕ) : ∀ d, L.obj (A n d) ⟶ L.obj (A n 0)
  | 0 => 𝟙 _
  | d+1 => L.map (arrow n d) ≫ toZero n d

include nat in
lemma exact_with_lifts (d : ℕ) (hd : 0 < d) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
    ∀ e, Incidence (p := p) P R s n e →
    ∃ q : cycles p n d →+ H P R s n 0 d, Function.Surjective q ∧
      (∀ f, q f = 0 ↔ ∃ g : Word → ZMod p, ∀ w, Pure n d w → f.val w = δ g w) ∧
      ∀ f, ∃ b : H P R s n d d, e d (quotient P R s n d d b) = (fun w => f.val w.val) ∧
        (value P R s n d).map (toZero n d) b = q f := by
  letI := P.derived
  letI := P.braiding
  intro _ dual e he
  cases d with
  | zero => omega
  | succ d =>
    let F := filtration P R s n S π nat dual e he
    let D := F.data d
    refine ⟨realize D,onto D (F.cycle _),fun f => ⟨?_,?_⟩,?_⟩
    · have mono (t : ℕ) (ht : t ≤ d) (x : H P R s n t (d+1))
          (hx : F.total (d+1) t x = 0) : x = 0 := by
        induction t with
        | zero => exact hx
        | succ t ih =>
          have hz : step P R s n t (d+1) x = 0 := ih (by omega) _ hx
          obtain ⟨y,hy⟩ := ((JamesPowerColumns.Cells.Sequence.exact P R s n t d).2.2 x).mp hz
          letI := relativeOff P (underlying P R) S π nat n s t d (by omega) dual
          have hy0 : y = 0 := (relativeValue P R s n S π t d).injective (Subsingleton.elim _ _)
          rw [← hy,hy0,map_zero]
      intro h
      have hz : step P R s n d (d+1) (JamesPowerColumns.lift D f) = 0 :=
        mono d le_rfl _ h
      obtain ⟨y,hy⟩ := ((JamesPowerColumns.Cells.Sequence.exact P R s n d d).2.2 _).mp hz
      classical
      let g : Word → ZMod p := fun w => if h : Pure n d w then e d y ⟨w,h⟩ else 0
      have hg : (fun w : WordsAt n d => g w.val) = e d y := by
        funext w
        simp [g,w.property]
      have hnext : D.nextConnecting g = JamesPowerColumns.lift D f := by
        change JamesPowerColumns.Cells.Sequence.boundary P R s n d d ((e d).symm (fun w => g w.val)) = _
        rw [hg,AddEquiv.symm_apply_apply,hy]
      refine ⟨g,fun w hw => ?_⟩
      exact (coords D f ⟨w,hw⟩).symm.trans
        ((congrArg (fun z => D.cell z ⟨w,hw⟩) hnext.symm).trans (D.next_incidence g ⟨w,hw⟩))
    · rintro ⟨g,hg⟩
      exact JamesPowerColumns.boundary D f g hg
    · intro f
      refine ⟨JamesPowerColumns.lift D f,funext (coords D f),?_⟩
      have totalMap (t : ℕ) (x : H P R s n t (d+1)) :
          (value P R s n (d+1)).map (toZero n t) x = F.total (d+1) t x := by
        induction t with
        | zero => rw [toZero,CategoryTheory.Functor.map_id]; rfl
        | succ t ih =>
          rw [toZero,Functor.map_comp]
          exact ih (step P R s n t (d+1) x)
      exact totalMap (d+1) _

include nat in
lemma exact_at_zero (d : ℕ) (hd : 0 < d) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
    (∃ e, Incidence (p := p) P R s n e) →
    ExactColumns p n d (H P R s n 0 d) := by
  letI := P.derived
  letI := P.braiding
  rintro _ dual ⟨e,he⟩
  obtain ⟨q,hq,ker,_⟩ := exact_with_lifts P R s n S π nat d hd dual e he
  exact ⟨q,hq,ker⟩
end

theorem exact_columns (P : Presentation.{0}) [Preadditive Ho.{0}]
    (R : ConvenientSpectrum.{0}) (S : ℤ → Ho.{0})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))
    (hi : 0 < i) (h : IsCGWH (JamesSplittingSpec.power (p*i) 1)) (hk : k ≤ i) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
    let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
    let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
    ExactColumns p (p*i) (2*i-k) (S k ⟶ underlying P R ⊗ X) := by
  letI := P.derived
  letI := P.braiding
  intro M dual W X
  have stable := stableIncidence (p*i) (Nat.mul_pos hp.out.pos hi)
  let c := initialCoord P R (i*(p*2-2)) (p*i) S π nat dual
  obtain ⟨q,hq,hker⟩ := exact_at_zero (p := p) P R (i*(p*2-2)) (p*i) S π nat
    (2*i-k) (by omega) dual (incidenceFromStable P R _ _ c stable)
  have dim := JamesPowerColumns.degree (p := p) hk
  have hd : degreeAt (p*i) (i*(p*2-2)) (2*i-k) = (k:ℤ) := by unfold degreeAt; omega
  have t := terminal P R (i*(p*2-2)) (p*i) S π h (2*i-k)
  rw [hd] at t
  refine ⟨t.toAddMonoidHom.comp q,t.surjective.comp hq,fun f => ?_⟩
  change t (q f) = 0 ↔ _
  rw [map_eq_zero_iff t t.injective,hker]

/- In degree zero it suffices to match using just the digit of weight
one. We allow arbitrary multiples of p as unmatched single columns.
All such singles are too expensive in the bottom bidegree. -/
namespace Bottom
variable {u w : Word} {N d : ℕ}

inductive Pivot (p : ℕ) : Word → Word → Prop
  | head (b : ℕ) (t : Word) (hb : 0 < b) (h : ¬ p ∣ 1+b) :
      Pivot p (1::b::t) ((1+b)::t)
  | single (a : ℕ) (ha : 1 < a) (h : p ∣ a) {u w} (m : Pivot p u w) :
      Pivot p (a::u) (a::w)
  | pair (a : ℕ) (ha : 1 < a) (h : p ∣ 1+a) {u w} (m : Pivot p u w) :
      Pivot p (1::a::u) (1::a::w)

inductive Free (p : ℕ) : Word → Prop
  | nil : Free p []
  | last : Free p [1]
  | single (a : ℕ) (ha : 1 < a) (h : p ∣ a) {w} (m : Free p w) : Free p (a::w)
  | pair (a : ℕ) (ha : 1 < a) (h : p ∣ 1+a) {w} (m : Free p w) : Free p (1::a::w)

omit hp in
lemma Pivot.size (m : Pivot p u w) : u.sum = w.sum ∧ u.length = w.length+1 := by
  induction m with
  | head => simp [add_assoc]
  | single _ _ _ _ ih => simp [ih.1,ih.2]
  | pair _ _ _ _ ih => simp [ih.1,ih.2]

omit hp in
lemma Pivot.positive (m : Pivot p u w) (hw : Positive w) : Positive u := by
  induction m <;> simp only [Positive,List.mem_cons] at * <;> grind

omit hp in
lemma Pivot.front (m : Pivot p u w) : ∃ b t, u = b::t ∧ 0 < b := by
  cases m <;> simp <;> omega

omit hp in
lemma Pivot.unique {v} (m : Pivot p u w) (m' : Pivot p v w) : u = v := by
  induction m generalizing v with
  | head b t hb h =>
    generalize e : 1+b = c at m'
    cases m' with
    | head a t ha h' =>
      have : b = a := by omega
      subst a
      rfl
    | single a ha h' _ => exact (h (e.symm ▸ h')).elim
    | pair => omega
  | single a ha h m ih =>
    cases m' with
    | head b t hb h' => contradiction
    | single _ _ _ m' => rw [ih m']
    | pair => omega
  | pair a ha h m ih =>
    generalize e : (1 : ℕ) = r at m'
    cases m' with
    | head b t hb _ => omega
    | single => omega
    | pair _ _ _ m' => rw [ih m']

lemma classify {w : Word} (hp3 : 2 < p) (hw : Positive w) :
    Free p w ∨ (∃ t, Pivot p w t) ∨ (∃ t, Pivot p t w) := by
  match w with
  | [] => exact .inl .nil
  | a::l =>
    have ha := hw a (by simp)
    by_cases e : a = 1
    · subst a
      cases l with
      | nil => exact .inl .last
      | cons b t =>
        have hb := hw b (by simp)
        by_cases hd : p ∣ 1+b
        · have := Nat.le_of_dvd (by omega) hd
          have h : 1 < b := by omega
          rcases classify (w := t) hp3 (fun x hx => hw x (by simp [hx])) with f|⟨z,f⟩|⟨z,f⟩
          · exact .inl (.pair b h hd f)
          · exact .inr (.inl ⟨_,.pair b h hd f⟩)
          · exact .inr (.inr ⟨_,.pair b h hd f⟩)
        · exact .inr (.inl ⟨_,.head b t hb hd⟩)
    have h : 1 < a := by omega
    by_cases hd : p ∣ a
    · rcases classify (w := l) hp3 (fun x hx => hw x (by simp [hx])) with f|⟨z,f⟩|⟨z,f⟩
      · exact .inl (.single a h hd f)
      · exact .inr (.inl ⟨_,.single a h hd f⟩)
      · exact .inr (.inr ⟨_,.single a h hd f⟩)
    · obtain ⟨b,hb⟩ : ∃ b, a = 1+b := ⟨a-1,by omega⟩
      subst a
      exact .inr (.inr ⟨_,.head b l (by omega) hd⟩)
termination_by w.length

def weightRank (N a : ℕ) := if a = 1 then 0 else N-a+1
abbrev Prior (N : ℕ) := List.Shortlex (InvImage (· < ·) (weightRank N))

lemma wf (N : ℕ) : WellFounded (Prior N) :=
  List.Shortlex.wf (InvImage.wf _ Nat.lt_wfRel.wf)

lemma pivot_coef (a : ℕ) : coef p 1 a = 0 ↔ p ∣ 1+a := by
  rw [coef,Nat.choose_one_right,ZMod.natCast_eq_zero_iff]

lemma Pivot.triangular (m : Pivot p u w) (hw : w.sum ≤ N) :
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ f : Word → ZMod p, (∀ z, Prior N z w → f z = 0) →
      δ f u = c * f w := by
  induction m with
  | head b t hb h =>
    refine ⟨_,mt (pivot_coef b).mp h,?_⟩
    intro f hf
    rw [face,zero_faces _ _ (by
      intro z hz
      apply hf
      refine List.Shortlex.of_lex (by simp only [List.length_cons] at *; omega) (.rel ?_)
      change weightRank N 1 < weightRank N (1+b)
      rw [weightRank,ite_eq_left rfl,weightRank,ite_eq_right (by omega)]; omega),sub_zero]
  | single a ha h m ih =>
    simp only [List.sum_cons] at hw
    obtain ⟨c,hc,e⟩ := ih (by omega)
    refine ⟨-c,neg_ne_zero.mpr hc,?_⟩
    intro f hf
    obtain ⟨b,l,rfl,hb⟩ := m.front
    have hs := m.size
    simp only [List.sum_cons,List.length_cons] at hs
    rw [face,hf _ (List.Shortlex.of_lex (by simp only [List.length_cons]; omega) (.rel (by
      change weightRank N (a+b) < weightRank N a
      unfold weightRank; split_ifs <;> omega))),mul_zero,e _ (by
        intro z hz
        apply hf
        rcases List.shortlex_def.mp hz with lt|⟨len,lex⟩
        · exact .of_length_lt (by simp [lt])
        · exact .of_lex (by simp [len]) (.cons lex)),zero_sub,neg_mul]
  | pair a ha h m ih =>
    simp only [List.sum_cons] at hw
    obtain ⟨c,hc,e⟩ := ih (by omega)
    refine ⟨c,hc,?_⟩
    intro f hf
    obtain ⟨b,l,rfl,hb⟩ := m.front
    have hs := m.size
    simp only [List.sum_cons,List.length_cons] at hs
    rw [face,(pivot_coef a).mpr h,zero_mul,face,hf _ (List.Shortlex.of_lex
      (by simp only [List.length_cons]; omega) (.cons (.rel (by
        change weightRank N (a+b) < weightRank N a
        unfold weightRank; split_ifs <;> omega)))),mul_zero,e _ (by
        intro z hz
        apply hf
        rcases List.shortlex_def.mp hz with lt|⟨len,lex⟩
        · exact .of_length_lt (by simp [lt])
        · exact .of_lex (by simp [len]) (.cons (.cons lex))),zero_sub,zero_sub,neg_neg]

def test (p : ℕ) : ℕ → Word
  | 0 => []
  | i+1 => 1 :: (p-1) :: test p i

lemma lower_bound (h : Free p w) : p*w.length ≤ 2*w.sum+(p-2) := by
  have hp' := hp.out.two_le
  induction h with
  | nil => simp
  | last => simp; omega
  | single a ha hd _ ih =>
    have := Nat.le_of_dvd (by omega) hd
    simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega
  | pair a ha hd _ ih =>
    have := Nat.le_of_dvd (by omega) hd
    simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega

lemma only_test (h : Free p w) (hl : w.length = 2*i) (hs : w.sum ≤ p*i) :
    w = test p i := by
  have hp' := hp.out.two_le
  induction h generalizing i with
  | nil => simp at hl; subst i; rfl
  | last => simp at hl; omega
  | @single a ha hd w hw ih =>
    have := Nat.le_of_dvd (by omega) hd
    have e := lower_bound hw
    have eq := congrArg (p * ·) hl
    simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one] at eq hs
    rw [mul_left_comm p 2 i] at eq
    omega
  | @pair a ha hd w hw ih =>
    have := Nat.le_of_dvd (by omega) hd
    have e := lower_bound hw
    cases i with
    | zero => simp at hl
    | succ i =>
      simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one] at hl hs
      have hlen : w.length = 2*i := by omega
      rw [hlen,mul_left_comm p 2 i] at e
      have ha' : a = p-1 := by
        by_contra he
        obtain ⟨b,hb⟩ := hd
        have hb' : 2 ≤ b := by
          by_contra! hb'
          interval_cases b <;> simp at hb <;> omega
        have := Nat.mul_le_mul_left p hb'
        omega
      rw [test,ih hlen (by omega),ha']

lemma twos (hw : Pure (2*i) (2*i) w) : w = test 2 i := by
  have aux (l : Word) (h : Positive l) : l.length ≤ l.sum := by
    induction l with
    | nil => simp
    | cons a t ih =>
      have := h a (by simp)
      have := ih (fun x hx => h x (by simp [hx]))
      simp only [List.length_cons,List.sum_cons]; omega
  induction i generalizing w with
  | zero =>
    have := hw.2.2
    simp at this
    exact this
  | succ i ih =>
    obtain ⟨h,hs,hl⟩ := hw
    rcases w with _|⟨a,_|⟨b,t⟩⟩
    · simp at hl
    · simp at hl; omega
    have ha := h a (by simp)
    have hb := h b (by simp)
    have ht : Positive t := fun x hx => h x (by simp [hx])
    have := aux t ht
    simp only [List.length_cons,List.sum_cons] at hs hl
    rw [test,ih ⟨ht,by omega,by omega⟩,show a = 1 by omega,show b = 1 by omega]
lemma coeff_assoc (a b c : ℕ) :
    coef p a b * coef p (a+b) c = coef p b c * coef p a (b+c) := by
  have h := Nat.choose_mul (n := a+b+c) (k := a+b) (s := a) (by omega)
  rw [show a+b+c-a = b+c by omega,show a+b-a = b by omega,add_assoc] at h
  unfold coef
  rw [← Nat.cast_mul,← Nat.cast_mul,add_assoc]
  exact congrArg (Nat.cast (R := ZMod p)) ((Nat.mul_comm _ _).trans (h.trans (Nat.mul_comm _ _)))

lemma square_zero (f : Word → ZMod p) (w : Word) : δ (δ f) w = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons a l ih =>
    rcases l with _|⟨b,_|⟨c,l⟩⟩
    · rfl
    · simp [δ]
    rw [face,face f (a+b) c l,face _ b c l,face f a (b+c) l]
    have eq : (fun t => δ f (a::b::t)) =
        (fun t => coef p a b * f ((a+b)::t) - δ (fun s => f (a::s)) (b::t)) := rfl
    rw [eq,linear,mul_sub,mul_sub,← mul_assoc,← mul_assoc (coef p b c),coeff_assoc,add_assoc]
    have h := ih (fun s => f (a::s))
    rw [face] at h
    rw [sub_eq_zero.mp h]
    ring

lemma face_local (P : Word → Prop) (f : Word → ZMod p) (u : Word)
    (h : ∀ z : Word, Positive z → z.sum = u.sum → z.length+1 = u.length → P z)
    (hu : Positive u) (hf : ∀ z, P z → f z = 0) : δ f u = 0 := by
  induction u generalizing P f with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b l =>
      have ha := hu a (by simp)
      rw [face,hf _ (h _ (by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · omega
        · exact hu _ (by simp [hj])) (by simp [add_assoc]) (by simp)),mul_zero]
      rw [ih (fun z => P (a::z)) _ (by
        intro z hz hs hl
        exact h _ (by
          intro j hj
          rcases List.mem_cons.mp hj with rfl|hj
          · exact ha
          · exact hz _ hj) (by simp only [List.sum_cons,hs]) (by simp only [List.length_cons] at *; omega))
        (fun j hj => hu _ (by simp [hj])) (fun z => hf (a::z)),sub_zero]

lemma restrict_δ (f : Word → ZMod p) (hu : Pure N (d+1) u) :
    ∀ g : Word → ZMod p, (∀ z, Pure N d z → f z = g z) → δ f u = δ g u := by
  intro g h
  apply sub_eq_zero.mp
  rw [← sub_face]
  exact face_local (Pure N d) _ u (fun z pos hs hl =>
    ⟨pos,hs.trans hu.2.1,Nat.succ.inj (hl.trans hu.2.2)⟩) hu.1
      (fun z hz => sub_eq_zero.mpr (h z hz))

lemma adjust (N : ℕ) (f : Word → ZMod p) (w : Word)
    (prev : ∀ z : Word, Prior N z w → ZMod p) :
    ∃ r : ZMod p, ∀ g : Word → ZMod p, (∀ z h, g z = prev z h) → g w = r →
      ∀ u, Pivot p u w → w.sum ≤ N → δ g u = f u := by
  classical
  by_cases h : ∃ u, Pivot p u w ∧ w.sum ≤ N
  · obtain ⟨u,m,hw⟩ := h
    obtain ⟨c,hc,e⟩ := m.triangular hw
    let b : Word → ZMod p := fun z => if hz : Prior N z w then prev z hz else 0
    refine ⟨(f u - δ b u) / c + b w,?_⟩
    intro g hg he t n _
    rw [← m.unique n]
    have eq := e (g-b) (by intro z hz; simp [b,hz,hg z hz])
    rw [sub_face,Pi.sub_apply,he,add_sub_cancel_right,mul_div_cancel₀ _ hc] at eq
    exact sub_left_inj.mp eq
  · exact ⟨0,fun _ _ _ u m e => (h ⟨u,m,e⟩).elim⟩

lemma normalize (N : ℕ) (f : Word → ZMod p) :
    ∃ g : Word → ZMod p, ∀ u w, Pivot p u w → w.sum ≤ N → (f - δ g) u = 0 := by
  classical
  choose r hr using adjust N f
  let g : Word → ZMod p := (wf N).fix (C := fun _ => ZMod p) r
  refine ⟨g,?_⟩
  intro u w m hw
  have e : g w = r w (fun z _ => g z) := WellFounded.fix_eq _ _ _
  exact sub_eq_zero.mpr (hr w _ g (fun _ _ => rfl) e u m hw).symm

lemma test_boundary (g : Word → ZMod p) (i : ℕ) : δ g (test p i) = 0 := by
  have he : 1+(p-1) = p := by have := hp.out.two_le; omega
  have h₁ : coef p 1 (p-1) = 0 := (pivot_coef _).mpr (by rw [he])
  have h₂ : coef p (p-1) 1 = 0 := by
    rw [coef,← Nat.choose_symm (show p-1 ≤ p-1+1 by omega),Nat.add_sub_cancel_left,
      add_comm]; exact h₁
  induction i generalizing g with
  | zero => rfl
  | succ i ih =>
    rw [test,face,h₁,zero_mul]
    cases i with
    | zero => simp [test,δ]
    | succ i =>
      rw [test,face,h₂,zero_mul,zero_sub,zero_sub,neg_neg]
      exact ih _

lemma detect (f : Word → ZMod p) (hf : Closed p (p*i) (2*i) f)
    (ht : f (test p i) = 0) :
    ∃ g : Word → ZMod p, ∀ w, Pure (p*i) (2*i) w → f w = δ g w := by
  classical
  by_cases h2 : p = 2
  · subst p
    exact ⟨0,fun w hw => by rw [twos hw,ht,zero_δ]⟩
  obtain ⟨g,hg⟩ := normalize (p*i) f
  let b := f - δ g
  have hb : Closed p (p*i) (2*i) b := by
    intro u hu
    unfold b
    rw [sub_face,hf _ hu,square_zero,sub_zero]
  have ht' : b (test p i) = 0 := by simp [b,ht,test_boundary]
  refine ⟨g,?_⟩
  suffices ∀ w, Pure (p*i) (2*i) w → b w = 0 from fun w hw => sub_eq_zero.mp (this w hw)
  intro w
  induction w using (wf (p*i)).induction with
  | h w ih =>
    intro hw
    rcases classify (p := p) (by have := hp.out.two_le; omega) hw.1 with h|⟨z,m⟩|⟨u,m⟩
    · rw [only_test h hw.2.2 hw.2.1.le,ht']
    · exact hg w z m (m.size.1.symm.trans hw.2.1).le
    have hu : Pure (p*i) (2*i+1) u :=
      ⟨m.positive hw.1,m.size.1.trans hw.2.1,by rw [m.size.2,hw.2.2]⟩
    obtain ⟨c,hc,e⟩ := m.triangular hw.2.1.le
    let a : Word → ZMod p := fun z => if Pure (p*i) (2*i) z then b z else 0
    have h := e a (by
      intro t lt
      by_cases h : Pure (p*i) (2*i) t
      · simp [a,h,ih t lt h]
      · simp [a,h])
    rw [restrict_δ a hu b (by intro t h; simp [a,h]),hb _ hu] at h
    simpa [a,hw] using (mul_eq_zero.mp h.symm).resolve_left hc

theorem cyclic {G : Type*} [AddCommGroup G] (h : Comparison p (p*i) (2*i) G) :
    ∃ y : G, ∀ z : G, ∃ n : ℕ, z = n • y := by
  classical
  obtain ⟨q,hq,kill⟩ := h
  by_cases hy : ∃ a : cycles p (p*i) (2*i), a.val (test p i) ≠ 0
  · obtain ⟨a,ha⟩ := hy
    refine ⟨q a,fun z => ?_⟩
    obtain ⟨b,rfl⟩ := hq z
    let c := b.val (test p i) / a.val (test p i)
    let r := b - c.val • a
    have hz : r.val (test p i) = 0 := by
      change b.val (test p i) - c.val • a.val (test p i) = 0
      rw [nsmul_eq_mul,ZMod.natCast_zmod_val]; unfold c; rw [div_mul_cancel₀ _ ha,sub_self]
    obtain ⟨g,hg⟩ := detect r.val r.property hz
    refine ⟨c.val,sub_eq_zero.mp ?_⟩
    rw [← map_nsmul,← map_sub]
    exact kill r g hg
  · refine ⟨0,fun z => ?_⟩
    obtain ⟨b,rfl⟩ := hq z
    obtain ⟨g,hg⟩ := detect b.val b.property (by by_contra h; exact hy ⟨b,h⟩)
    exact ⟨0,by rw [kill b g hg,zero_smul]⟩

end Bottom

/-- Only the case of nonzero bottom homology requires a geometric
calculation. A generator is obtained from the actual column filtration. -/
def GeometricExpansion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
  ∀ (P : Presentation.{0}) [Preadditive Ho.{0}],
    letI := P.derived
    letI := P.braiding
    ∀ hF : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p)),
    let E := underlying P (OrthogonalSpec.restrict (EMSpec.HSp hF))
    ∀ [M : MonObj E] [IsCommMonObj E] (S : ℤ → Ho.{0})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
      (u : S 0 ≅ 𝟙_ Ho.{0}) (m : Join S) (a : Words E S p),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) →
      derivedProduct P p hF M →
      Duality E S (field.{0} p) → presentation E S u m p a →
      ∀ i : ℕ, 0 < i →
        ∀ h : IsCGWH (JamesSplittingSpec.power (p*i) 1),
        let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
        let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
        ∀ y : S 0 ⟶ E ⊗ X, y ≠ 0 →
          ∃ v : ∀ k, Index p k → (S (k : ℕ) ⟶ E ⊗ X),
            (∀ l, v 0 l = y) ∧ BetaExpansion v i ∧ PowerExpansion v i

theorem of_geometric_expansion (calcGeom : GeometricExpansion) :
    JamesPowerLoweringSpec.result := by
  intro p hp P pre
  let := P.derived
  let := P.braiding
  intro hF E M comm S π u m a nat prod dual pres i hi h W X
  have hq := JamesPowerColumns.result p P hF S π u m a nat prod dual pres i hi h 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at hq
  obtain ⟨y,hy⟩ := Bottom.cyclic hq
  by_cases hz : y = 0
  · let v : ∀ k, Index p k → (S (k : ℕ) ⟶ E ⊗ X) := fun _ _ => 0
    letI add : (tensorLeft (𝟙_ Ho.{0})).Additive := Functor.additive_of_iso (MonoidalCategory.leftUnitorNatIso _).symm
    refine ⟨v,fun _ z => by simpa [hz,v] using hy z,rules_of_expansions v ?_ ?_⟩
    · intro k hk _ _
      refine ⟨𝟙_ _,add,0,0,?_⟩
      · intro j hj
        refine ⟨fun _ => 1,fun _ => one_ne_zero,?_⟩
        simp [v]
    · intro k hk _ m hm _ d
      refine ⟨𝟙_ _,add,0,0,?_⟩
      · intro j
        refine ⟨fun _ => 0,by simp [v],fun e => ⟨1,one_ne_zero,by simp [v]⟩⟩
  · obtain ⟨v,hv,hb,hw⟩ := calcGeom p P hF S π u m a nat prod dual pres i hi h y hz
    exact ⟨v,fun l z => by rw [hv]; exact hy z,rules_of_expansions v hb hw⟩

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering
open MilnorSpec Lowering JamesPowerColumns.Cells.Sequence Bar
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open TriangleSpec JamesPowerOperationsSpec TheoriesSpec ModOperationsSpec
namespace Integral
variable {p k i : ℕ} [hp : Fact p.Prime]
set_option maxHeartbeats 1200000

/-- Integral cochains, with the same merge differential as the attaching maps. -/
abbrev Co := Word → ℤ

def atom (p r : ℕ) (f : Co) : Co
  | [] => 0
  | a::w => if a = p^(r+1) then f w else 0

def divCoeff (p r a b : ℕ) : ℤ :=
  if a+b = p^(r+1) then ((a+b).choose a / p : ℕ) else 0

def pair (p r : ℕ) (f : Co) : Co
  | [] | [_] => 0
  | a::b::w => divCoeff p r a b * f w

def empty : Co := fun w => if w = [] then 1 else 0

lemma exact_div (r a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (p : ℤ) * divCoeff p r a b =
    if a+b = p^(r+1) then ((a+b).choose a : ℤ) else 0 := by
  unfold divCoeff
  split
  · rename_i h
    rw [← Nat.cast_mul,Nat.mul_div_cancel' (show p ∣ (a+b).choose a by
      rw [h]; exact hp.out.dvd_choose_pow ha.ne' (by omega))]
  · simp

lemma assoc (r a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((a+b).choose a : ℤ) * divCoeff p r (a+b) c =
    ((b+c).choose b : ℤ) * divCoeff p r a (b+c) := by
  apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  rw [mul_left_comm (p : ℤ),mul_left_comm (p : ℤ) (((b+c).choose b) : ℤ),
    exact_div r _ c (by omega) hc,exact_div r a _ ha (by omega),add_assoc]
  split
  · have h := Nat.choose_mul (n := a+b+c) (k := a+b) (s := a) (by omega)
    rw [show a+b+c-a = b+c by omega,show a+b-a = b by omega,add_assoc] at h
    rw [← Nat.cast_mul,← Nat.cast_mul]
    exact congrArg (Nat.cast (R := ℤ)) ((Nat.mul_comm _ _).trans (h.trans (Nat.mul_comm _ _)))
  · simp

lemma zero (w : Word) : aux 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b t => rw [aux,show (fun z => (0 : Co) (a::z)) = 0 by rfl,ih]; simp

lemma scale (c : ℤ) (f : Co) (w : Word) :
    aux (fun t => c * f t) w = c * aux f w := by
  induction w generalizing f with
  | nil => simp [aux]
  | cons a l ih =>
    cases l with
    | nil => simp [aux]
    | cons b t => rw [aux,aux,ih (fun z => f (a::z))]; ring

lemma atom_face (r a : ℕ) (f : Co) (w : Word) (ha : 0 < a) (hw : Positive w) :
    aux (atom p r f) (a::w) =
      p * pair p r f (a::w) - atom p r (aux f) (a::w) := by
  cases w with
  | nil => simp [aux,pair,atom]
  | cons b t =>
    rw [aux,pair,← mul_assoc,exact_div r a b ha (hw b (by simp)),atom,atom]
    have e : (fun z => atom p r f (a::z)) = if a = p^(r+1) then f else 0 := by
      funext z; split <;> simp_all [atom]
    rw [e]
    split_ifs <;> simp [zero]

lemma pair_face (r : ℕ) (f : Co) (w : Word) (hw : Positive w) :
    aux (pair p r f) w = pair p r (aux f) w := by
  rcases w with _|⟨a,_|⟨b,_|⟨c,w⟩⟩⟩
  · rfl
  · rfl
  · simp [aux,pair]
  rw [aux,aux]
  simp only [pair,scale,← mul_assoc,assoc r a b c (hw a (by simp))
    (hw b (by simp)) (hw c (by simp)),sub_sub_cancel]

def pad (p : ℕ) : ℕ → Co → Co
  | 0, f => f
  | n+1, f => pair p 0 (pad p n f)

lemma pad_face (i : ℕ) (f : Co) (w : Word) (hw : Positive w) :
    aux (pad p i f) w = pad p i (aux f) w := by
  induction i generalizing w with
  | zero => rfl
  | succ i ih =>
    rw [pad,pad,pair_face _ _ _ hw]
    rcases w with _|⟨a,_|⟨b,w⟩⟩
    · rfl
    · rfl
    rw [pair,pair,ih w (fun x hx => hw x (by simp [hx]))]

lemma empty_face : aux empty = 0 := by
  funext w
  rcases w with _|⟨a,_|⟨b,t⟩⟩
  · rfl
  · rfl
  rw [aux,show (fun z => empty (a::z)) = 0 by funext; simp [empty],zero]
  simp [empty]

def wedge (p : ℕ) : List ℕ → Co
  | [] => empty
  | a::t => atom p a (wedge p t)

/-- Put the new even factor in its original position so no commutativity
of juxtaposition on chains is needed. -/
def insertPair (p r : ℕ) : List ℕ → Co
  | [] => pair p r empty
  | a::t => if a < r then atom p a (insertPair p r t) else pair p r (wedge p (a::t))

def sign (l : List ℕ) (r : ℕ) : ℤ := (-1)^l.idxOf r

omit hp in
lemma insert_first (a : ℕ) (l : List ℕ) (ha : ∀ b ∈ l, a < b) :
    insertPair p a l = pair p a (wedge p l) := by
  cases l with
  | nil => rfl
  | cons b t => rw [insertPair,ite_eq_right (not_lt.mpr (ha b (by simp)).le)]

lemma wedge_face (l : List ℕ) (hl : l.Pairwise (· < ·)) (w : Word) (hw : Positive w) :
    aux (wedge p l) w =
      (p : ℤ) * ∑ r ∈ l.toFinset, sign l r * insertPair p r (l.erase r) w := by
  induction l generalizing w with
  | nil => simp [wedge,empty_face]
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    have hn : a ∉ t := fun h => (lt_irrefl a) (hl.1 a h)
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hn),List.erase_cons_head,
      insert_first a t hl.1,show sign (a::t) a = 1 by simp [sign],one_mul,wedge]
    have hs : (∑ r ∈ t.toFinset, sign (a::t) r * insertPair p r ((a::t).erase r) w) =
        ∑ r ∈ t.toFinset, -(sign t r * atom p a (insertPair p r (t.erase r)) w) := by
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have h := hl.1 r (List.mem_toFinset.mp hr)
      rw [List.erase_cons_tail (by simpa using h.ne),insertPair,ite_eq_left h]
      simp [sign,h.ne,pow_succ]
    rw [hs,Finset.sum_neg_distrib]
    cases w with
    | nil => simp [atom,pair,aux]
    | cons b w =>
      rw [atom_face _ _ _ _ (hw b (by simp)) (fun x hx => hw x (by simp [hx]))]
      have h := ih hl.2 w (fun x hx => hw x (by simp [hx]))
      by_cases e : b = p^(a+1)
      · simp only [atom,ite_eq_left e,h]; ring
      · simp [atom,e]

omit hp in
lemma pad_sum (n : ℕ) (l : List ℕ) (w : Word) :
    pad p n (fun u => (p : ℤ) * ∑ r ∈ l.toFinset, sign l r * insertPair p r (l.erase r) u) w =
    (p : ℤ) * ∑ r ∈ l.toFinset, sign l r * pad p n (insertPair p r (l.erase r)) w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rcases w with _|⟨a,_|⟨b,t⟩⟩
    · simp [pad,pair]
    · simp [pad,pair]
    simp only [pad,pair,ih]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring

omit hp in
lemma pad_congr {f g : Co} (n : ℕ) (h : ∀ w, Positive w → f w = g w)
    (w : Word) (hw : Positive w) : pad p n f w = pad p n g w := by
  induction n generalizing w with
  | zero => exact h w hw
  | succ n ih =>
    rcases w with _|⟨a,_|⟨b,t⟩⟩
    · rfl
    · rfl
    simp only [pad,pair,ih t (fun x hx => hw x (by simp [hx]))]

lemma exterior_face (n : ℕ) (l : List ℕ) (hl : l.Pairwise (· < ·)) (w : Word) (hw : Positive w) :
    aux (pad p n (wedge p l)) w =
    (p : ℤ) * ∑ r ∈ l.toFinset, sign l r * pad p n (insertPair p r (l.erase r)) w := by
  rw [pad_face _ _ _ hw,← pad_sum]
  exact pad_congr n (wedge_face l hl) w hw

def Divisible (p : ℕ) (f : Co) := ∀ w, Positive w → (p : ℤ) ∣ aux f w

lemma Divisible.atom {f : Co} (hf : Divisible p f) (r : ℕ) : Divisible p (Integral.atom p r f) := by
  rintro (_|⟨a,w⟩) hw
  · exact dvd_zero _
  have h : Positive w := fun x hx => hw x (by simp [hx])
  rw [atom_face _ _ _ _ (hw a (by simp)) h]
  apply dvd_sub (dvd_mul_right _ _)
  rw [Integral.atom]; split
  · exact hf w h
  · exact dvd_zero _

lemma Divisible.pair {f : Co} (hf : Divisible p f) (r : ℕ) : Divisible p (Integral.pair p r f) := by
  intro w hw
  rw [pair_face r f w hw]
  rcases w with _|⟨a,_|⟨b,w⟩⟩
  · exact dvd_zero _
  · exact dvd_zero _
  exact dvd_mul_of_dvd_right (hf w (fun x hx => hw x (by simp [hx]))) _

lemma wedge_div (l : List ℕ) : Divisible p (wedge p l) := by
  induction l with
  | nil => intro w _; simp [wedge,empty_face]
  | cons a t ih => exact ih.atom a

lemma insert_div (r : ℕ) (l : List ℕ) : Divisible p (insertPair p r l) := by
  induction l with
  | nil => exact (wedge_div []).pair r
  | cons a t ih =>
    rw [insertPair]; split
    · exact ih.atom a
    · exact (wedge_div _).pair r

/-- At two, the polynomial at level r is a single column of size 2^r.
At odd primes it is the divided pair of total size p^(r+1). -/
def factors (p : ℕ) : List ℕ → List ℕ → Co
  | [], l => wedge p l
  | a::t, l =>
    if p = 2 then atom p (a-1) (factors p t l)
    else if t = [] then insertPair p a l else pair p a (factors p t l)

lemma factors_div (s l : List ℕ) : Divisible p (factors p s l) := by
  induction s with
  | nil => exact wedge_div _
  | cons a t ih =>
    rw [factors]; split
    · exact ih.atom _
    split
    · exact insert_div _ _
    · exact ih.pair _

def cost (p a : ℕ) := if p = 2 then p^(a-1) else p^a

def padding (i : ℕ) (j : Index p k) :=
  i - ((j.val.1.map (cost p)).sum + (j.val.2.map (p^·)).sum)

def rep (i : ℕ) (j : Index p k) : Co := pad p (padding i j) (factors p j.val.1 j.val.2)

lemma rep_div (i : ℕ) (j : Index p k) : Divisible p (rep i j) := by
  unfold rep
  induction padding i j with
  | zero => exact factors_div _ _
  | succ n ih => exact ih.pair _

def cycle (i : ℕ) (j : Index p k) : cycles p (p*i) (2*i-k) :=
  ⟨fun w => (rep i j w : ZMod p),by
    intro u hu
    rw [← reduceAux]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (rep_div i j u hu.1)⟩

lemma poly_cost (a : ℕ) (ha : 0 < a) :
    2 * cost p a = xiDeg p a + (if p = 2 then 1 else 2) ∧ cost p a ≤ xiDeg p a := by
  have h := hp.out.two_le
  have hpow := Nat.pow_le_pow_right hp.out.pos (show 1 ≤ a by omega)
  rw [pow_one] at hpow
  by_cases e : p = 2
  · subst p
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    simp only [xiDeg,cost,ite_true,pow_succ,Nat.succ_sub_one] at *
    omega
  simp only [xiDeg,cost,ite_eq_right e]
  omega

lemma wedge_cost (l : List ℕ) :
    2 * (l.map (p^·)).sum = (l.map (tauDeg p)).sum + l.length ∧
      (l.map (p^·)).sum ≤ (l.map (tauDeg p)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have := Nat.one_le_pow a p hp.out.pos
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    unfold tauDeg at *
    omega

lemma list_cost (l : List ℕ) (hl : Positive l) :
    2 * (l.map (cost p)).sum = (l.map (xiDeg p)).sum + l.length * (if p = 2 then 1 else 2) ∧
      (l.map (cost p)).sum ≤ (l.map (xiDeg p)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have := poly_cost (p := p) a (hl a (by simp))
    have h := ih (fun x hx => hl x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    omega

lemma enough (j : Index p k) (hk : k ≤ i) :
    (j.val.1.map (cost p)).sum + (j.val.2.map (p^·)).sum ≤ i := by
  exact (Nat.add_le_add (list_cost (p := p) _ j.property.1).2
    (wedge_cost (p := p) _).2).trans (j.property.2.2.2.2.le.trans hk)

lemma index_zero (j : Index p 0) : j.val.1 = [] ∧ j.val.2 = [] := by
  have h := j.property.2.2.2.2
  have he := wedge_cost (p := p) j.val.2
  have ht := list_cost (p := p) _ j.property.1
  have ha := enough j (Nat.le_refl _)
  rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff]
  split_ifs at ht <;> omega

lemma pad_test (n : ℕ) : pad p n empty (Bottom.test p n) = 1 := by
  induction n with
  | zero => simp [pad,empty,Bottom.test]
  | succ n ih =>
    have e : 1+(p-1) = p := by have := hp.out.two_le; omega
    rw [pad,Bottom.test,pair,ih]
    simp [divCoeff,e,Nat.div_self hp.out.pos]

lemma bottom_test (i : ℕ) (j : Index p 0) : (cycle i j).val (Bottom.test p i) = 1 := by
  obtain ⟨h₁,h₂⟩ := index_zero j
  change (rep i j (Bottom.test p i) : ZMod p) = _
  simp [rep,padding,h₁,h₂,factors,wedge,pad_test]

lemma pad_change (j : Index p k) (hj : j.val.1.length = 0) (hk : k ≤ i)
    (r : {r // r ∈ j.val.2}) :
    padding i (exteriorTarget j hj r) = padding i j + (if r.val = 0 then 1 else 0) := by
  have hn : p ≠ 2 := fun e => by
    have := r.property
    simp [j.property.2.2.2.1 e] at this
  have hs := ((List.perm_cons_erase r.property).map (p^·)).sum_eq
  rw [List.map_cons,List.sum_cons] at hs
  have hb := enough j hk
  change i - (((betaLetter r.val).map (cost p)).sum +
    ((j.val.2.erase r.val).map (p^·)).sum) = _
  unfold padding
  simp only [List.length_eq_zero_iff.mp hj,List.map_nil,List.sum_nil,zero_add,hs] at hb ⊢
  by_cases h : r.val = 0
  · simp [betaLetter,h] at hb ⊢; omega
  · simp [betaLetter,h,cost,hn]

omit hp in
lemma insert_zero (l : List ℕ) : insertPair p 0 l = pair p 0 (wedge p l) := by
  cases l with
  | nil => rfl
  | cons a t => simp [insertPair]

omit hp in
lemma add_pad (n : ℕ) (f : Co) : pad p (n+1) f = pad p n (pair p 0 f) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (pair p 0) ih

lemma rep_replace (j : Index p k) (hj : j.val.1.length = 0) (hk : k ≤ i)
    (r : {r // r ∈ j.val.2}) :
    rep i (exteriorTarget j hj r) =
      pad p (padding i j) (insertPair p r.val (j.val.2.erase r.val)) := by
  have hn : p ≠ 2 := fun e => by
    have := r.property
    simp [j.property.2.2.2.1 e] at this
  rw [rep,pad_change j hj hk]
  change pad p _ (factors p (betaLetter r.val) (j.val.2.erase r.val)) = _
  by_cases h : r.val = 0
  · simp only [h,betaLetter,ite_true,factors,add_pad,insert_zero]
  · simp [h,betaLetter,factors,hn]

/-- The integral cellular coboundary is exactly p times the signed
replacement sum, including replacement of level zero by padding. -/
theorem bockstein_formula (j : Index p k) (hj : j.val.1.length = 0) (hk : k ≤ i)
    (w : Word) (hw : Positive w) :
    aux (rep i j) w =
      (p : ℤ) * ∑ r ∈ j.val.2.toFinset.attach, sign j.val.2 r.val *
        rep i (exteriorTarget j hj ⟨r.val,List.mem_toFinset.mp r.property⟩) w := by
  simp only [rep_replace j hj hk]
  rw [Finset.sum_attach j.val.2.toFinset (fun r =>
      sign j.val.2 r * pad p (padding i j) (insertPair p r (j.val.2.erase r)) w)]
  rw [rep,List.length_eq_zero_iff.mp hj,factors]
  exact exterior_face _ _ j.property.2.2.1 w hw

variable {N d : ℕ}

lemma aux_sub (f g : Co) (w : Word) : aux (f-g) w = aux f w - aux g w := by
  induction w generalizing f g with
  | nil => simp [aux]
  | cons a l ih =>
    cases l with
    | nil => simp [aux]
    | cons b t =>
      simp only [aux,Pi.sub_apply]
      have h := ih (fun z => f (a::z)) (fun z => g (a::z))
      change aux (fun z => f (a::z) - g (a::z)) (b::t) = _ at h
      rw [h]; ring

lemma aux_add (f g : Co) (w : Word) : aux (f+g) w = aux f w + aux g w := by
  have h := aux_sub (f+g) g w
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

lemma cancel_merge (a b c : ℕ) :
    ((a+b).choose a : ℤ) * (a+b+c).choose (a+b) =
    ((b+c).choose b : ℤ) * (a+(b+c)).choose a := by
  have h := Nat.choose_mul (n := a+b+c) (k := a+b) (s := a) (by omega)
  rw [show a+b+c-a = b+c by omega,show a+b-a = b by omega,add_assoc] at h
  rw [← Nat.cast_mul,← Nat.cast_mul,add_assoc]
  exact congrArg (Nat.cast (R := ℤ)) ((Nat.mul_comm _ _).trans (h.trans (Nat.mul_comm _ _)))

lemma aux_sq (f : Co) (w : Word) : aux (aux f) w = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons a l ih =>
    rcases l with _|⟨b,_|⟨c,l⟩⟩
    · rfl
    · simp [aux]
    have e : (fun t => aux f (a::b::t)) =
        (fun t => ((a+b).choose a : ℤ) * f ((a+b)::t)) -
          (fun t => aux (fun s => f (a::s)) (b::t)) := rfl
    have h := ih (fun s => f (a::s))
    rw [aux] at h
    conv_lhs =>
      rw [aux]
      lhs; rhs; rw [aux]
    conv_lhs =>
      rhs; rw [aux]
      lhs; rhs; rw [aux]
    rw [e,aux_sub,scale,mul_sub,mul_sub,← mul_assoc,
      ← mul_assoc (((b+c).choose b) : ℤ),cancel_merge,add_assoc,sub_eq_zero.mp h]
    ring

lemma local_zero (f : Co) (w : Word) (hw : Pure N (d+1) w)
    (hf : ∀ z, Pure N d z → f z = 0) : aux f w = 0 := by
  induction w generalizing f N d with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b t =>
      have ha := hw.1 a (by simp)
      obtain ⟨pos,hs,hl⟩ := hw
      simp only [List.sum_cons,List.length_cons] at hs hl
      rw [aux,hf _ ⟨by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · omega
        · exact pos _ (by simp [hj]),by simp [add_assoc,← hs],by simp; omega⟩,mul_zero]
      rw [ih (N := N-a) (d := d-1) _ ⟨fun x hx => pos x (by simp [hx]),
        by simp; omega,by simp; omega⟩ (by
          intro z hz
          exact hf _ ⟨by
            intro x hx
            rcases List.mem_cons.mp hx with rfl|hx
            · exact ha
            · exact hz.1 x hx,by rw [List.sum_cons,hz.2.1]; omega,
              by rw [List.length_cons,hz.2.2]; omega⟩),sub_zero]

lemma local_eq (f g : Co) (w : Word) (hw : Pure N (d+1) w)
    (hf : ∀ z, Pure N d z → f z = g z) : aux f w = aux g w := by
  rw [← sub_eq_zero,← aux_sub]
  exact local_zero _ _ hw (fun z hz => sub_eq_zero.mpr (hf z hz))

def up (f : Word → ZMod p) : Co := fun w => (f w).val
lemma up_cast (f : Word → ZMod p) (w : Word) : (up f w : ZMod p) = f w := by
  simp [up]

def divided (p : ℕ) (f : Co) : Co := fun w => aux f w / p

lemma divided_eq (a : cycles p N d) (w : Word) (hw : Pure N (d+1) w) :
    (p : ℤ) * divided p (up a.val) w = aux (up a.val) w := by
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,reduceAux]
  simp only [up_cast]
  exact a.property w hw

lemma divided_closed (a : cycles p N d) (w : Word) (hw : Pure N (d+1+1) w) :
    aux (divided p (up a.val)) w = 0 := by
  apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  rw [← scale,local_eq _ (aux (up a.val)) w hw (divided_eq a),aux_sq,mul_zero]

def nextCycle (a : cycles p N d) : cycles p N (d+1) :=
  ⟨fun w => (divided p (up a.val) w : ZMod p),by
    intro w hw
    rw [← reduceAux,divided_closed a w hw,Int.cast_zero]⟩

/-- A relation on two degrees of the column complexes, independent of
choices of integral cochain representatives. -/
def Connect (a : cycles p N d) (b : cycles p N (d+1)) : Prop :=
  ∃ f g : Co, (∀ w, Pure N d w → (f w : ZMod p) = a.val w) ∧
    (∀ w, Pure N (d+1) w → (g w : ZMod p) = b.val w) ∧
    ∀ w, Pure N (d+1) w → aux f w = p * g w

lemma connects (a : cycles p N d) : Connect a (nextCycle a) :=
  ⟨up a.val,divided p (up a.val),fun _ _ => up_cast _ _,fun _ _ => rfl,
    fun w hw => (divided_eq a w hw).symm⟩

lemma Connect.sub {a a' : cycles p N d} {b b' : cycles p N (d+1)}
    (h : Connect a b) (h' : Connect a' b') : Connect (a-a') (b-b') := by
  obtain ⟨f,g,hf,hg,e⟩ := h
  obtain ⟨f',g',hf',hg',e'⟩ := h'
  refine ⟨f-f',g-g',?_,?_,?_⟩
  · intro w hw; rw [Pi.sub_apply,Int.cast_sub,hf w hw,hf' w hw]; rfl
  · intro w hw; rw [Pi.sub_apply,Int.cast_sub,hg w hw,hg' w hw]; rfl
  · intro w hw; rw [aux_sub,e w hw,e' w hw,Pi.sub_apply,mul_sub]

def Boundary (a : cycles p N d) :=
  ∃ g : Word → ZMod p, ∀ w, Pure N d w → a.val w = δ g w

lemma Connect.boundary {a : cycles p N d} {b : cycles p N (d+1)}
    (h : Connect a b) (ha : Boundary a) : Boundary b := by
  obtain ⟨f,g,hf,hg,e⟩ := h
  obtain ⟨z,hz⟩ := ha
  let t : Co := fun w => (f w - aux (up z) w) / p
  have he (w) (hw : Pure N d w) : (p : ℤ) * t w = (f - aux (up z)) w := by
    apply Int.mul_ediv_cancel'
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,hf w hw,hz w hw,reduceAux]
    simp only [up_cast,sub_self]
  refine ⟨fun w => (t w : ZMod p),fun w hw => ?_⟩
  have ht : aux t w = g w := by
    apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
    rw [← scale,local_eq _ _ w hw he,aux_sub,aux_sq,sub_zero,e w hw]
  rw [← reduceAux,ht,hg w hw]

section
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

structure Chart (p N d : ℕ) [Fact p.Prime] (G : Type*) [AddCommGroup G] where
  q : cycles p N d →+ G
  onto : Function.Surjective q
  ker : ∀ a, q a = 0 ↔ Boundary a

variable (A : Chart p N d G) (B : Chart p N (d+1) H)

lemma compatible {a a' : cycles p N d} {b b' : cycles p N (d+1)}
    (h : Connect a b) (h' : Connect a' b') (eq : A.q a = A.q a') : B.q b = B.q b' := by
  rw [← sub_eq_zero,← map_sub,B.ker]
  apply (h.sub h').boundary
  rw [← A.ker,map_sub,eq,sub_self]

/-- Descend the integral connecting homomorphism to the exact column
quotients. Realization by a stable operation is a separate assertion. -/
def beta : G →+ H := by
  let f (x : G) := (A.onto x).choose
  have hf (x : G) : A.q (f x) = x := (A.onto x).choose_spec
  let u (x : G) := B.q (nextCycle (f x))
  have sub (x y : G) : u (x-y) = u x - u y := by
    unfold u
    rw [← map_sub]
    exact compatible A B (connects _) ((connects _).sub (connects _))
      (by rw [map_sub,hf,hf,hf])
  exact {
    toFun := u
    map_zero' := by simpa using sub 0 0
    map_add' := fun x y => by
      have e := sub (x+y) y
      rw [add_sub_cancel_right] at e
      exact (eq_sub_iff_add_eq.mp e).symm }

lemma beta_apply {a : cycles p N d} {b : cycles p N (d+1)} (h : Connect a b) :
    beta A B (A.q a) = B.q b :=
  compatible A B (connects _) h (A.onto (A.q a)).choose_spec

lemma chart_of_exact (h : ExactColumns p N d G) : Nonempty (Chart p N d G) := by
  obtain ⟨q,onto,ker⟩ := h
  exact ⟨q,onto,ker⟩
end

section
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {d' : ℕ}

def betaAt (e : d' = d+1) (A : Chart p N d G) (B : Chart p N d' H) : G →+ H :=
  beta A (e ▸ B)

lemma betaAt_apply (e : d' = d+1) (A : Chart p N d G) (B : Chart p N d' H)
    (a : cycles p N d) (b : cycles p N d') (f g : Co)
    (hf : ∀ w, Pure N d w → (f w : ZMod p) = a.val w)
    (hg : ∀ w, Pure N d' w → (g w : ZMod p) = b.val w)
    (h : ∀ w, Pure N d' w → aux f w = p * g w) :
    betaAt e A B (A.q a) = B.q b := by
  subst d'
  exact beta_apply A B ⟨f,g,hf,hg,h⟩

def orientation (p : ℕ) (l : List ℕ) (r : ℕ) : ZMod p := sign l r

lemma orientation_ne (l : List ℕ) (r : ℕ) : orientation p l r ≠ 0 := by
  simp [orientation,sign]

lemma cycle_eval {J : Type} (s : Finset J) (c : J → ZMod p)
    (x : J → cycles p N d) (w : Word) :
    (∑ j ∈ s, (c j).val • x j : cycles p N d).val w =
      ∑ j ∈ s, c j * (x j).val w := by
  let ev : cycles p N d →+ ZMod p := (Pi.evalAddMonoidHom _ w).comp (cycles p N d).subtype
  change ev _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]
  rfl

theorem beta_on_exterior (hk : k ≤ i) (hk' : 0 < k)
    (A : Chart p (p*i) (2*i-k) G) (B : Chart p (p*i) (2*i-(k-1)) H)
    (j : Index p k) (hj : j.val.1.length = 0) :
    betaAt (by omega) A B (A.q (cycle i j)) =
      ∑ r ∈ j.val.2.toFinset.attach, (orientation p j.val.2 r.val).val •
        B.q (cycle i (exteriorTarget j hj ⟨r.val,List.mem_toFinset.mp r.property⟩)) := by
  let t := j.val.2.toFinset.attach
  let z := fun r : ↥j.val.2.toFinset =>
    exteriorTarget j hj ⟨r.val,List.mem_toFinset.mp r.property⟩
  let c := fun r : ↥j.val.2.toFinset => orientation p j.val.2 r.val
  let b := ∑ r ∈ t, (c r).val • cycle i (z r)
  have he : B.q b = ∑ r ∈ t, (c r).val • B.q (cycle i (z r)) := by
    unfold b; simp only [map_sum,map_nsmul]
  refine Eq.trans ?_ he
  refine betaAt_apply _ A B _ b (rep i j)
    (fun w => ∑ r ∈ t, sign j.val.2 r.val * rep i (z r) w)
    (fun _ _ => rfl) ?_ (fun w hw => bockstein_formula j hj hk w hw.1)
  intro w _
  unfold b
  rw [cycle_eval,Int.cast_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Int.cast_mul]; rfl

lemma test_pure (p i : ℕ) [h : Fact p.Prime] : Pure (p*i) (2*i) (Bottom.test p i) := by
  have hp' := h.out.two_le
  induction i with
  | zero => simp [Bar.Pure,Positive,Bottom.test]
  | succ i ih =>
    rw [Bottom.test]
    refine ⟨?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · omega
      rcases List.mem_cons.mp ha with rfl|ha
      · omega
      exact ih.1 a ha
    · rw [List.sum_cons,List.sum_cons,ih.2.1,Nat.mul_succ]; omega
    · rw [List.length_cons,List.length_cons,ih.2.2]; omega

lemma bottom_nonzero (A : Chart p (p*i) (2*i-0) G) (j : Index p 0) :
    A.q (cycle i j) ≠ 0 := by
  intro h
  obtain ⟨g,hg⟩ := (A.ker _).mp h
  have e := hg _ (test_pure p i)
  rw [bottom_test,Bottom.test_boundary] at e
  exact one_ne_zero e

lemma bottom_generates (A : Chart p (p*i) (2*i-0) G) (j : Index p 0) (x : G) :
    ∃ n : ℕ, x = n • A.q (cycle i j) := by
  obtain ⟨b,rfl⟩ := A.onto x
  let c := b.val (Bottom.test p i)
  let r := b - c.val • cycle i j
  have hz : r.val (Bottom.test p i) = 0 := by
    change b.val (Bottom.test p i) - c.val • (cycle i j).val (Bottom.test p i) = 0
    rw [bottom_test,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_one]
    exact sub_self _
  have h : A.q r = 0 := (A.ker _).mpr (Bottom.detect r.val r.property hz)
  unfold r at h
  rw [map_sub,map_nsmul] at h
  exact ⟨c.val,sub_eq_zero.mp h⟩
end

lemma two_divided (a b r : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (divCoeff 2 r a b : ZMod 2) = if a = 2^r ∧ b = 2^r then 1 else 0 := by
  have hpow : 2^(r+1) = 2^r + 2^r := by rw [pow_succ]; omega
  by_cases e : a+b = 2^(r+1)
  · have hn := Nat.choose_pos (show a ≤ 2^(r+1) by omega)
    have hv := Nat.factorization_choose_prime_pow_add_factorization Nat.prime_two
      (show a ≤ 2^(r+1) by omega) ha.ne'
    have hd : 2 ∣ (2^(r+1)).choose a := Nat.prime_two.dvd_choose_pow ha.ne' (by omega)
    have hzero : (divCoeff 2 r a b : ZMod 2) = 0 ↔
        2 ≤ ((2^(r+1)).choose a).factorization 2 := by
      rw [divCoeff,ite_eq_left e,e,Int.cast_natCast,ZMod.natCast_eq_zero_iff,
        ← Nat.prime_two.pow_dvd_iff_le_factorization hn.ne',pow_two,← Nat.dvd_div_iff_mul_dvd hd]
    split
    · rename_i h
      have : (divCoeff 2 r a b : ZMod 2) ≠ 0 := by
        rw [Ne,hzero,h.1] -- reduce by the exact valuation
        rw [h.1,Nat.factorization_pow_self Nat.prime_two] at hv
        omega
      generalize divCoeff 2 r a b = u at *
      have all : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact all _ this
    · rename_i h
      rw [hzero]
      by_contra! hlt
      have hd' := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mpr
        (show r ≤ a.factorization 2 by omega)
      obtain ⟨c,hc⟩ := hd'
      have hl : c < 2 := by
        by_contra! hge
        have := Nat.mul_le_mul_left (2^r) hge
        omega
      interval_cases c <;> simp at hc <;> omega
  · rw [divCoeff,ite_eq_right e,Int.cast_zero,ite_eq_right (by omega)]

lemma pair_two (r : ℕ) (w : Word) (hw : Positive w) :
    (pair 2 (r+1) empty w : ZMod 2) =
      (atom 2 r (atom 2 r empty) w : ZMod 2) := by
  rcases w with _|⟨a,_|⟨b,t⟩⟩
  · rfl
  · simp [atom,pair]
  rw [pair,Int.cast_mul,two_divided _ _ _ (hw a (by simp)) (hw b (by simp)),atom,atom]
  split_ifs <;> simp_all

lemma pad_mod {f g : Co} (n : ℕ) (h : ∀ w, Positive w → (f w : ZMod p) = (g w : ZMod p))
    (w : Word) (hw : Positive w) : (pad p n f w : ZMod p) = (pad p n g w : ZMod p) := by
  induction n generalizing w with
  | zero => exact h w hw
  | succ n ih =>
    rcases w with _|⟨a,_|⟨b,t⟩⟩
    · rfl
    · rfl
    simp only [pad,pair,Int.cast_mul,ih t (fun x hx => hw x (by simp [hx]))]

omit hp in
lemma pad_scale (n : ℕ) (c : ℤ) (f : Co) (w : Word) :
    pad p n (fun t => c * f t) w = c * pad p n f w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rcases w with _|⟨a,_|⟨b,t⟩⟩
    · simp [pad,pair]
    · simp [pad,pair]
    simp only [pad,pair,ih]; ring

lemma binary_face (n r : ℕ) (w : Word) (hw : Positive w) :
    aux (pad 2 n (atom 2 r empty)) w = 2 * pad 2 n (pair 2 r empty) w := by
  rw [pad_face _ _ _ hw,← pad_scale]
  apply pad_congr n _ w hw
  rintro (_|⟨a,t⟩) ht
  · simp [aux,pair]
  rw [atom_face _ _ _ _ (ht a (by simp)) (fun x hx => ht x (by simp [hx])),empty_face]
  simp [atom]

lemma one_letter (j : Index 2 k) (hj : j.val.1.length = 1) :
    ∃ a, j.val.1 = [a+1] := by
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hj
  have h := j.property.1 b (by simp [hb])
  exact ⟨b-1,by rw [Nat.sub_add_cancel h,hb]⟩

lemma target_one (j : Index 2 k) (z : Index 2 (k-1)) (hz : Step 1 j z)
    (a : ℕ) (ha : j.val.1 = [a+1]) :
    z.val.1 = if a = 0 then [] else [a,a] := by
  obtain ⟨_,hz⟩ := hz
  rw [ite_eq_right (by decide : 1 ≠ 0)] at hz
  obtain ⟨_,r,t,he,hz⟩ := hz
  rw [ha] at he
  have ht := congrArg List.length he
  simp only [List.length_singleton,List.length_append,List.length_map,List.length_replicate] at ht
  rw [hz]
  by_cases h : t.length = 0
  · rw [List.length_eq_zero_iff.mp h,show r = 1 by omega] at he
    simp at he
    simp [copies,List.length_eq_zero_iff.mp h,he]
  · obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp (show t.length = 1 by omega)
    rw [hb,show r = 0 by omega] at he
    simp at he
    have := z.property.1 b (by rw [hz,hb]; simp [copies])
    rw [hb,he,ite_eq_right this.ne']
    rfl

lemma beta_binary {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (hk : k ≤ i) (hk' : 0 < k)
    (A : Chart 2 (2*i) (2*i-k) G) (B : Chart 2 (2*i) (2*i-(k-1)) H)
    (j : Index 2 k) (z : Index 2 (k-1)) (hz : Step 1 j z) :
    betaAt (by omega) A B (A.q (cycle i j)) = B.q (cycle i z) := by
  obtain ⟨a,ha⟩ := one_letter j hz.1
  have ht := target_one j z hz a ha
  have hj : rep i j = pad 2 (padding i j) (atom 2 a empty) := by
    rw [rep,ha,j.property.2.2.2.1 rfl]
    simp [factors,wedge]
  refine betaAt_apply _ _ _ _ _ (rep i j) (pad 2 (padding i j) (pair 2 a empty))
    (fun _ _ => rfl) ?_ ?_
  · intro w hw
    change _ = (rep i z w : ZMod 2)
    have hb := enough j hk
    rw [ha,j.property.2.2.2.1 rfl] at hb
    cases a with
    | zero =>
      simp [cost] at hb
      have e : padding i z = padding i j + 1 := by
        simp [padding,ht,ha,z.property.2.2.2.1 rfl,j.property.2.2.2.1 rfl,cost]; omega
      rw [rep,e,add_pad,ht,z.property.2.2.2.1 rfl]
      rfl
    | succ r =>
      have e : padding i z = padding i j := by
        simp [padding,ht,ha,z.property.2.2.2.1 rfl,j.property.2.2.2.1 rfl,cost,pow_succ]
        omega
      rw [rep,e,ht,z.property.2.2.2.1 rfl]
      simp only [Nat.succ_ne_zero,ite_false,factors,ite_true,Nat.succ_sub_one,wedge]
      exact pad_mod _ (pair_two r) _ hw.1
  · intro w hw
    rw [hj,binary_face _ _ w hw.1,Nat.cast_ofNat]

lemma no_shorter (j : Index 2 k) (hk : 0 < k) : 0 < j.val.1.length := by
  by_contra! h
  exact exterior_nonempty j (by omega) hk (j.property.2.2.2.1 rfl)

section
variable {G : ℕ → Type*} [∀ n, AddCommGroup (G n)]

abbrev Charts (p i : ℕ) [Fact p.Prime] (G : ℕ → Type*) [∀ n, AddCommGroup (G n)] :=
  ∀ k : ℕ, k ≤ i → Chart p (p*i) (2*i-k) (G k)

def family (A : Charts p i G) (k : ℕ) (j : Index p k) : G k :=
  if h : k ≤ i then (A k h).q (cycle i j) else 0

def connecting (A : Charts p i G) (k : ℕ) (hk : 0 < k) (hi : k ≤ i) : G k →+ G (k-1) :=
  betaAt (by omega) (A k hi) (A (k-1) (by omega))

lemma family_zero (A : Charts p i G) (j : Index p 0) :
    family A 0 j ≠ 0 ∧ ∀ x, ∃ n : ℕ, x = n • family A 0 j := by
  rw [family,dite_eq_left (Nat.zero_le _)]
  exact ⟨bottom_nonzero _ _,bottom_generates _ _⟩

lemma family_exterior (A : Charts p i G) (hk : 0 < k) (hi : k ≤ i)
    (j : Index p k) (hj : j.val.1.length = 0) :
    connecting A k hk hi (family A k j) =
      ∑ r ∈ j.val.2.toFinset.attach, (orientation p j.val.2 r.val).val •
        family A (k-1) (exteriorTarget j hj ⟨r.val,List.mem_toFinset.mp r.property⟩) := by
  simp only [family,dite_eq_left hi,dite_eq_left (show k-1 ≤ i by omega)]
  exact beta_on_exterior hi hk _ _ j hj

lemma family_binary (A : Charts 2 i G) (hk : 0 < k) (hi : k ≤ i)
    (j : Index 2 k) (hj : j.val.1.length = 1) :
    connecting A k hk hi (family A k j) =
      family A (k-1) (powerTarget j 1 (by decide) hj) := by
  simp only [family,dite_eq_left hi,dite_eq_left (show k-1 ≤ i by omega)]
  exact beta_binary hi hk _ _ _ _ (powerTarget_step j 1 (by decide) hj)

lemma beta_square {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup G₂]
    (A : Chart p N d G₀) (B : Chart p N (d+1) G₁) (C : Chart p N (d+1+1) G₂)
    (x : G₀) : beta B C (beta A B x) = 0 := by
  obtain ⟨a,rfl⟩ := A.onto x
  rw [beta_apply A B (connects a)]
  have h : Connect (nextCycle a) 0 :=
    ⟨divided p (up a.val),0,fun _ _ => rfl,fun _ _ => Int.cast_zero,
      fun w hw => by simp [divided_closed a w hw]⟩
  rw [beta_apply B C h,map_zero]

/-- A lift modulo p² is an integral representative whose differential
is divisible by p² on the next pure bidegree. -/
def Lifts (a : cycles p N d) := ∃ f : Co,
  (∀ w, Pure N d w → (f w : ZMod p) = a.val w) ∧
    ∀ w, Pure N (d+1) w → (p : ℤ)^2 ∣ aux f w

lemma lift_iff {G₀ G₁ : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    (A : Chart p N d G₀) (B : Chart p N (d+1) G₁)
    (a : cycles p N d) : Lifts a ↔ beta A B (A.q a) = 0 := by
  constructor
  · rintro ⟨f,hf,hd⟩
    have h : Connect a 0 := by
      refine ⟨f,divided p f,hf,?_,?_⟩
      · intro w hw
        obtain ⟨t,ht⟩ := hd w hw
        change ((aux f w / (p : ℤ) : ℤ) : ZMod p) = 0
        rw [ht,pow_two,mul_assoc,Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.out.ne_zero)]
        simp
      · intro w hw
        exact (Int.mul_ediv_cancel' (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (hd w hw))).symm
    rw [beta_apply A B h,map_zero]
  · rw [beta_apply A B (connects a),B.ker]
    rintro ⟨g,hg⟩
    refine ⟨up a.val - (fun w => (p : ℤ) * up g w),?_,?_⟩
    · intro w _
      simp [up_cast]
    · intro w hw
      have h : (p : ℤ) ∣ divided p (up a.val) w - aux (up g) w := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,reduceAux]
        simp only [up_cast]
        exact sub_eq_zero.mpr (hg w hw)
      rw [aux_sub,scale,← divided_eq a w hw,← mul_sub,pow_two]
      exact mul_dvd_mul_left _ h
end

section
variable {D : Type 1} [Category.{1} D] [MonoidalCategory D] [Preadditive D]
  {E X : D} {S : ℤ → D}

abbrev Groups (E X : D) (S : ℤ → D) := fun k : ℕ => (S k ⟶ E ⊗ X)

def Realized (E X : D) (S : ℤ → D) {k d : ℕ}
    (f : Groups E X S k →+ Groups E X S d) : Prop :=
  ∃ (T : D) (_ : (tensorLeft T).Additive) (a : S d ⟶ T ⊗ S k) (b : T ⊗ E ⟶ E),
    act (S := S) X a b = f

def StableBeta (E X : D) (S : ℤ → D) (A : Charts p i (Groups E X S)) : Prop :=
  ∀ k, ∀ hk : 0 < k, ∀ hi : k ≤ i, Realized E X S (connecting A k hk hi)

lemma betaExpansion_of_stable (A : Charts p i (Groups E X S)) (h : StableBeta E X S A) :
    BetaExpansion (S := S) (family A) i := by
  intro k hk hi _
  obtain ⟨T,add,a,b,e⟩ := h k hk hi
  refine ⟨T,add,a,b,fun j hj => ⟨fun r => orientation p j.val.2 r.val,
    fun _ => orientation_ne _ _,?_⟩⟩
  rw [e]
  exact family_exterior A hk hi j hj

/-- Excludes the Bockstein, also at two. Only the coefficient on a maximal
term is specified. Lower polynomial lengths must be annihilated. -/
def Higher (E X : D) (S : ℤ → D) (A : Charts p i (Groups E X S)) : Prop :=
  ∀ k, 0 < k → k ≤ i → ∀ m : ℕ, ∀ hm : 0 < m, m * dropSize p ≤ k →
    ¬ (p = 2 ∧ m = 1) →
    let d := k - m * dropSize p
    ∃ f : Groups E X S k →+ Groups E X S d, Realized E X S f ∧
      ∀ j : Index p k, (j.val.1.length < m → f (family A k j) = 0) ∧
        ∀ e : j.val.1.length = m, ∃ c : ZMod p, c ≠ 0 ∧
          f (family A k j) = c.val • family A d (powerTarget j m hm e)

lemma powerExpansion_of_stable (A : Charts p i (Groups E X S))
    (h : StableBeta E X S A) (hh : Higher E X S A) : PowerExpansion (S := S) (family A) i := by
  intro k hk hi m hm hmk d
  have ex : ∃ f : Groups E X S k →+ Groups E X S d, Realized E X S f ∧
      ∀ j : Index p k, (j.val.1.length < m → f (family A k j) = 0) ∧
        ∀ e : j.val.1.length = m, ∃ c : ZMod p, c ≠ 0 ∧
          f (family A k j) = c.val • family A d (powerTarget j m hm e) := by
    by_cases h₁ : p = 2 ∧ m = 1
    · obtain ⟨rfl,rfl⟩ := h₁
      refine ⟨connecting A k hk hi,h k hk hi,fun j =>
        ⟨fun e => (Nat.not_lt_of_le (no_shorter j hk) e).elim,fun e => ⟨1,one_ne_zero,?_⟩⟩⟩
      rw [ZMod.val_one,one_smul]
      exact family_binary A hk hi j e
    · exact hh k hk hi m hm hmk h₁
  obtain ⟨f,⟨T,add,a,b,hf⟩,hv⟩ := ex
  refine ⟨T,add,a,b,fun j => ?_⟩
  rw [hf]
  refine ⟨fun s => if s = Finset.range m then f (family A k j) else 0,?_,?_⟩
  · by_cases e : j.val.1.length < m
    · rw [Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_range]; exact e),
        Finset.sum_empty]
      exact (hv j).1 e
    · have hs : Finset.range m ∈ (Finset.range j.val.1.length).powersetCard m :=
        Finset.mem_powersetCard.mpr ⟨Finset.range_mono (le_of_not_gt e),Finset.card_range _⟩
      rw [Finset.sum_eq_single_of_mem _ hs,ite_eq_left rfl]
      exact fun s _ hne => ite_eq_right hne
  · simp only [ite_true]
    exact (hv j).2

theorem action (A : Charts p i (Groups E X S))
    (hb : StableBeta E X S A) (hh : Higher E X S A) : ActionOn p i E X S :=
  ⟨family A,fun j => (family_zero A j).2,
    rules_of_expansions (S := S) (family A) (betaExpansion_of_stable A hb)
      (powerExpansion_of_stable A hb hh)⟩

lemma higher_small (A : Charts p i (Groups E X S)) (hi : i < if p = 2 then 2 else dropSize p) :
    Higher E X S A := by
  intro k hk hki m hm hmk hn
  have hle := Nat.mul_le_mul_right (dropSize p) (show 1 ≤ m from hm)
  rw [one_mul] at hle
  split at hi
  · rename_i h
    subst p
    simp [dropSize] at hmk
    exact (hn ⟨rfl,by omega⟩).elim
  · omega
end

theorem actual_charts (P : Presentation.{0}) [Preadditive Ho.{0}]
    (R : ConvenientSpectrum.{0}) (S : ℤ → Ho.{0})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))
    (hi : 0 < i) (h : IsCGWH (JamesSplittingSpec.power (p*i) 1)) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
    let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
    let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
    Nonempty (Charts p i (Groups (underlying P R) X S)) := by
  let := P.derived
  let := P.braiding
  intro M dual W X
  exact ⟨fun _ hk => (chart_of_exact (exact_columns P R S π nat hi h hk dual)).some⟩

/-- What remains to be identified on a common choice of column
coordinates. No compatibility is inferred from an abstract isomorphism. -/
def StableCalculation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
  ∀ (P : Presentation.{0}) [Preadditive Ho.{0}],
    letI := P.derived
    letI := P.braiding
    ∀ hF : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p)),
    let E := underlying P (OrthogonalSpec.restrict (EMSpec.HSp hF))
    ∀ [M : MonObj E] [IsCommMonObj E] (S : ℤ → Ho.{0})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
      (u : S 0 ≅ 𝟙_ Ho.{0}) (m : Join S) (a : Words E S p),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) →
      derivedProduct P p hF M →
      Duality E S (field.{0} p) → presentation E S u m p a →
      ∀ i : ℕ, 0 < i →
        ∀ h : IsCGWH (JamesSplittingSpec.power (p*i) 1),
        let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
        let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
        ∃ A : Charts p i (Groups E X S), StableBeta E X S A ∧ Higher E X S A

theorem of_stable_calculation (calcGeom : StableCalculation) :
    JamesPowerLoweringSpec.result := by
  intro p hp P pre
  let := P.derived
  let := P.braiding
  intro hF E M comm S π u m a nat prod dual pres i hi h W X
  obtain ⟨A,hb,hh⟩ := calcGeom p P hF S π u m a nat prod dual pres i hi h
  exact action A hb hh

/- A criterion for realizing a homology operation on one spectrum.
The linear relations here live in coefficient homology. This avoids
having to guess a representative for the shifted operation. -/
section
variable {J V : Type*} [AddCommGroup V]

lemma lc_apply {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
      (v : J → W) (c : J →₀ ZMod p) :
      Finsupp.linearCombination (ZMod p) v c = ∑ t ∈ c.support, (c t).val • v t := by
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    exact Finset.sum_congr rfl fun t _ => by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]

lemma interpolate [Module (ZMod p) V] (x : J → V) (y : J → ZMod p)
    (h : ∀ c : J →₀ ZMod p, (∑ t ∈ c.support, (c t).val • x t) = 0 →
      (∑ t ∈ c.support, (c t).val • y t) = 0) :
    ∃ f : V →+ ZMod p, ∀ t, f (x t) = y t := by
  let X := Finsupp.linearCombination (ZMod p) x
  let Y := Finsupp.linearCombination (ZMod p) y
  have ker (c) (hc : X c = 0) : Y c = 0 := by
    unfold X at hc; unfold Y
    rw [lc_apply] at hc ⊢
    exact h c hc
  obtain ⟨s,hs⟩ := X.rangeRestrict.exists_rightInverse_of_surjective X.range_rangeRestrict
  obtain ⟨f,hf⟩ := (Y.comp s).exists_extend
  have hx (c) : f (X c) = Y c := by
    have a : X (s (X.rangeRestrict c)) = X c :=
      congrArg Subtype.val (DFunLike.congr_fun hs (X.rangeRestrict c))
    have b := ker (s (X.rangeRestrict c) - c) (by rw [map_sub,a,sub_self])
    rw [map_sub] at b
    exact (DFunLike.congr_fun hf (X.rangeRestrict c)).trans (sub_eq_zero.mp b)
  exact ⟨f.toAddMonoidHom,fun t => by
    simpa [X,Y] using hx (Finsupp.single t 1)⟩
lemma separates [Module (ZMod p) V] (x y : V)
    (he : ∀ f : V →+ field.{0} p, f x = f y) : x = y := by
  by_contra hn
  have hx : x-y ∉ (⊥ : Submodule (ZMod p) V) := by simpa [sub_eq_zero] using hn
  obtain ⟨g,hg,_⟩ := Submodule.exists_le_ker_of_notMem hx
  apply hg
  rw [map_sub,sub_eq_zero]
  have e := he ((AddEquiv.ulift : field.{0} p ≃+ ZMod p).symm.toAddMonoidHom.comp g.toAddMonoidHom)
  exact congrArg ULift.down e
end

section
variable {D : Type 1} [Category.{1} D] [MonoidalCategory D] [SymmetricCategory D]
  [Preadditive D] {S : ℤ → D} {E X T : D} {d : ℕ}

def probe (a : S d ⟶ T ⊗ S k) (x : S k ⟶ E ⊗ X) (y : X ⟶ S d ⊗ E) :
    S d ⟶ E ⊗ (S d ⊗ T ⊗ E) :=
  a ≫ T ◁ x ≫ (α_ T E X).inv ≫ (T ⊗ E) ◁ y ≫ (α_ (T ⊗ E) (S d) E).inv ≫
    (β_ (T ⊗ E) (S d)).hom ▷ E ≫ (β_ E (S d ⊗ T ⊗ E)).inv

variable [MonObj E] [IsCommMonObj E]
open BraidedCategory

omit [Preadditive D] in
lemma eval_left (y : X ⟶ T ⊗ E) :
    evalMap E y = E ◁ y ≫ (α_ E T E).inv ≫ (β_ E T).hom ▷ E ≫
      (α_ T E E).hom ≫ T ◁ MonObj.mul := by
  rw [evalMap,RightBasisSpec.extend,← braiding_naturality_right_assoc,braiding_tensor_right_hom]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,← whiskerLeft_comp,IsCommMonObj.mul_comm]

lemma probe_eval [(tensorLeft T).Additive] (a : S d ⟶ T ⊗ S k) (b : T ⊗ E ⟶ E)
    (x : S k ⟶ E ⊗ X) (y : X ⟶ S d ⊗ E) :
    probe (S := S) a x y ≫ evalMap E (S d ◁ b) =
      act (S := S) X a b x ≫ evalMap E y := by
  change _ = (a ≫ T ◁ x ≫ (α_ T E X).inv ≫ b ▷ X) ≫ evalMap E y
  rw [probe,evalMap,RightBasisSpec.extend,eval_left]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc,associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc,← braiding_naturality_left,comp_whiskerRight_assoc]

omit [IsCommMonObj E] in
lemma killed (hd : Duality E S (field.{0} p)) (j : ℤ) (Y : D)
    (x : S j ⟶ E ⊗ Y) : p • x = 0 := by
  obtain ⟨c,_,_⟩ := hd.2 j
  let η := (ρ_ (S j)).inv ≫ S j ◁ (MonObj.one (X := E))
  have h : p • η = 0 := c.injective (by
    rw [map_nsmul,map_zero]
    apply ULift.ext
    change p • (c η).down = (0 : ZMod p)
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul])
  apply (cancel_mono (β_ E Y).hom).mp
  rw [Limits.zero_comp,Preadditive.nsmul_comp,← RightBasis.onGenerator (x ≫ _),
      ← Category.assoc,← Preadditive.nsmul_comp,h,Limits.zero_comp]

omit [IsCommMonObj E] in
lemma eval_ext (hd : Duality E S (field.{0} p)) (j : ℤ) (x x' : S j ⟶ E ⊗ X)
    (h : ∀ y : X ⟶ S j ⊗ E, x ≫ evalMap E y = x' ≫ evalMap E y) : x = x' := by
  have he : ∀ f : (S j ⟶ E ⊗ X) →+ field.{0} p, f x = f x' := by
    obtain ⟨c,_,ht⟩ := hd.2 j
    obtain ⟨e,he⟩ := ht X
    intro f
    obtain ⟨y,rfl⟩ := e.surjective f
    rw [he,he,h]
  let m : Module (ZMod p) (S j ⟶ E ⊗ X) := AddCommGroup.zmodModule (killed hd j X)
  exact separates (p := p) x x' he

variable {I : Type*}

def Relations (S : ℤ → D) (E X : D) [MonObj E] {k d : ℕ} (a : S d ⟶ T ⊗ S k)
    (v₀ : I → Groups E X S k) (F : I → Groups E X S d) (p : ℕ) : Prop :=
  ∀ c : (I × (X ⟶ S d ⊗ E)) →₀ ZMod p,
    (∑ t ∈ c.support, (c t).val • probe (S := S) a (v₀ t.1) t.2) = 0 →
    (∑ t ∈ c.support, (c t).val • (F t.1 ≫ evalMap E t.2)) = 0

lemma realize_of_relations (hd : Duality E S (field.{0} p))
    (mul : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) (u : S 0 ≅ 𝟙_ D)
    [(tensorLeft T).Additive] (a : S d ⟶ T ⊗ S k)
    (v₀ : I → Groups E X S k) (F : I → Groups E X S d) (h : Relations S E X a v₀ F p) :
    ∃ b : T ⊗ E ⟶ E, ∀ j, act (S := S) X a b (v₀ j) = F j := by
  obtain ⟨c,_,he⟩ := hd.2 d
  let c' := c.trans AddEquiv.ulift
  let J := I × (X ⟶ S d ⊗ E)
  let r := fun t : J => probe (S := S) a (v₀ t.1) t.2
  let v := fun t : J => c' (F t.1 ≫ evalMap E t.2)
  let m : Module (ZMod p) (S d ⟶ E ⊗ (S d ⊗ T ⊗ E)) := AddCommGroup.zmodModule (killed hd d _)
  obtain ⟨g,hg⟩ := interpolate (p := p) r v (by
    intro z hz
    have hh := congrArg c' (h z hz)
    simp only [map_sum,map_nsmul,map_zero] at hh
    exact hh)
  obtain ⟨e,he⟩ := he (S d ⊗ T ⊗ E)
  obtain ⟨b,hb⟩ := e.surjective (AddEquiv.ulift.symm.toAddMonoidHom.comp g)
  let U := (ModOperations.cancelSphere mul u d).fullyFaithfulFunctor
  let b₀ : T ⊗ E ⟶ E := U.preimage b
  have eq : S d ◁ b₀ = b := U.map_preimage b
  refine ⟨b₀,?_⟩
  intro x
  apply eval_ext hd d
  intro y
  apply c'.injective
  rw [← probe_eval,eq]
  have ha := he b (r (x,y))
  rw [hb] at ha
  exact (congrArg ULift.down ha.symm).trans (hg (x,y))
end

open CategoryTheory.Limits

/-- For these actual spheres, the shift in the test can always be chosen
to be the difference sphere. -/
theorem shifts (P : Presentation.{0}) [Preadditive Ho.{0}] (S : ℤ → Ho.{0})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) :
    letI := P.derived
    (∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) ∧
      ∀ Y : Ho.{0}, (tensorLeft Y).Additive := by
  let := P.derived
  let := P.braiding
  have mul := (ModOperations.Coefficients.sphereSmash P S
    (fun j => (ModOperations.Coefficients.identifySphere P S π nat j).some)).1
  let := RightBasis.coproducts.{0}
  let : HasCoproducts.{0} Ho.{0} := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence P.comparison.inverse
  let adj := RightBasis.leftAdjoints P
  let adjL (Y : Ho.{0}) : (tensorLeft Y).IsLeftAdjoint :=
    ((Adjunction.ofIsLeftAdjoint (tensorRight Y)).ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight Y).symm).isLeftAdjoint
  exact ⟨mul,fun Y => RightBasis.additiveTensor (tensorLeft Y)⟩

section
variable {D : Type 1} [Category.{1} D] [MonoidalCategory D] [SymmetricCategory D]
  [Preadditive D] {S : ℤ → D} {E X : D} [MonObj E] [IsCommMonObj E]

def sourceIso (S : ℤ → D) (mul : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j)))
    (k d : ℕ) : S d ≅ S ((d : ℤ)-k) ⊗ S k :=
  eqToIso (congrArg S (sub_add_cancel (d : ℤ) k).symm) ≪≫ (mul _ _).some.symm

def BetaTest (S : ℤ → D) (E X : D) [MonObj E]
    (mul : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) (A : Charts p i (Groups E X S)) :=
  ∀ k, ∀ hk : 0 < k, ∀ hi : k ≤ i,
    Relations S E X (sourceIso S mul k (k-1)).hom id (connecting A k hk hi) p

def PowerTest (S : ℤ → D) (E X : D) [MonObj E]
    (mul : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) (A : Charts p i (Groups E X S)) :=
  ∀ k, 0 < k → k ≤ i → ∀ m : ℕ, ∀ hm : 0 < m, m * dropSize p ≤ k →
    ¬ (p = 2 ∧ m = 1) →
    let d := k - m * dropSize p
    let J := {j : Index p k // j.val.1.length ≤ m}
    ∃ c : J → ZMod p, (∀ j, c j ≠ 0) ∧
      Relations S E X (sourceIso S mul k d).hom (fun j : J => family A k j.val)
        (fun j => if e : j.val.val.1.length = m then
            (c j).val • family A d (powerTarget j.val m hm e) else 0) p

theorem action_of_tests [∀ Y : D, (tensorLeft Y).Additive]
    (hd : Duality E S (field.{0} p))
    (mul : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) (u : S 0 ≅ 𝟙_ D)
    (A : Charts p i (Groups E X S))
    (hb : BetaTest S E X mul A) (hh : PowerTest S E X mul A) :
    ActionOn p i E X S := by
  apply action A
  · intro k hk hi
    obtain ⟨b,h⟩ := realize_of_relations hd mul u _ _ _ (hb k hk hi)
    exact ⟨_,inferInstance,_,b,AddMonoidHom.ext h⟩
  · intro k hk hi m hm hmk hn d
    obtain ⟨c,hc,r⟩ := hh k hk hi m hm hmk hn
    obtain ⟨b,h⟩ := realize_of_relations hd mul u _ _ _ r
    let a := (sourceIso S mul k d).hom
    refine ⟨act (S := S) X a b,⟨_,inferInstance,a,b,rfl⟩,fun j => ⟨?_,?_⟩⟩
    · intro hj
      simpa [hj.ne] using h ⟨j,hj.le⟩
    · intro e
      exact ⟨_,hc ⟨j,e.le⟩,by simpa [e] using h ⟨j,e.le⟩⟩
end

/-- Integral support before reduction. The empty and padding factors are
included so that the bidegree is exact even at the prime two. -/
def Supported (f : Co) (n d : ℕ) :=
  ∀ w : Word, Positive w → f w ≠ 0 → w.sum = n ∧ w.length = d

lemma Supported.atom {f : Co} (h : Supported f N d) (r : ℕ) :
    Supported (Integral.atom p r f) (p*p^r+N) (1+d) := by
  rintro (_|⟨a,t⟩) hw hn
  · exact (hn rfl).elim
  rw [Integral.atom] at hn
  split at hn
  · rename_i he
    obtain ⟨hs,hl⟩ := h t (fun x hx => hw x (by simp [hx])) hn
    simp [he,hs,hl,pow_succ',Nat.add_comm]
  · contradiction

lemma Supported.pair {f : Co} (h : Supported f N d) (r : ℕ) :
    Supported (Integral.pair p r f) (p*p^r+N) (2+d) := by
  rintro (_|⟨a,_|⟨b,t⟩⟩) hw hn
  · exact (hn rfl).elim
  · exact (hn rfl).elim
  rw [Integral.pair,divCoeff] at hn
  split at hn
  · rename_i he
    obtain ⟨hs,hl⟩ := h t (fun x hx => hw x (by simp [hx])) (right_ne_zero_of_mul hn)
    rw [pow_succ'] at he
    simp only [List.sum_cons,List.length_cons]
    omega
  · simp at hn

lemma empty_supported : Supported empty 0 0 := by
  intro w _ h
  simp [empty] at h
  simp [h]

lemma wedge_support (l : List ℕ) : Supported (wedge p l) (p*(l.map (p^·)).sum) l.length := by
  induction l with
  | nil => simpa [wedge] using empty_supported
  | cons a t ih => simpa [wedge,Nat.mul_add,Nat.add_comm] using ih.atom (p := p) a

lemma insert_support (r : ℕ) (l : List ℕ) :
    Supported (insertPair p r l) (p*p^r+p*(l.map (p^·)).sum) (2+l.length) := by
  induction l with
  | nil => exact (wedge_support []).pair _
  | cons a t ih =>
    rw [insertPair]; split
    · have h := ih.atom (p := p) a
      rw [List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,
        show 2+(t.length+1) = 1+(2+t.length) by omega,add_left_comm]
      exact h
    · exact (wedge_support _).pair _

lemma factors_support (s l : List ℕ) :
    Supported (factors p s l) (p*(s.map (cost p)).sum+p*(l.map (p^·)).sum)
      (s.length * (if p = 2 then 1 else 2) + l.length) := by
  induction s with
  | nil => simpa [factors] using wedge_support (p := p) l
  | cons a t ih =>
    rw [factors,List.map_cons,List.sum_cons,Nat.mul_add,add_assoc,List.length_cons,Nat.succ_mul]
    by_cases h : p = 2
    · rw [ite_eq_left h,ite_eq_left h,show cost p a = p^(a-1) by simp [cost,h]]
      rw [ite_eq_left h] at ih
      rw [Nat.add_comm (t.length * 1) 1,add_assoc]
      exact ih.atom _
    · rw [ite_eq_right h,ite_eq_right h,show cost p a = p^a by simp [cost,h]]
      rw [ite_eq_right h] at ih
      rw [Nat.add_comm (t.length * 2) 2,add_assoc]
      split
      · subst t; simpa using insert_support (p := p) a l
      · exact ih.pair _

lemma Supported.pad {f : Co} (h : Supported f N d) (r : ℕ) :
    Supported (Integral.pad p r f) (p*r+N) (2*r+d) := by
  induction r with
  | zero => simpa [Integral.pad] using h
  | succ n ih =>
    rw [Integral.pad,Nat.mul_succ,Nat.mul_succ 2,add_comm (p*n) p,add_comm (2*n) 2,
      add_assoc,add_assoc]
    simpa using ih.pair (p := p) 0

theorem rep_support (j : Index p k) (hk : k ≤ i) :
    Supported (rep i j) (p*i) (2*i-k) := by
  have h := (factors_support (p := p) j.val.1 j.val.2).pad (p := p) (padding i j)
  have hl := list_cost (p := p) _ j.property.1
  have he := wedge_cost (p := p) j.val.2
  have hd := j.property.2.2.2.2
  have hb := enough j hk
  rw [← Nat.mul_add p (j.val.1.map (cost p)).sum,← Nat.mul_add,
    padding,Nat.sub_add_cancel hb] at h
  unfold rep padding
  convert h using 1
  omega

def first (p : ℕ) : Index p 1 :=
  if h : p = 2 then ⟨([1],[]),by simp [xiDeg,h]⟩
  else ⟨([],[0]),by simp [tauDeg,h]⟩

lemma first_step {G : ℕ → Type*} [∀ k, AddCommGroup (G k)] (hi : 0 < i)
    (A : Charts p i G) :
    ∃ z : Index p 0, connecting A 1 (by decide) hi (family A 1 (first p)) = family A 0 z := by
  by_cases h : p = 2
  · subst p
    exact ⟨_,family_binary A (by decide : 0 < 1) hi (first 2) rfl⟩
  · have he : (first p).val.2 = [0] := by simp [first,h]
    have hj : (first p).val.1.length = 0 := by simp [first,h]
    let r : ↥(first p).val.2.toFinset := ⟨0,by simp [he]⟩
    have hr : (first p).val.2.toFinset.attach = {r} := by
      ext a
      simp only [Finset.mem_attach,Finset.mem_singleton,true_iff]
      apply Subtype.ext
      simpa [he,r] using a.property
    refine ⟨exteriorTarget (first p) hj ⟨r.val,List.mem_toFinset.mp r.property⟩,?_⟩
    rw [family_exterior A _ hi (first p) hj,hr,Finset.sum_singleton]
    have hc : orientation p (first p).val.2 r.val = 1 := by simp [orientation,sign,he,r]
    rw [hc,ZMod.val_one,one_smul]

theorem onto_bottom {G : ℕ → Type*} [∀ k, AddCommGroup (G k)] (hi : 0 < i)
    (A : Charts p i G) :
    connecting A 1 (by decide) hi (family A 1 (first p)) ≠ 0 ∧
    Function.Surjective (connecting A 1 (by decide) hi) := by
  obtain ⟨z,hz⟩ := first_step hi A
  refine ⟨hz ▸ (family_zero A z).1,fun x => ?_⟩
  obtain ⟨n,rfl⟩ := (family_zero A z).2 x
  exact ⟨n • family A 1 (first p),by rw [map_nsmul,hz]⟩

lemma lift_iff_at {G H : Type*} [AddCommGroup G] [AddCommGroup H] {d' : ℕ}
    (e : d' = d+1) (A : Chart p N d G) (B : Chart p N d' H) (a : cycles p N d) :
    Lifts a ↔ betaAt e A B (A.q a) = 0 := by
  subst d'
  exact lift_iff A B a

theorem first_no_lift {G : ℕ → Type*} [∀ k, AddCommGroup (G k)] (hi : 0 < i)
    (A : Charts p i G) : ¬ Lifts (cycle i (first p)) := by
  rw [lift_iff_at (by omega) (A 1 hi) (A 0 (Nat.zero_le i))]
  have hn := (onto_bottom hi A).1
  rw [family,dite_eq_left (show 1 ≤ i from hi)] at hn
  exact hn

/-- The column maps on the actual quotient give a nonzero bottom
generator and an additive map onto it from degree one. -/
theorem low_degrees (P : Presentation.{0}) [Preadditive Ho.{0}]
    (R : ConvenientSpectrum.{0}) (S : ℤ → Ho.{0})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))
    (hi : 0 < i) (h : IsCGWH (JamesSplittingSpec.power (p*i) 1)) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
    let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
    let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
    let G := Groups (underlying P R) X S
    ∃ (A : Charts p i G) (z : Index p 0), family A 0 z ≠ 0 ∧
      (∀ x, ∃ n : ℕ, x = n • family A 0 z) ∧
      connecting A 1 (by decide) hi (family A 1 (first p)) = family A 0 z ∧
      Function.Surjective (connecting A 1 (by decide) hi) ∧ ¬ Lifts (cycle i (first p)) := by
  let := P.derived
  let := P.braiding
  intro M dual W X G
  obtain ⟨A⟩ := actual_charts P R S π nat hi h dual
  obtain ⟨z,hz⟩ := first_step hi A
  exact ⟨A,z,(family_zero A z).1,(family_zero A z).2,hz,(onto_bottom hi A).2,first_no_lift hi A⟩

end Integral
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering.Integral
open MilnorSpec Lowering JamesPowerColumns.Cells.Sequence Bar
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open TriangleSpec JamesPowerOperationsSpec TheoriesSpec ModOperationsSpec
variable {p k i d : ℕ} [hp : Fact p.Prime]
set_option maxHeartbeats 1500000

section
variable {D : Type 1} [Category.{1} D] [MonoidalCategory D] [SymmetricCategory D]
  [Preadditive D] {S : ℤ → D} {E X T : D} {I : Type*}

def moveShift (E : D) (S : ℤ → D) [(tensorLeft T).Additive]
    (a : S d ⟶ T ⊗ S k) :
    (S k ⟶ E ⊗ S d ⊗ E) →+ (S d ⟶ E ⊗ (S d ⊗ T ⊗ E)) where
  toFun w := a ≫ (tensorLeft T).map w ≫ (α_ T E (S d ⊗ E)).inv ≫
    (α_ (T ⊗ E) (S d) E).inv ≫ (β_ (T ⊗ E) (S d)).hom ▷ E ≫ (β_ E (S d ⊗ T ⊗ E)).inv
  map_zero' := by rw [Functor.map_zero]; simp
  map_add' := by intros; rw [Functor.map_add]; simp [Preadditive.add_comp,Preadditive.comp_add]

lemma moveShift_apply [(tensorLeft T).Additive] (a : S d ⟶ T ⊗ S k)
    (x : Groups E X S k) (y : X ⟶ S d ⊗ E) :
    moveShift E S a (x ≫ E ◁ y) = probe (S := S) a x y := by
  change (a ≫ T ◁ (x ≫ E ◁ y) ≫ _) = _
  rw [whiskerLeft_comp,Category.assoc,associator_inv_naturality_right_assoc]
  rfl

variable [MonObj E] [IsCommMonObj E]

/-- The required linear dependencies can be checked before shifting,
in homology of the single coefficient object S d ⊗ E. -/
def Respects (S : ℤ → D) (E X : D) [MonObj E] (p : ℕ)
    (x : I → Groups E X S k) (z : I → Groups E X S d) : Prop :=
  ∀ c : (I × (X ⟶ S d ⊗ E)) →₀ ZMod p,
    (∑ t ∈ c.support, (c t).val • (x t.1 ≫ E ◁ t.2)) = 0 →
    (∑ t ∈ c.support, (c t).val • (z t.1 ≫ evalMap E t.2)) = 0

omit hp [IsCommMonObj E] in
lemma respects_relations [(tensorLeft T).Additive] (a : S d ⟶ T ⊗ S k)
    (x : I → Groups E X S k) (z : I → Groups E X S d)
    (h : Relations S E X a x z p) : Respects S E X p x z := by
  intro c hc
  apply h
  have he := congrArg (moveShift E S a) hc
  simp only [map_zero,map_sum,map_nsmul,moveShift_apply] at he
  exact he

omit hp [IsCommMonObj E] in
lemma relations_of_respects [∀ Y : D, (tensorLeft Y).Additive]
    (mul : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j))) (u : S 0 ≅ 𝟙_ D)
    (x : I → Groups E X S k) (z : I → Groups E X S d)
    (h : Respects S E X p x z) :
    Relations S E X (sourceIso S mul k d).hom x z p := by
    let a := sourceIso S mul k d
    have inj : Function.Injective (moveShift E S a.hom) := by
      intro v w he
      let U := ModOperations.cancelSphere mul u ((d : ℤ)-k)
      apply U.functor.map_injective
      change (a.hom ≫ (tensorLeft _).map v ≫ _) = (a.hom ≫ (tensorLeft _).map w ≫ _) at he
      rw [cancel_epi,cancel_mono] at he
      exact he
    intro c hc
    apply h
    apply inj
    simp only [map_sum,map_nsmul,moveShift_apply,map_zero]
    exact hc

lemma realization_iff [∀ Y : D, (tensorLeft Y).Additive]
    (hd : Duality E S (field.{0} p)) (mul : ∀ i j, Nonempty (S i ⊗ S j ≅ S (i+j)))
    (u : S 0 ≅ 𝟙_ D) (x : I → Groups E X S k) (z : I → Groups E X S d) :
    (∃ (T : D) (a : S d ⟶ T ⊗ S k) (b : T ⊗ E ⟶ E),
      ∀ j, act (S := S) X a b (x j) = z j) ↔ Respects S E X p x z := by
  constructor
  · rintro ⟨T,a,b,h⟩
    apply respects_relations a
    intro c hc
    let f : (S d ⟶ E ⊗ (S d ⊗ T ⊗ E)) →+ (S d ⟶ S d ⊗ E) :=
      { toFun := fun w => w ≫ evalMap E (S d ◁ b)
        map_zero' := Limits.zero_comp
        map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _ }
    have he := congrArg f hc
    rw [map_sum,map_zero] at he
    simp only [map_nsmul] at he
    simpa only [f,AddMonoidHom.coe_mk,ZeroHom.coe_mk,probe_eval,h] using he
  · intro h
    exact ⟨_,_,realize_of_relations hd mul u _ x z (relations_of_respects mul u x z h)⟩
end

/-- It suffices to check preservation of relations among the maps
x ≫ E ◁ y without constructing any stable operation separately. -/
def CompositionCalculation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
  ∀ (P : Presentation.{0}) [Preadditive Ho.{0}],
    letI := P.derived
    letI := P.braiding
    ∀ hF : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p)),
    let E := underlying P (OrthogonalSpec.restrict (EMSpec.HSp hF))
    ∀ [M : MonObj E] [IsCommMonObj E] (S : ℤ → Ho.{0})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
      (u : S 0 ≅ 𝟙_ Ho.{0}) (m : Join S) (a : Words E S p),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) →
      derivedProduct P p hF M →
      Duality E S (field.{0} p) → presentation E S u m p a →
      ∀ i : ℕ, 0 < i →
        ∀ h : IsCGWH (JamesSplittingSpec.power (p*i) 1),
        let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
        let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
        ∃ A : Charts p i (Groups E X S),
          (∀ k, ∀ hk : 0 < k, ∀ hi : k ≤ i,
            Respects S E X p id (connecting A k hk hi)) ∧
          ∀ k, 0 < k → k ≤ i → ∀ m : ℕ, ∀ hm : 0 < m, m * dropSize p ≤ k →
            ¬ (p = 2 ∧ m = 1) →
            let d := k - m * dropSize p
            let J := {j : Index p k // j.val.1.length ≤ m}
            ∃ c : J → ZMod p, (∀ j, c j ≠ 0) ∧
              Respects S E X p (fun j : J => family A k j.val)
                (fun j => if e : j.val.val.1.length = m then
                    (c j).val • family A d (powerTarget j.val m hm e) else 0)

theorem of_composition (hc : CompositionCalculation) :
    JamesPowerLoweringSpec.result := by
  intro p hp P pre
  let := P.derived
  let := P.braiding
  intro hF E M comm S π u m a nat prod dual pres i hi h W X
  obtain ⟨A,hb,hh⟩ := hc p P hF S π u m a nat prod dual pres i hi h
  obtain ⟨mul,add⟩ := shifts P S π nat
  apply action_of_tests dual mul u A
  · exact fun k hk hi => relations_of_respects mul u _ _ (hb k hk hi)
  · intro k hk hi m hm hmk hn d J
    obtain ⟨c,hc,r⟩ := hh k hk hi m hm hmk hn
    exact ⟨c,hc,relations_of_respects mul u _ _ r⟩
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering.Integral
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering.Integral
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open TriangleSpec JamesPowerOperationsSpec Bar JamesPowerColumns.Cells JamesPowerColumns.Cells.Sequence
open CategoryTheory.Limits
set_option maxHeartbeats 1000000
variable {n d p : ℕ}
local instance wordsFin (n d : ℕ) : Finite (WordsAt n d) := JamesPowerColumns.finite_words n d
local instance wordsType (n d : ℕ) : Fintype (WordsAt n d) := Fintype.ofFinite _

lemma matrix_aux (f : Co) (w : WordsAt n (d+1)) :
    ∑ v : WordsAt n d, f v.val * mult v.val w.val = aux f w.val := by
  let δ (v : WordsAt n d) : Co := fun u => if u = v.val then 1 else 0
  let h : Co →+ ℤ := {
    toFun := fun g => aux g w.val
    map_zero' := local_zero _ w.val w.property (fun _ _ => rfl)
    map_add' := fun a b => aux_add a b w.val }
  have eq : ∀ z, Pure n d z → (∑ v : WordsAt n d, f v.val • δ v) z = f z := by
    intro z hz
    rw [Finset.sum_apply,Finset.sum_eq_single (⟨z,hz⟩ : WordsAt n d)]
    · simp [δ]
    · intro b _ hb
      have ne : z ≠ b.val := fun e => hb (Subtype.ext e.symm)
      simp [δ,ne]
    · simp
  have q : h (∑ v : WordsAt n d, f v.val • δ v) = aux f w.val :=
    local_eq _ _ _ w.property eq
  rw [map_sum] at q
  simp only [map_zsmul, smul_eq_mul] at q
  exact q

local instance addStable : Preadditive stableCategory.{0} := Triangles.additive.{0}.choose
local instance shiftAdditive : T.functor.Additive := Triangles.additive.{0}.choose_spec T

def chain (I : WordsAt n d → (cellSphere n d ⟶ V n d)) (f : Co) :
    cellSphere n d ⟶ V n d := ∑ v, f v.val • I v

section
open Degrees Degrees.Charts Degrees.Charts.Collapse Degrees.Orientation
open JamesPowerColumns Degrees.Counting
attribute [local instance] addStable shiftAdditive wordsFin wordsType freeFintype
set_option maxHeartbeats 1800000


def orientedFrame (hn : 0 < n) (d : ℕ) : Frame n d :=
  frame (fun b => (bases_exist hn b).choose)

def orientedLeg (hn : 0 < n) (d : ℕ) (v : WordsAt n d) : cellSphere n d ⟶ V n d :=
  inc (orientedFrame hn d) v ≫ (vertex n d).hom

def orientedColimit (hn : 0 < n) (d : ℕ) :
    IsColimit (Cofan.mk _ (orientedLeg hn d)) := by
  have e := transportColimit _ (colim (orientedFrame hn d))
    (fun _ => Iso.refl (cellSphere n d)) (vertex n d)
  simp only [Iso.refl_hom,Category.id_comp] at e
  exact e

/-- Compute the boundary on the specified normalized slices, retaining the inclusions. -/
theorem oriented_boundary (hn : 0 < n) :
    ∃ t : ∀ d, cellSphere n d ≅ T.functor.obj (cellSphere n (d+1)),
    ∀ d, d < n → ∀ v : WordsAt n d,
      orientedLeg hn d v ≫ attaching n d =
        ∑ w : WordsAt n (d+1), mult v.val w.val •
          ((t d).hom ≫ T.functor.map (orientedLeg hn (d+1) w)) := by
  classical
  let B : ∀ d, Bases n d := fun _ b => (bases_exist hn b).choose
  let steps := fun d (hd : d < n) => (step_exists hd).choose
  let t := fun d => if H : d < n ∧ Nonempty (WordsAt n d × WordsAt n (d+1)) then
      common H.2.some.1 H.2.some.2 (steps d H.1) else sphereStep n d
  let f := orientedFrame hn
  let a : Radius := ⟨1,zero_lt_one,le_rfl⟩
  refine ⟨t,fun d hd v => ?_⟩
  have comp (w : WordsAt n (d+1)) :
      (inc (f d) v ≫ modelBoundary n d) ≫
        projected (fun j => inc (f j)) (fun j => colim (f j)) (d+1) w =
        mult v.val w.val • (t d).hom := by
    obtain ⟨b,rfl⟩ := Blocks.word_surjective v
    obtain ⟨c,rfl⟩ := Blocks.word_surjective w
    let := Fintype.ofFinite (Hits b c)
    have loc (i : Hits b c) :
        ∃ u : Entry n d,
        Nonempty (Germ (target (f (d+1)) c) (component a (f d) (f (d+1)) b c)
          u (site (f d) b c i)) ∧
        evaluate b.word c.word u = ((-1 : ℤ)^i.val.j.val) • (t d).hom := by
      obtain ⟨r,hr⟩ := i
      let R := Classical.choice (Refinement.exists_chart r)
      change R.c = c at hr
      subst c
      let A := chooseAxes R
      refine ⟨affine R _ _ A,⟨affine_germ R _ _ a A ⟨r,rfl⟩ rfl⟩,
        (translate R (f d) (f (d+1)) A).trans ?_⟩
      have H : d < n ∧ Nonempty (WordsAt n d × WordsAt n (d+1)) := ⟨hd,⟨b.word,R.c.word⟩⟩
      change evaluate b.word R.c.word (pureLinear R (frame (B d)) (frame (B (d+1))) A) =
        ((-1 : ℤ)^r.j.val) • (t d).hom
      rw [pure_eq,show t d = _ from dite_eq_left H,common_hom _ b.word _ R.c.word]
      exact signed_eval hd _ _ _ _ _ (matrix_sign R (B d) (B (d+1)) A hd (steps d hd)
        (bases_exist hn b).choose_spec (bases_exist hn R.c).choose_spec (step_exists hd).choose_spec)
    choose u h hu using loc
    rw [entry_eq f b.word c.word (projection _ _ a)]
    refine (add_local a (f d) (f (d+1)) b c u (fun i => (h i).some)).trans ?_
    rw [← signed_count b c,Finset.sum_smul]
    exact Finset.sum_congr rfl (fun j _ => hu j)
  have k := reconstruct (fun w => T.functor.map (inc (f (d+1)) w))
    (isColimitCofanMkObjOfIsColimit T.functor (fun _ : WordsAt n (d+1) => cellSphere n (d+1))
      _ (colim (f (d+1)))) (inc (f d) v ≫ modelBoundary n d)
    (t d).hom (fun w => mult v.val w.val) comp
  unfold orientedLeg
  erw [Category.assoc,model_square,← Category.assoc,k,Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro w _
  rw [Preadditive.zsmul_comp,Category.assoc,Functor.map_comp]

end

/-- Simultaneous integral bases, with the full attaching map on each chain. -/
theorem chains (hn : 0 < n) :
    ∃ t : ∀ d, cellSphere n d ≅ T.functor.obj (cellSphere n (d+1)),
      ∀ d, d < n → ∀ f : Co,
        chain (orientedLeg hn d) f ≫ attaching n d =
          (t d).hom ≫ T.functor.map (chain (orientedLeg hn (d+1)) (aux f)) := by
  obtain ⟨t,ht⟩ := oriented_boundary hn
  refine ⟨t,fun d hd f => ?_⟩
  unfold chain
  rw [Preadditive.sum_comp,Functor.map_sum,Preadditive.comp_sum]
  simp only [Preadditive.zsmul_comp,ht d hd,Finset.smul_sum,smul_smul,
    Functor.map_zsmul,Preadditive.comp_zsmul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.sum_smul,matrix_aux]

lemma chain_mul (I : WordsAt n d → (cellSphere n d ⟶ V n d)) (f g : Co)
    (k : ℤ) (h : ∀ w, Pure n d w → f w = k * g w) :
    chain I f = k • chain I g := by
  unfold chain
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_smul,h _ v.property]

/-- On the actual stage filtration the integral relation defining Connect
is a divisibility statement for the attaching map. -/
lemma chain_connect [Fact p.Prime] (I : WordsAt n d → (cellSphere n d ⟶ V n d))
    (J : WordsAt n (d+1) → (cellSphere n (d+1) ⟶ V n (d+1)))
    (t : cellSphere n d ≅ T.functor.obj (cellSphere n (d+1)))
    (ht : ∀ f, chain I f ≫ attaching n d = t.hom ≫ T.functor.map (chain J (aux f)))
    {a : cycles p n d} {b : cycles p n (d+1)} (h : Connect a b) :
    ∃ f g : Co, (∀ w, Pure n d w → (f w : ZMod p) = a.val w) ∧
      (∀ w, Pure n (d+1) w → (g w : ZMod p) = b.val w) ∧
      chain I f ≫ attaching n d = (p:ℤ) • (t.hom ≫ T.functor.map (chain J g)) := by
  obtain ⟨f,g,hf,hg,r⟩ := h
  exact ⟨f,g,hf,hg,by rw [ht,chain_mul J _ g p r,Functor.map_zsmul,Preadditive.comp_zsmul]⟩

variable {D E : ConvenientSpectrum.{0}}
lemma lower_vanish {Y : stableCategory.{0}} (m : ℕ)
    (hE : ∀ j, m ≤ j → j ≤ n → ∀ u : cellSphere n j ⟶ Y, u = 0)
    (j : ℕ) (hj : m ≤ j) (y : L.obj (A n j) ⟶ Y) : y = 0 := by
  by_cases h : n < j
  · apply (cancel_epi (emptyIso h).inv).mp
    apply (dotsColimit Empty).hom_ext
    exact fun i => nomatch i.as
  have zero := lower_vanish m hE (j+1) (by omega) (L.map (arrow n j) ≫ y)
  obtain ⟨u,hu⟩ := ((Triangles.mappingOut (arrow n j)).1 _ y).mp zero
  have zu : u = 0 := by
    apply (cellColimit n j).hom_ext
    intro i
    rw [Limits.comp_zero]
    exact hE j hj (by omega) _
  subst y
  simp [zu]
termination_by n+1-j
decreasing_by omega
open TheoriesSpec
/-- Use these very same chains to compute the coordinates in field homology.
This retains the bases when passing from the stable tests to ExactColumns. -/
theorem chain_coordinates [Fact p.Prime] (P : Presentation.{0}) (R : ConvenientSpectrum.{0})
    (s : ℕ) (a : line P R s n 0 ≃+ ZMod p)
    (I : ∀ j, WordsAt n j → (cellSphere n j ⟶ V n j))
    (hI : ∀ j, Nonempty (IsColimit (Cofan.mk _ (I j))))
    (t : ∀ j, cellSphere n j ≅ T.functor.obj (cellSphere n (j+1)))
    (ht : ∀ j, j < n → ∀ f : Co,
          chain (I j) f ≫ attaching n j =
            (t j).hom ≫ T.functor.map (chain (I (j+1)) (aux f))) :
    ∃ e, Incidence (p := p) P R s n e ∧
      ∀ j (f : Co), (e j).symm (fun v => (f v.val : ZMod p)) =
        (value P R s n j).map (chain (I j) f) ((coord P R s n t a j).symm 1) := by
  classical
  let F := value P R s n
  let (j : ℕ) : (F j).Additive := additiveValue P R s n j
  let b := coord P R s n t a
  choose e he using fun j => splitCoordinates (F j) (I j) (hI j).some (b j)
  have test (j : ℕ) (f : Co) : (e j).symm (fun v => (f v.val : ZMod p)) =
      (F j).map (chain (I j) f) ((b j).symm 1) := by
    apply (e j).injective
    rw [AddEquiv.apply_symm_apply]
    change _ = e j (applyAt (F j) ((b j).symm 1) (chain (I j) f))
    unfold chain
    rw [map_sum,map_sum]
    funext w
    rw [Finset.sum_apply]
    simp only [map_zsmul,Pi.smul_apply,applyAt,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      he,AddEquiv.apply_symm_apply]
    rw [Finset.sum_eq_single w]
    · simp [zsmul_eq_mul]
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  refine ⟨e,?_,test⟩
  intro j f w
  have entry : chain (I j) (up f) ≫ attaching n j =
      ∑ u : WordsAt n (j+1), aux (up f) u.val •
        ((t j).hom ≫ T.functor.map (I (j+1) u)) := by
    rw [ht j (word_bound w)]
    simp only [chain,Functor.map_sum,Functor.map_zsmul,Preadditive.comp_sum,
      Preadditive.comp_zsmul]
  have h := transportEntry P R s n t j _ (I (j+1)) (fun u => aux (up f) u.val)
    entry ((b j).symm 1)
  have h' : differential P R s n j ((e j).symm (fun v => f v.val)) =
      (e (j+1)).symm (fun v => (aux (up f) v.val : ZMod p)) := by
    have hj := test j (up f)
    simp only [up_cast] at hj
    rw [hj,h,test]
    change _ = applyAt (F (j+1)) ((b (j+1)).symm 1) (chain (I (j+1)) (aux (up f)))
    unfold chain
    rw [map_sum]
    simp only [map_zsmul]
    rfl
  rw [h',AddEquiv.apply_symm_apply,reduceAux,JamesPowerColumns.shuffle_formula]
  simp only [up_cast]

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering.Integral

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers
open JamesPowerLowering JamesPowerLowering.Integral MilnorSpec Lowering
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open TriangleSpec JamesPowerOperationsSpec TheoriesSpec ModOperationsSpec JamesFilteredPowersSpec
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

section
variable {p i k : ℕ} [Fact p.Prime] {G : ℕ → Type*} [∀ n, AddCommGroup (G n)]

lemma short_vectors (A : Charts p i G) (hk : 0 < k) (hi : k ≤ i)
    (r : ℕ) (hr : ¬(0 < r ∧ ¬(p = 2 ∧ r = 1))) :
    ∃ w : Index p k → Vec p (k-1), ∀ j : Index p k, j.val.1.length ≤ r →
      Pattern r j (w j) ∧ connecting A k hk hi (family A k j) =
        ∑ z ∈ (w j).support, (w j z).val • family A (k-1) z := by
  classical
  have ex (j : Index p k) : ∃ w : Vec p (k-1), j.val.1.length ≤ r →
      Pattern r j w ∧ connecting A k hk hi (family A k j) =
        ∑ z ∈ w.support, (w z).val • family A (k-1) z := by
    by_cases h : j.val.1.length ≤ r
    · by_cases hr0 : r = 0
      · subst r
        have hj := Nat.eq_zero_of_le_zero h
        let g : ↥j.val.2.toFinset → {r // r ∈ j.val.2} :=
          fun r => ⟨r.val,List.mem_toFinset.mp r.property⟩
        have hg : Function.Injective g := fun _ _ e => Subtype.ext (congrArg (fun u : {r // r ∈ j.val.2} => u.val) e)
        have hs : j.val.2.toFinset.attach.Nonempty := by
          obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ (exterior_nonempty j hj hk)
          exact ⟨⟨r,List.mem_toFinset.mpr hr⟩,Finset.mem_attach _ _⟩
        obtain ⟨w,hw,hw'⟩ := collect j (family A (k-1)) _ hs (exteriorTarget j hj ∘ g)
          ((exteriorTarget_injective j hj).comp hg) (fun r => exteriorTarget_step j hj (g r))
          (fun r => orientation p j.val.2 r.val) (fun _ => orientation_ne _ _)
        exact ⟨w,fun _ => ⟨hw,(family_exterior A hk hi j hj).trans hw'⟩⟩
      obtain ⟨rfl,rfl⟩ : p = 2 ∧ r = 1 := by by_contra hn; exact hr ⟨by omega,hn⟩
      have hj : j.val.1.length = 1 := le_antisymm h (no_shorter j hk)
      let z := powerTarget j 1 (by decide) hj
      refine ⟨Finsupp.single z 1,fun _ => ⟨⟨fun _ => by simp,?_⟩,?_⟩⟩
      · rw [Finsupp.support_single _ one_ne_zero]
        intro t ht
        rw [Finset.mem_singleton.mp ht]
        exact powerTarget_step j 1 (by decide) hj
      · rw [Finsupp.support_single _ one_ne_zero,Finset.sum_singleton,
          Finsupp.single_eq_same,ZMod.val_one,one_smul]
        exact family_binary A hk hi j hj
    exact ⟨0,fun e => (h e).elim⟩
  choose w hw using ex
  exact ⟨w,hw⟩
end

/-- The geometric computations must hold in the same coordinates. -/
def FilteredCalculation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
  ∀ (P : Presentation.{0}) [Preadditive Ho.{0}],
    letI := P.derived
    letI := P.braiding
    ∀ hF : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p)),
    let E := underlying P (OrthogonalSpec.restrict (EMSpec.HSp hF))
    ∀ [M : MonObj E] [IsCommMonObj E] (S : ℤ → Ho.{0})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
      (u : S 0 ≅ 𝟙_ Ho.{0}) (m : Join S) (a : Words E S p),
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) →
      derivedProduct P p hF M →
      Duality E S (field.{0} p) → presentation E S u m p a →
      ∀ i : ℕ, 0 < i →
        ∀ h : IsCGWH (JamesSplittingSpec.power (p*i) 1),
        let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
        let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
        ∃ A : Charts p i (Groups E X S), Higher E X S A ∧
          ∀ k, ∀ hk : 0 < k, ∀ hki : k ≤ i, ∀ (J : Type) (x : J → Groups E X S k),
            Adjacent p i k P E X S x (fun j => connecting A k hk hki (x j))

theorem of_filtered_calculation (hc : FilteredCalculation) : JamesFilteredPowersSpec.result := by
  classical
  intro p hp P pre
  let := P.derived
  let := P.braiding
  intro hF E M comm S π u m a nat prod dual pres i hi h W X
  obtain ⟨A,hh,hb⟩ := hc p P hF S π u m a nat prod dual pres i hi h
  refine ⟨family A,fun j => (family_zero A j).2,?_⟩
  intro k hk hki l r
  split
  · rename_i cond
    have hbound : r * dropSize p ≤ k := by
      obtain ⟨b,t,e,_⟩ := decompose l.val.1 l.property.1 l.property.2.1
      have hd := lowered_degree (p := p) b t
      dsimp only at hd
      rw [← e] at hd
      have he := l.property.2.2.2.2
      unfold r
      omega
    let d := k-r*dropSize p
    obtain ⟨f,⟨T,add,a,b,hf⟩,H⟩ := hh k hk hki r cond.1 hbound cond.2
    letI := add
    have ex (j : Index p k) : ∃ w : Vec p d, j.val.1.length ≤ r →
        Pattern r j w ∧
        act (S := S) X a b (family A k j) = ∑ z ∈ w.support, (w z).val • family A d z := by
      rw [hf]
      by_cases hj : j.val.1.length = r
      · obtain ⟨c,hc,hc'⟩ := (H j).2 hj
        let z := powerTarget j r cond.1 hj
        refine ⟨Finsupp.single z c,fun _ => ⟨⟨fun _ => by simp [hc],?_⟩,?_⟩⟩
        · rw [Finsupp.support_single _ hc]
          intro t ht
          rw [Finset.mem_singleton.mp ht]
          exact powerTarget_step j r cond.1 hj
        · rw [Finsupp.support_single _ hc,Finset.sum_singleton,Finsupp.single_eq_same]
          exact hc'
      refine ⟨0,fun hle => ⟨⟨fun e => (hj e).elim,by simp⟩,?_⟩⟩
      rw [(H j).1 (lt_of_le_of_ne hle hj)]
      simp
    choose w hw using ex
    exact ⟨d,(power_step l cond.1).1,T,add,a,b,w,hw⟩
  · rename_i cond
    obtain ⟨w,hw⟩ := short_vectors A hk hki r cond
    refine ⟨w,fun j hj => (hw j hj).1,?_⟩
    let J := {j : Index p k // j.val.1.length ≤ r}
    have eq : (fun j : J => connecting A k hk hki (family A k j.val)) =
        fun j => ∑ z ∈ (w j.val).support, (w j.val z).val • family A (k-1) z :=
      funext fun j => (hw j.val j.property).2
    rw [← eq]
    exact hb k hk hki J (fun j => family A k j.val)

end IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering.Integral
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open TriangleSpec JamesPowerOperationsSpec Bar JamesPowerColumns.Cells JamesPowerColumns.Cells.Sequence
open CategoryTheory.Limits TheoriesSpec
set_option maxHeartbeats 1500000
attribute [local instance] addStable shiftAdditive wordsFin wordsType
variable {n p d : ℕ}

/-- A single incidence system supplies the common nonzero line elements
and integral attaching-map equalities for all adjacent pairs at once. -/
theorem relative_pairs [Fact p.Prime] (hn : 0 < n) (P : Presentation.{0})
    (R : ConvenientSpectrum.{0}) (s : ℕ) (a : line P R s n 0 ≃+ ZMod p) :
    ∃ e, Incidence (p := p) P R s n e ∧
    ∃ u : ∀ j, line P R s n j, (∀ j, u j ≠ 0) ∧
    (∀ j (f : Co), (e j).symm (fun v => (f v.val : ZMod p)) =
      (value P R s n j).map (chain (orientedLeg hn j) f) (u j)) ∧
    ∀ j, j < n →
      ∃ t : cellSphere n j ≅ T.functor.obj (cellSphere n (j+1)),
      ∀ (x : cycles p n j) (y : cycles p n (j+1)), Connect x y →
        ∃ (v : cellSphere n j ⟶ V n j) (w : cellSphere n (j+1) ⟶ V n (j+1)),
          v ≫ attaching n j = (p : ℤ) • (t.hom ≫ T.functor.map w) ∧
          e j ((value P R s n j).map v (u j)) = (fun b => x.val b.val) ∧
          e (j+1) ((value P R s n (j+1)).map w (u (j+1))) = (fun b => y.val b.val) := by
  let I := orientedLeg hn
  have hI := fun d => Nonempty.intro (orientedColimit hn d)
  obtain ⟨t,ht⟩ := chains hn
  obtain ⟨e,he,hc⟩ := chain_coordinates P R s a I hI t ht
  refine ⟨e,he,fun j => (coord P R s n t a j).symm 1,fun j => ?_,hc,fun j hj =>
    ⟨t j,fun x y h => ?_⟩⟩
  · exact (map_ne_zero_iff _ (coord P R s n t a j).symm.injective).mpr one_ne_zero
  · obtain ⟨f,g,hf,hg,eq⟩ := chain_connect (I j) (I (j+1)) (t j) (ht j hj) h
    refine ⟨chain (I j) f,chain (I (j+1)) g,eq,?_,?_⟩
    · rw [← hc j f,AddEquiv.apply_symm_apply]
      exact funext fun b => hf b.val b.property
    · rw [← hc (j+1) g,AddEquiv.apply_symm_apply]
      exact funext fun b => hg b.val b.property

lemma restriction_surjective (Y : stableCategory.{0})
    (hE : ∀ j, d+2 ≤ j → j ≤ n → ∀ u : cellSphere n j ⟶ Y, u = 0) :
    Function.Surjective (fun y : V n (d+1) ⟶ Y =>
      L.map (convenientCofiberInclusion (arrow n (d+1))) ≫ y) := by
  intro x
  exact ((Triangles.mappingOut (arrow n (d+1))).1 _ x).mp
    (lower_vanish (d+2) hE _ le_rfl _)

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering.Integral

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering.Integral
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open TriangleSpec JamesPowerOperationsSpec Bar JamesPowerColumns.Cells JamesPowerColumns.Cells.Sequence
open CategoryTheory.Limits TheoriesSpec ModOperationsSpec
set_option maxHeartbeats 1500000
attribute [local instance] addStable
variable (P : Presentation.{0}) [Preadditive Ho.{0}]
  (S : ℤ → Ho.{0}) (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
  (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))

def shiftedSphere (s : ℕ) (j : ℤ) :
    ((U s).inverse ⋙ P.comparison.functor).obj (Connectivity.D j) ≅ S (j-s) := by
  let e := shiftSphere (j-s) s ≪≫ eqToIso (by rw [sub_add_cancel] :
    Connectivity.D.{0} (j-s+s) = Connectivity.D j)
  exact P.comparison.functor.mapIso
    ((U s).inverse.mapIso e.symm ≪≫ ((U s).unitIso.app _).symm) ≪≫
      (ModOperations.Coefficients.identifySphere P S π nat (j-s)).some

include nat in
theorem restriction_field {p : ℕ} [Fact p.Prime] (E : Ho.{0}) (s n d : ℕ) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj E], Duality E S (field.{0} p) →
    let F := (U s).inverse ⋙ P.comparison.functor
    ∀ Y, (F.obj Y ≅ S (degreeAt n s (d+1)) ⊗ E) →
    Function.Surjective (fun y : V n (d+1) ⟶ Y =>
      L.map (convenientCofiberInclusion (arrow n (d+1))) ≫ y) := by
  let := P.derived
  let := P.braiding
  intro _ dual F Y hY
  apply restriction_surjective
  intro j hj _ u
  let i := shiftedSphere P S π nat s ((2:ℤ)*n-j)
  let e : (cellSphere n j ⟶ Y) ≃ (S (degreeAt n s j) ⟶ S (degreeAt n s (d+1)) ⊗ E) :=
    ((U s).fullyFaithfulInverse.homEquiv.trans P.comparison.fullyFaithfulFunctor.homEquiv).trans
      (i.homCongr hY)
  let := (dual.2 (degreeAt n s (d+1))).choose_spec.1 (degreeAt n s j)
    (by unfold degreeAt; omega)
  exact e.injective (Subsingleton.elim _ _)

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering.Integral

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering.Integral
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open TriangleSpec JamesPowerOperationsSpec Bar JamesPowerColumns.Cells JamesPowerColumns.Cells.Sequence
open CategoryTheory.Limits TheoriesSpec ModOperationsSpec
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] addStable
variable (P : Presentation.{0}) [Preadditive Ho.{0}]
  (R : ConvenientSpectrum.{0}) (s n : ℕ)
  (S : ℤ → Ho.{0}) (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
  (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))

include nat in
lemma evaluated_map (d : ℕ) {X Y : stableCategory.{0}} (f : X ⟶ Y)
    (b : (value P R s n d).obj X) :
    letI := P.derived
    evaluated P R s n S π d Y ((value P R s n d).map f b) =
      evaluated P R s n S π d X b ≫
        underlying P R ◁ ((U s).inverse ⋙ P.comparison.functor).map f := by
  let := P.derived
  let j := degreeAt n s d
  let g := underlying P R ◁ ((U s).inverse ⋙ P.comparison.functor).map f
  apply (π j _).injective
  rw [nat]
  unfold evaluated
  simp only [j,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom ((Exactness.comparePi P j).hom.naturality g) b

include nat in
theorem paired_charts {p : ℕ} [Fact p.Prime] (hn : 0 < n) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
    ∃ C : ∀ d, 0 < d → Chart p n d (H P R s n 0 d),
    ∃ u : ∀ j, line P R s n j, (∀ j, u j ≠ 0) ∧
    (∀ d (hd : 0 < d) (x : cycles p n d) (f : Co),
      (∀ w : WordsAt n d, x.val w.val = (f w.val : ZMod p)) →
      ∃ b : H P R s n d d,
        quotient P R s n d d b = (value P R s n d).map (chain (orientedLeg hn d) f) (u d) ∧
        (value P R s n d).map (toZero n d) b = (C d hd).q x) ∧
    ∀ d, ∀ hd : 0 < d, d < n →
    ∃ t : cellSphere n d ≅ T.functor.obj (cellSphere n (d+1)),
    ∀ x : H P R s n 0 d,
      ∃ (v : cellSphere n d ⟶ V n d) (w : cellSphere n (d+1) ⟶ V n (d+1))
        (b : H P R s n d d) (a : H P R s n (d+1) (d+1)),
        v ≫ attaching n d = (p : ℤ) • (t.hom ≫ T.functor.map w) ∧
        quotient P R s n d d b = (value P R s n d).map v (u d) ∧
        quotient P R s n (d+1) (d+1) a = (value P R s n (d+1)).map w (u (d+1)) ∧
        x = (value P R s n d).map (toZero n d) b ∧
        beta (C d hd) (C (d+1) (by omega)) x =
          (value P R s n (d+1)).map (toZero n (d+1)) a := by
  let := P.derived
  let := P.braiding
  intro _ dual
  obtain ⟨e,he,u,hu,basis,pairs⟩ := relative_pairs hn P R s (initialCoord P R s n S π nat dual)
  choose q hq using fun d hd => exact_with_lifts P R s n S π nat d hd dual e he
  let C (d : ℕ) (hd : 0 < d) : Chart p n d (H P R s n 0 d) :=
    ⟨q d hd,(hq d hd).1,(hq d hd).2.1⟩
  refine ⟨C,u,hu,?_,fun d hd hdn => ?_⟩
  · intro d hd x f hf
    obtain ⟨b,hb,hq⟩ := (hq d hd).2.2 x
    refine ⟨b,?_,hq⟩
    rw [← basis,AddEquiv.eq_symm_apply,hb]
    exact funext hf
  obtain ⟨t,ht⟩ := pairs d hdn
  refine ⟨t,fun x => ?_⟩
  obtain ⟨f,rfl⟩ := (C d hd).onto x
  obtain ⟨v,w,hvw,hv,hw⟩ := ht f (nextCycle f) (connects f)
  obtain ⟨b,hb,hx⟩ := (hq d hd).2.2 f
  obtain ⟨a,ha,hz⟩ := (hq (d+1) (by omega)).2.2 (nextCycle f)
  refine ⟨v,w,b,a,hvw,(e d).injective (hb.trans hv.symm),
    (e (d+1)).injective (ha.trans hw.symm),hx.symm,?_⟩
  rw [beta_apply _ _ (connects f)]
  exact hz.symm

open JamesPowerColumns JamesFilteredPowersSpec

def atDegree {d : ℕ} {k : ℤ} (h : degreeAt n s d = k) (Y : stableCategory.{0}) :
    letI := P.derived
    (value P R s n d).obj Y ≃+ (S k ⟶ underlying P R ⊗
      ((U s).inverse ⋙ P.comparison.functor).obj Y) := by
  subst k
  exact evaluated P R s n S π d Y

include nat in
lemma atDegree_map {d : ℕ} {k : ℤ} (h : degreeAt n s d = k) {X Y : stableCategory.{0}}
    (f : X ⟶ Y) (b : (value P R s n d).obj X) :
    letI := P.derived
    atDegree P R s n S π h Y ((value P R s n d).map f b) =
      atDegree P R s n S π h X b ≫
        underlying P R ◁ ((U s).inverse ⋙ P.comparison.functor).map f := by
  subst k
  exact evaluated_map P R s n S π nat d f b

def Chart.push {p n d : ℕ} [Fact p.Prime] {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (C : Chart p n d G) (e : G ≃+ H) : Chart p n d H where
  q := e.toAddMonoidHom.comp C.q
  onto := e.surjective.comp C.onto
  ker f := by
    change e (C.q f) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective,C.ker]

lemma push_beta {p n d d' : ℕ} [Fact p.Prime] {G H G' H' : Type*}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup G'] [AddCommGroup H']
    (h : d' = d+1) (C : Chart p n d G) (D : Chart p n d' H)
    (e : G ≃+ G') (f : H ≃+ H') (x : G) :
    betaAt h (C.push e) (D.push f) (e x) = f (betaAt h C D x) := by
  subst d'
  obtain ⟨a,rfl⟩ := C.onto x
  change beta (C.push e) (D.push f) ((C.push e).q a) = f (beta C D (C.q a))
  rw [beta_apply _ _ (connects a),beta_apply _ _ (connects a)]
  rfl

def comparisonZero (h : IsCGWH (JamesSplittingSpec.power n 1)) :
    L.obj (A n 0) ≅ L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power n 1,h⟩) :=
  transportW (stageCG n 0) (Cube.coneCG n) (stageZero n) rfl ≪≫ Cube.stableComparison n h

def finishAt {d : ℕ} {k : ℤ} (h : degreeAt n s d = k) {W : stableCategory.{0}}
    (t : L.obj (A n 0) ≅ W) :
    letI := P.derived
    H P R s n 0 d ≃+ (S k ⟶ underlying P R ⊗
      ((U s).inverse ⋙ P.comparison.functor).obj W) :=
  ((value P R s n d).mapIso t).addCommGroupIsoToAddEquiv.trans (atDegree P R s n S π h W)

include nat in
lemma finishAt_map {d : ℕ} {k : ℤ} (h : degreeAt n s d = k) {W : stableCategory.{0}}
    (t : L.obj (A n 0) ≅ W) (b : H P R s n d d) :
    letI := P.derived
    finishAt P R s n S π h t ((value P R s n d).map (toZero n d) b) =
      atDegree P R s n S π h _ b ≫
        underlying P R ◁ ((U s).inverse ⋙ P.comparison.functor).map (toZero n d ≫ t.hom) := by
  let := P.derived
  rw [← atDegree_map P R s n S π nat h,Functor.map_comp]
  rfl

include nat in
theorem adjacent_of_pairs {p i k d : ℕ} [Fact p.Prime]
    (hs : s = i*(p*2-2)) (h₁ : degreeAt n s d = (k:ℤ))
    (h₀ : degreeAt n s (d+1) = ↑(k-1 : ℕ))
    {W : stableCategory.{0}} (c : L.obj (A n 0) ≅ W)
    (t : cellSphere n d ≅ T.functor.obj (cellSphere n (d+1)))
    (u : ∀ j, line P R s n j) (hu : ∀ j, u j ≠ 0)
    {J : Type} (x : J → H P R s n 0 d) (y : J → H P R s n 0 (d+1))
    (pairs : ∀ j,
      ∃ (v : cellSphere n d ⟶ V n d) (w : cellSphere n (d+1) ⟶ V n (d+1))
        (b : H P R s n d d) (a : H P R s n (d+1) (d+1)),
        v ≫ attaching n d = (p : ℤ) • (t.hom ≫ T.functor.map w) ∧
        quotient P R s n d d b = (value P R s n d).map v (u d) ∧
        quotient P R s n (d+1) (d+1) a = (value P R s n (d+1)).map w (u (d+1)) ∧
        x j = (value P R s n d).map (toZero n d) b ∧
        y j = (value P R s n (d+1)).map (toZero n (d+1)) a) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
    Adjacent p i k P (underlying P R) (((U s).inverse ⋙ P.comparison.functor).obj W) S
      (fun j => finishAt P R s n S π h₁ c (x j))
      (fun j => finishAt P R s n S π h₀ c (y j)) := by
  let := P.derived
  let := P.braiding
  intro _ dual
  let F := (U s).inverse ⋙ P.comparison.functor
  let inc := L.map (convenientCofiberInclusion (arrow n (d+1)))
  unfold Adjacent
  dsimp only
  rw [← hs]
  refine ⟨addStable,Triangles.additive.{0}.choose_spec,Triangles.sphereSeq,rfl,
    fun j => ⟨shiftedSphere P S π nat s j⟩,A n (d+1),A n d,arrow n d,
    Exactness.shiftIso,V n (d+1),inc,F.map (toZero n d ≫ c.hom),?_,?_,?_⟩
  · have he : (s:ℤ)+k-1 = 2*n-(↑(d+1 : ℕ) : ℤ) := by unfold degreeAt at h₁; omega
    rw [he]
    exact ⟨WordsAt n (d+1),cellInclusion n (d+1),⟨cellColimit n (d+1)⟩⟩
  · rw [← h₀]
    exact restriction_field P S π nat _ s n d dual
  · have he : (s:ℤ)+k-1 = 2*n-(↑(d+1 : ℕ) : ℤ) := by unfold degreeAt at h₁; omega
    have he' : (s:ℤ)+k-1+1 = 2*n-d := by unfold degreeAt at h₁; omega
    rw [he',he]
    refine ⟨t,atDegree P R s n S π h₁ _ (u d),atDegree P R s n S π h₀ _ (u (d+1)),
      (map_ne_zero_iff _ (atDegree P R s n S π h₁ _).injective).mpr (hu d),
      (map_ne_zero_iff _ (atDegree P R s n S π h₀ _).injective).mpr (hu (d+1)),fun j => ?_⟩
    obtain ⟨v,w,b,a,hvw,hb,ha,hx,hy⟩ := pairs j
    refine ⟨v,w,atDegree P R s n S π h₁ _ b,atDegree P R s n S π h₀ _ a,?_,?_,?_,?_,?_⟩
    · rw [Category.assoc]
      exact hvw
    · rw [← atDegree_map P R s n S π nat h₁,← atDegree_map P R s n S π nat h₁]
      exact congrArg (atDegree P R s n S π h₁ _) hb
    · rw [← atDegree_map P R s n S π nat h₀,← atDegree_map P R s n S π nat h₀]
      exact congrArg (atDegree P R s n S π h₀ _) ha
    · rw [hx]
      exact finishAt_map P R s n S π nat h₁ c b
    · rw [hy,finishAt_map P R s n S π nat h₀,toZero,Category.assoc,Functor.map_comp]

include nat in
theorem adjacent_push {p i k d d' : ℕ} [Fact p.Prime]
    (hs : s = i*(p*2-2)) (h₁ : degreeAt n s d = (k:ℤ))
    (h₀ : degreeAt n s d' = ↑(k-1 : ℕ)) (e : d' = d+1)
    {W : stableCategory.{0}} (c : L.obj (A n 0) ≅ W)
    (C : ∀ j, 0 < j → Chart p n j (H P R s n 0 j))
    (hd : 0 < d) (hd' : 0 < d')
    (t : cellSphere n d ≅ T.functor.obj (cellSphere n (d+1)))
    (u : ∀ j, line P R s n j) (hu : ∀ j, u j ≠ 0)
    (pairs : ∀ x : H P R s n 0 d,
      ∃ (v : cellSphere n d ⟶ V n d) (w : cellSphere n (d+1) ⟶ V n (d+1))
        (b : H P R s n d d) (a : H P R s n (d+1) (d+1)),
        v ≫ attaching n d = (p : ℤ) • (t.hom ≫ T.functor.map w) ∧
        quotient P R s n d d b = (value P R s n d).map v (u d) ∧
        quotient P R s n (d+1) (d+1) a = (value P R s n (d+1)).map w (u (d+1)) ∧
        x = (value P R s n d).map (toZero n d) b ∧
        beta (C d hd) (C (d+1) (by omega)) x =
          (value P R s n (d+1)).map (toZero n (d+1)) a) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
    let X := ((U s).inverse ⋙ P.comparison.functor).obj W
    ∀ (J : Type) (x : J → (S k ⟶ underlying P R ⊗ X)),
    Adjacent p i k P (underlying P R) X S x
      (fun j => betaAt e ((C d hd).push (finishAt P R s n S π h₁ c))
        ((C d' hd').push (finishAt P R s n S π h₀ c)) (x j)) := by
  let := P.derived
  let := P.braiding
  intro _ dual X J x
  subst d'
  let f := finishAt P R s n S π h₁ c
  let y := fun j => f.symm (x j)
  have hx : x = fun j => f (y j) := funext fun j => (f.apply_symm_apply _).symm
  rw [hx]
  simp only [f,push_beta]
  exact adjacent_of_pairs P R s n S π nat hs h₁ h₀ c t u hu y
    (fun j => beta (C d hd) (C (d+1) hd') (y j)) (fun j => pairs (y j)) dual

/-- A coordinate lift with the specified geometric inclusions and the actual
comparison to the terminal power. -/
def SliceLift (hn : 0 < n) (h : IsCGWH (JamesSplittingSpec.power n 1))
    (d k : ℕ) (f : Co) :
    letI := P.derived
    let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power n 1,h⟩)
    let X := P.comparison.functor.obj ((U s).inverse.obj W)
    (S k ⟶ underlying P R ⊗ X) → Prop :=
  letI := P.derived
  fun x =>
  ∃ (hd : degreeAt n s d = (k:ℤ)) (u : line P R s n d) (b : H P R s n d d),
    u ≠ 0 ∧
    quotient P R s n d d b = (value P R s n d).map (chain (orientedLeg hn d) f) u ∧
    finishAt P R s n S π hd (comparisonZero n h)
      ((value P R s n d).map (toZero n d) b) = x

include nat in
theorem adjacent_charts {p i : ℕ} [hp : Fact p.Prime] (hi : 0 < i)
    (h : IsCGWH (JamesSplittingSpec.power (p*i) 1)) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
    let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
    let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
    ∃ B : Charts p i (Groups (underlying P R) X S),
      (∀ k (hk : k ≤ i) (x : cycles p (p*i) (2*i-k)) (f : Co),
        (∀ w : WordsAt (p*i) (2*i-k), x.val w.val = (f w.val : ZMod p)) →
          SliceLift P R (i*(p*2-2)) (p*i) S π (Nat.mul_pos hp.out.pos hi) h
            (2*i-k) k f ((B k hk).q x)) ∧
      ∀ k, ∀ hk : 0 < k, ∀ hki : k ≤ i, ∀ (J : Type) (x : J → Groups (underlying P R) X S k),
        Adjacent p i k P (underlying P R) X S x (fun j => connecting B k hk hki (x j)) := by
  let := P.derived
  let := P.braiding
  intro _ dual W X
  let s := i*(p*2-2)
  let n := p*i
  have hn : 0 < n := Nat.mul_pos hp.out.pos hi
  obtain ⟨C,u,hu,lifts,pairs⟩ := paired_charts P R s n S π nat hn dual
  have deg (k : ℕ) (hk : k ≤ i) : degreeAt n s (2*i-k) = (k:ℤ) := by
    have dim := JamesPowerColumns.degree (p := p) hk
    unfold degreeAt n s
    omega
  let c := comparisonZero n h
  let B : Charts p i (Groups (underlying P R) X S) := fun k hk =>
    (C (2*i-k) (by omega)).push (finishAt P R s n S π (deg k hk) c)
  refine ⟨B,?_,fun k hk hki => ?_⟩
  · intro k hk x f hf
    obtain ⟨b,hb,hq⟩ := lifts (2*i-k) (by omega) x f hf
    exact ⟨deg k hk,u _,b,hu _,hb,congrArg (finishAt P R s n S π (deg k hk) c) hq⟩
  have bound : 2*i ≤ n := Nat.mul_le_mul_right i hp.out.two_le
  obtain ⟨t,ht⟩ := pairs (2*i-k) (by omega) (by omega)
  exact adjacent_push P R s n S π nat (p := p) (i := i) rfl (deg k hki)
    (deg (k-1) (by omega)) (by omega) c C (by omega) (by omega) t u hu ht dual

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering.Integral

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers
open JamesPowerLowering JamesPowerLowering.Integral MilnorSpec Lowering
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open TriangleSpec JamesPowerOperationsSpec TheoriesSpec ModOperationsSpec JamesFilteredPowersSpec
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- Unconditional simultaneous generation and all the adjacent clauses, even
when the range also contains higher powers. -/
theorem adjacent_family {p i : ℕ} [Fact p.Prime]
    (P : Presentation.{0}) [Preadditive Ho.{0}]
    (R : ConvenientSpectrum.{0}) (S : ℤ → Ho.{0})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))
    (hi : 0 < i) (h : IsCGWH (JamesSplittingSpec.power (p*i) 1)) :
    letI := P.derived
    letI := P.braiding
    let E := underlying P R
    ∀ [MonObj E], Duality E S (field.{0} p) →
    let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
    let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
    ∃ v : ∀ k, Index p k → (S (k : ℕ) ⟶ E ⊗ X),
      (∀ l z, ∃ n : ℕ, z = n • v 0 l) ∧
      ∀ k, 0 < k → k ≤ i → ∀ r : ℕ, ¬(0 < r ∧ ¬(p = 2 ∧ r = 1)) →
        ∃ w : Index p k → Vec p (k-1),
          (∀ j : Index p k, j.val.1.length ≤ r → Pattern r j (w j)) ∧
          Adjacent p i k P E X S (J := {j : Index p k // j.val.1.length ≤ r})
            (fun j => v k j.val)
            (fun j => ∑ z ∈ (w j.val).support, (w j.val z).val • v (k-1) z) := by
  let := P.derived
  let := P.braiding
  intro E M dual W X
  obtain ⟨A,_,hb⟩ := adjacent_charts P R S π nat hi h dual
  refine ⟨family A,fun j => (family_zero A j).2,fun k hk hki r cond => ?_⟩
  obtain ⟨w,hw⟩ := short_vectors A hk hki r cond
  refine ⟨w,fun j hj => (hw j hj).1,?_⟩
  let J := {j : Index p k // j.val.1.length ≤ r}
  have eq : (fun j : J => connecting A k hk hki (family A k j.val)) =
      fun j => ∑ z ∈ (w j.val).support, (w j.val z).val • family A (k-1) z :=
    funext fun j => (hw j.val j.property).2
  rw [← eq]
  exact hb k hk hki J (fun j => family A k j.val)

end IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering.Integral
open Bar MilnorSpec Lowering JamesPowerColumns.Cells.Sequence
namespace Cartan
variable {p : ℕ} [hp : Fact p.Prime]
set_option maxHeartbeats 1200000

/-- Splitting a column after increasing its size by a prime power. -/
lemma split_shift (a b r : ℕ) (h : p^(r+1) ≤ a+b) :
    let s := p^(r+1)
    coef p a b = (if s ≤ a then coef p (a-s) b else 0) +
      (if s ≤ b then coef p a (b-s) else 0) := by
  let s := p^(r+1)
  let n := a+b-s
  have hs : 0 < s := pow_pos hp.out.pos _
  have he : a+b = s+n := by unfold n s; omega
  have row (j : ℕ) : (s.choose j : ZMod p) =
      (if j = s then 1 else 0) + (if j = 0 then 1 else 0) := by
    by_cases hj : j = s
    · subst j; simp [hs.ne']
    by_cases hz : j = 0
    · subst j; simp [Ne.symm hs.ne']
    simp only [hj,hz,ite_false,add_zero]
    rcases lt_or_gt_of_ne hj with hl|hl
    · exact (ZMod.natCast_eq_zero_iff _ _).mpr (hp.out.dvd_choose_pow hz hj)
    rw [Nat.choose_eq_zero_of_lt hl,Nat.cast_zero]
  change ((a+b).choose a : ZMod p) = _
  rw [he,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Nat.cast_sum,Nat.cast_mul,row,add_mul,ite_mul,one_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_range,Nat.lt_succ_iff,
    Nat.zero_le,ite_true,Nat.sub_zero]
  change _ = (if s ≤ a then coef p (a-s) b else 0) + (if s ≤ b then coef p a (b-s) else 0)
  congr 1
  · split
    · unfold coef; rw [show a-s+b = n by omega]
    · rfl
  · split
    · unfold coef; rw [show a+(b-s) = n by omega]
    · rw [Nat.choose_eq_zero_of_lt (show n < a by omega),Nat.cast_zero]

def shiftPair (p r t a b : ℕ) : ℤ :=
  let s := p^(r+1)
  (if s < a then divCoeff p t (a-s) b else 0) +
  (if s < b then divCoeff p t a (b-s) else 0)

lemma shifted_term (a b r : ℕ) (ha : 0 < a) (hb : 0 < b) (f : ℕ → ZMod p) :
    let s := p^(r+1)
    coef p a b * (if s < a+b then f (a+b-s) else 0) =
      (if s < a then coef p (a-s) b * f (a-s+b) else 0) +
      (if s < b then coef p a (b-s) * f (a+(b-s)) else 0) +
      (if s = a then f b else 0) + (if s = b then f a else 0) := by
  dsimp only
  split
  · rename_i h
    rw [split_shift a b r h.le]
    rw [add_mul,add_right_comm _ _ (if p^(r+1) = a then f b else 0),add_assoc]
    congr 1
    · rcases lt_trichotomy (p^(r+1)) a with e|e|e
      · rw [ite_eq_left e.le,ite_eq_left e,ite_eq_right e.ne,add_zero,show a+b-p^(r+1) = a-p^(r+1)+b by omega]
      · subst a; simp [coef]
      · simp [e.not_ge,e.not_gt,e.ne']
    · rcases lt_trichotomy (p^(r+1)) b with e|e|e
      · rw [ite_eq_left e.le,ite_eq_left e,ite_eq_right e.ne,add_zero,show a+b-p^(r+1) = a+(b-p^(r+1)) by omega]
      · subst b; simp [coef]
      · simp [e.not_ge,e.not_gt,e.ne']
  · split_ifs <;> first | omega | ring

lemma cocycle (t a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    coef p a b * (divCoeff p t (a+b) c : ZMod p) =
      coef p b c * (divCoeff p t a (b+c) : ZMod p) := by
  simpa [coef] using congrArg (Int.cast (R := ZMod p)) (assoc (p := p) t a b c ha hb hc)

lemma shiftPair_boundary (r t a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let s := p^(r+1)
    coef p a b * (shiftPair p r t (a+b) c : ZMod p) -
      coef p b c * (shiftPair p r t a (b+c) : ZMod p) =
    (if a = s then (divCoeff p t b c : ZMod p) else 0) -
      (if c = s then (divCoeff p t a b : ZMod p) else 0) := by
  simp only [shiftPair,Int.cast_add,apply_ite (Int.cast (R := ZMod p)),Int.cast_zero,mul_add]
  rw [shifted_term a b r ha hb (fun x => (divCoeff p t x c : ZMod p)),
      shifted_term b c r hb hc (fun x => (divCoeff p t a x : ZMod p))]
  simp only [@eq_comm ℕ a (p^(r+1)),@eq_comm ℕ c (p^(r+1))]
  simp only [mul_ite,mul_zero]
  have ca : (if p^(r+1) < a then coef p (a-p^(r+1)) b * (divCoeff p t (a-p^(r+1)+b) c : ZMod p) else 0) =
      (if p^(r+1) < a then coef p b c * (divCoeff p t (a-p^(r+1)) (b+c) : ZMod p) else 0) := by
    split
    · exact cocycle _ _ _ _ (by omega) hb hc
    · rfl
  have cb : (if p^(r+1) < b then coef p a (b-p^(r+1)) * (divCoeff p t (a+(b-p^(r+1))) c : ZMod p) else 0) =
      (if p^(r+1) < b then coef p (b-p^(r+1)) c * (divCoeff p t a (b-p^(r+1)+c) : ZMod p) else 0) := by
    split
    · exact cocycle _ _ _ _ ha (by omega) hc
    · rfl
  have cc : (if p^(r+1) < c then coef p a b * (divCoeff p t (a+b) (c-p^(r+1)) : ZMod p) else 0) =
      (if p^(r+1) < c then coef p b (c-p^(r+1)) * (divCoeff p t a (b+(c-p^(r+1))) : ZMod p) else 0) := by
    split
    · exact cocycle _ _ _ _ ha hb (by omega)
    · rfl
  rw [ca,cb,cc]
  abel

def Same (p : ℕ) (f g : Co) : Prop :=
  ∃ h : Co, ∀ w, Positive w → (f w : ZMod p) - (g w : ZMod p) = (aux h w : ZMod p)

variable {f g h : Co}

lemma Same.refl (f : Co) : Same p f f := ⟨0,fun w _ => by rw [zero,Int.cast_zero,sub_self]⟩

lemma Same.trans (a : Same p f g) (b : Same p g h) : Same p f h := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨x+y,fun w hw => by rw [aux_add,Int.cast_add,← hx w hw,← hy w hw]; abel⟩

lemma Same.atom (a : Same p f g) (r : ℕ) :
    Same p (Integral.atom p r f) (Integral.atom p r g) := by
  obtain ⟨x,hx⟩ := a
  refine ⟨0 - Integral.atom p r x,fun w hw => ?_⟩
  rw [aux_sub,zero]
  cases w with
  | nil => simp [Integral.atom,aux]
  | cons b w =>
    have ht : Positive w := fun z hz => hw z (by simp [hz])
    rw [atom_face _ _ _ _ (hw b (by simp)) ht]
    simp only [Int.cast_neg,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
      zero_mul,zero_sub,neg_neg,Integral.atom]
    split
    · exact hx w ht
    · simp

lemma Same.pair (a : Same p f g) (r : ℕ) :
    Same p (Integral.pair p r f) (Integral.pair p r g) := by
  obtain ⟨x,hx⟩ := a
  refine ⟨Integral.pair p r x,fun w hw => ?_⟩
  rw [pair_face _ _ _ hw]
  rcases w with _|⟨b,_|⟨c,w⟩⟩
  · simp [Integral.pair]
  · simp [Integral.pair]
  simp only [Integral.pair,Int.cast_mul,← mul_sub,hx w (fun z hz => hw z (by simp [hz]))]

def move (p r t : ℕ) (f : Co) : Co
  | [] | [_] => 0
  | a::b::w => shiftPair p r t a b * f w

theorem move_pair (r t : ℕ) (hf : Divisible p f) :
    Same p (atom p r (pair p t f)) (pair p t (atom p r f)) := by
  refine ⟨move p r t f,fun w hw => ?_⟩
  rcases w with _|⟨a,_|⟨b,_|⟨c,w⟩⟩⟩
  · simp [atom,pair,aux]
  · simp [atom,pair,aux]
  · simp [atom,pair,aux,move]
  have e := shiftPair_boundary (p := p) r t a b c (hw a (by simp)) (hw b (by simp))
    (hw c (by simp))
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (hf (c::w) (fun x hx => hw x (by simp [hx])))
  rw [aux,aux]
  simp only [move,scale,Int.cast_sub,Int.cast_mul,Int.cast_natCast,z,mul_zero,sub_zero,
    ← mul_assoc,← sub_mul]
  unfold coef at e
  rw [e]
  simp only [atom,pair]
  split_ifs <;> simp [sub_mul]

lemma Same.pad (a : Same p f g) (n : ℕ) :
    Same p (Integral.pad p n f) (Integral.pad p n g) := by
  induction n with
  | zero => exact a
  | succ n ih => exact ih.pair 0

lemma insert_normal (t : ℕ) (l : List ℕ) :
    Same p (insertPair p t l) (pair p t (wedge p l)) := by
  induction l with
  | nil => exact Same.refl _
  | cons a l ih =>
    rw [insertPair]
    split
    · exact (ih.atom a).trans (move_pair a t (wedge_div _))
    · exact Same.refl _

/-- Ordered polynomial factors, leaving the exterior factors at the end. -/
def letter (p a : ℕ) (f : Co) := if p = 2 then atom p (a-1) f else pair p a f
def prefixWord (p : ℕ) (l : List ℕ) (f : Co) := l.foldr (letter p) f

lemma normal (l e : List ℕ) :
    Same p (factors p l e) (prefixWord p l (wedge p e)) := by
  induction l with
  | nil => exact Same.refl _
  | cons a l ih =>
    change Same p _ (letter p a (prefixWord p l (wedge p e)))
    rw [factors,letter]
    split
    · exact ih.atom _
    split
    · subst l; exact insert_normal a e
    · exact ih.pair _

omit hp in
lemma prefix_append (l l' : List ℕ) (f : Co) :
    prefixWord p (l++l') f = prefixWord p l (prefixWord p l' f) := by
  simp [prefixWord]

omit hp in
lemma pad_append (a b : ℕ) (f : Co) : pad p (a+b) f = pad p a (pad p b f) := by
  induction a with
  | zero => simp [pad]
  | succ a ih => rw [Nat.succ_add,pad,pad,ih]

/-- The image of one polynomial letter under the first positive power.
The lowest letter gives padding of weight p at two and p² at odd primes. -/
def descend (p a : ℕ) (f : Co) : Co :=
  if a = 1 then pad p (cost p 1) f else prefixWord p (List.replicate p (a-1)) f

/-- Coefficient of order m in the product of the linear total powers. -/
def expansion (p : ℕ) (f : Co) : List ℕ → ℕ → Co
  | [], 0 => f
  | [], _+1 => 0
  | a::l, 0 => letter p a (expansion p f l 0)
  | a::l, m+1 => letter p a (expansion p f l (m+1)) + descend p a (expansion p f l m)

omit hp in
lemma pair_zero (t : ℕ) : pair p t 0 = 0 := by
  funext w
  rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp [pair]

lemma letter_zero (a : ℕ) : letter p a 0 = 0 := by
  unfold letter
  split
  · funext w; cases w <;> simp [atom]
  · exact pair_zero _

lemma pad_zero (n : ℕ) : pad p n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad,ih,pair_zero]

lemma descend_zero (a : ℕ) : descend p a 0 = 0 := by
  rw [descend]
  split
  · exact pad_zero _
  generalize List.replicate p (a-1) = l
  induction l with
  | nil => rfl
  | cons x l ih => exact (congrArg (letter p x) ih).trans (letter_zero x)

lemma above (l : List ℕ) (m : ℕ) (h : l.length < m) : expansion p f l m = 0 := by
  induction l generalizing m with
  | nil => cases m with
    | zero => omega
    | succ => rfl
  | cons a l ih =>
    simp only [List.length_cons] at h
    cases m with
    | zero => omega
    | succ m =>
      rw [expansion,ih (m+1) (by omega),ih m (by omega),letter_zero,descend_zero,add_zero]

lemma maximal (l : List ℕ) :
    expansion p f l l.length = l.foldr (descend p) f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,expansion,above _ _ (by omega),letter_zero,zero_add,ih,List.foldr_cons]

lemma maximal_copies (t : List ℕ) (ht : Positive t) :
    (t.map Nat.succ).foldr (descend p) f = prefixWord p (copies p t) f := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have ha := ht a (by simp)
    rw [List.map_cons,List.foldr_cons,ih (fun x hx => ht x (by simp [hx])),
      descend,ite_eq_right (by omega : a.succ ≠ 1),Nat.succ_sub_one]
    exact (prefix_append _ _ _).symm

lemma maximal_ones (r : ℕ) :
    (List.replicate r 1).foldr (descend p) f = pad p (r*cost p 1) f := by
  induction r with
  | zero => simp [pad]
  | succ r ih =>
    rw [List.replicate_succ,List.foldr_cons,ih,descend,ite_eq_left rfl,Nat.succ_mul,
      Nat.add_comm,pad_append]

omit hp in
lemma copies_cost (t : List ℕ) (ht : Positive t) :
    ((t.map Nat.succ).map (cost p)).sum = ((copies p t).map (cost p)).sum := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have h : cost p a.succ = p * cost p a := by
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ht a (by simp)).ne'
      unfold cost; split <;> simp [pow_succ']
    change _ = (((List.replicate p a ++ copies p t).map (cost p))).sum
    rw [List.map_cons,List.map_cons,List.sum_cons,h,ih (fun x hx => ht x (by simp [hx])),
      List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,smul_eq_mul]

variable {k d i m : ℕ}

lemma target_data (j : Index p k) (z : Index p d) (hm : 0 < m)
    (hz : Step m j z) (hk : k ≤ i) :
    ∃ r t, Positive t ∧ j.val.1 = List.replicate r 1 ++ t.map Nat.succ ∧
      z.val.1 = copies p t ∧ z.val.2 = j.val.2 ∧ padding i z = padding i j + r*cost p 1 := by
  obtain ⟨_,h⟩ := hz
  rw [ite_eq_right hm.ne'] at h
  obtain ⟨he,r,t,hj,ht⟩ := h
  have pos : Positive t := by
    intro x hx
    apply z.property.1 x
    rw [ht]
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_replicate.mpr ⟨hp.out.ne_zero,rfl⟩⟩
  refine ⟨r,t,pos,hj,ht,he,?_⟩
  have h := enough j hk
  unfold padding
  rw [ht,he]
  simp only [hj,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
    smul_eq_mul,copies_cost t pos] at h ⊢
  omega

def term (i m : ℕ) (j : Index p k) :=
  pad p (padding i j) (expansion p (wedge p j.val.2) j.val.1 m)

theorem maximal_term (j : Index p k) (z : Index p d) (hm : 0 < m)
    (hz : Step m j z) (hk : k ≤ i) :
    Same p (rep i z) (term i m j) := by
  obtain ⟨r,t,pos,hj,ht,he,hpad⟩ := target_data j z hm hz hk
  unfold term rep
  rw [← hz.1,maximal,hj,List.foldr_append,maximal_copies t pos,maximal_ones,
    ← pad_append,← hpad,← ht,← he]
  exact (normal _ _).pad _

lemma div_letter (h : Divisible p f) (a : ℕ) : Divisible p (letter p a f) := by
  rw [letter]; split
  · exact h.atom _
  · exact h.pair _

lemma div_pad (h : Divisible p f) (b : ℕ) : Divisible p (pad p b f) := by
  induction b with
  | zero => exact h
  | succ b ih => exact ih.pair _

lemma div_descend (h : Divisible p f) (a : ℕ) : Divisible p (descend p a f) := by
  rw [descend]; split
  · exact div_pad h _
  generalize List.replicate p (a-1) = l
  induction l with
  | nil => exact h
  | cons x l ih => exact div_letter ih _

lemma div_expansion (h : Divisible p f) (l : List ℕ) (m : ℕ) :
    Divisible p (expansion p f l m) := by
  induction l generalizing m with
  | nil =>
    cases m with
    | zero => exact h
    | succ m => exact fun w _ => by rw [expansion,zero]; exact dvd_zero _
  | cons x l ih =>
    cases m with
    | zero => exact div_letter (ih _) x
    | succ m =>
      intro w hw
      rw [expansion,aux_add]
      exact dvd_add (div_letter (ih _) x w hw) (div_descend (ih _) x w hw)

def coefficient (i m d : ℕ) (j : Index p k) : cycles p (p*i) (2*i-d) :=
  ⟨fun w => (term i m j w : ZMod p),by
    intro w hw
    rw [← reduceAux]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (div_pad (div_expansion (wedge_div _) _ _) _ w hw.1)⟩

/-- Check both weight and filtration for all the Cartan terms, including
the nonmaximal ones. -/
def width (p : ℕ) := if p = 2 then 1 else 2

variable {N b : ℕ}
lemma letter_support (h : Supported f N b) (a : ℕ) :
    Supported (letter p a f) (p*cost p a+N) (width p+b) := by
  unfold letter cost width
  split
  · exact h.atom _
  · exact h.pair _

lemma prefix_support (h : Supported f N b) (l : List ℕ) :
    Supported (prefixWord p l f) (p*(l.map (cost p)).sum+N) (l.length*width p+b) := by
  induction l with
  | nil => simpa [prefixWord]
  | cons a l ih =>
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul,
      add_assoc,add_left_comm,add_comm,prefixWord,List.foldr_cons] using letter_support (p := p) ih a

lemma descend_support (h : Supported f N b) (a : ℕ) (ha : 0 < a) :
    Supported (descend p a f) (p*cost p a+N) (width p+dropSize p+b) := by
  have hp2 := hp.out.two_le
  rw [descend]
  split
  · rename_i e
    subst a
    rw [show width p + dropSize p = 2 * cost p 1 by
      unfold width dropSize cost; split <;> simp <;> omega]
    exact h.pad _
  · have e : cost p a = p * cost p (a-1) := by
      obtain ⟨r,hr⟩ : ∃ r, a = r+1+1 := ⟨a-2,by omega⟩
      rw [hr]
      unfold cost
      split <;> simp [pow_succ']
    have hw : width p + dropSize p = p * width p := by
      unfold width dropSize; split <;> omega
    rw [e,hw]
    simpa only [List.map_replicate,List.sum_replicate,smul_eq_mul,List.length_replicate]
      using prefix_support (p := p) h (List.replicate p (a-1))

lemma expansion_support (h : Supported f N b) (l : List ℕ) (hl : Positive l) (m : ℕ) :
    Supported (expansion p f l m) (p*(l.map (cost p)).sum+N)
      (l.length*width p+b+m*dropSize p) := by
  induction l generalizing m with
  | nil =>
    cases m with
    | zero => simpa [expansion]
    | succ => simp [Supported,expansion]
  | cons a l ih =>
    have ha := hl a (by simp)
    specialize ih (fun x hx => hl x (by simp [hx]))
    have left (m : ℕ) :
        Supported (letter p a (expansion p f l m)) (p*((a::l).map (cost p)).sum+N)
          ((a::l).length*width p+b+m*dropSize p) := by
      simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul,
        add_assoc,add_left_comm,add_comm] using letter_support (p := p) (ih m) a
    cases m with
    | zero => exact left 0
    | succ m =>
      rw [expansion]
      intro w hw hn
      by_cases hx : letter p a (expansion p f l (m+1)) w = 0
      · rw [Pi.add_apply,hx,zero_add] at hn
        simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul,
          add_assoc,add_left_comm,add_comm] using descend_support (p := p) (ih m) a ha w hw hn
      exact left (m+1) w hw hx

lemma term_support (j : Index p k) (hk : k ≤ i) (m : ℕ) :
    Supported (term i m j) (p*i) (2*i-k+m*dropSize p) := by
  have h := (expansion_support (p := p) (wedge_support (p := p) j.val.2) j.val.1
    j.property.1 m).pad (p := p) (padding i j)
  have hl := list_cost (p := p) _ j.property.1
  have he := wedge_cost (p := p) j.val.2
  have hd := j.property.2.2.2.2
  have hb := enough j hk
  rw [← Nat.mul_add p (j.val.1.map (cost p)).sum,← Nat.mul_add,
    padding,Nat.sub_add_cancel hb] at h
  unfold term padding
  unfold width at h
  convert h using 1
  omega

section
variable {G : ℕ → Type*} [∀ k, AddCommGroup (G k)]

def value (A : Charts p i G) (m d : ℕ) (j : Index p k) : G d :=
  if h : d ≤ i then (A d h).q (coefficient i m d j) else 0

lemma value_eq (A : Charts p i G) (j : Index p k) (z : Index p d)
    (h : Same p (rep i z) (term i m j)) :
    value A m d j = family A d z := by
  unfold value family
  split
  · rename_i hd
    symm
    rw [← sub_eq_zero,← map_sub,(A d hd).ker]
    obtain ⟨g,hg⟩ := h
    refine ⟨fun w => (g w : ZMod p),fun w hw => ?_⟩
    rw [← reduceAux]
    exact hg w hw.1
  · rfl

lemma value_zero (A : Charts p i G) (j : Index p k) :
    value A 0 k j = family A k j := by
  apply value_eq
  have he (l : List ℕ) : expansion p (wedge p j.val.2) l 0 =
      prefixWord p l (wedge p j.val.2) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [expansion,ih]; rfl
  unfold term rep
  rw [he]
  exact (normal _ _).pad _

lemma value_above (A : Charts p i G) (j : Index p k) (h : j.val.1.length < m) :
    value A m d j = 0 := by
  have hz : coefficient i m d j = 0 := by
    apply Subtype.ext
    funext w
    change (term i m j w : ZMod p) = 0
    rw [term,above _ _ h,pad_zero]
    simp
  simp [value,hz]

theorem value_maximal (A : Charts p i G) (j : Index p k) (z : Index p d)
    (hk : k ≤ i) (hm : 0 < m) (hz : Step m j z) :
    value A m d j = family A d z :=
  value_eq A j z (maximal_term j z hm hz hk)

end

section
variable {D : Type 1} [Category.{1} D] [MonoidalCategory D] [Preadditive D]
  {E X : D} {S : ℤ → D}

/-- Comparison with the explicit cellular total power. A nonzero factor
allows for the orientations of the generators in different dimensions. -/
def Comparison (E X : D) (S : ℤ → D) (A : Charts p i (Groups E X S)) :=
  ∀ k, 0 < k → k ≤ i → ∀ m : ℕ, 0 < m → m * dropSize p ≤ k →
    ¬ (p = 2 ∧ m = 1) →
    let d := k - m * dropSize p
    ∃ f : Groups E X S k →+ Groups E X S d, Realized E X S f ∧
      ∀ j : Index p k, j.val.1.length ≤ m → ∃ c : ZMod p, c ≠ 0 ∧
        f (value A 0 k j) = c.val • value A m d j

theorem higher_iff (A : Charts p i (Groups E X S)) :
    Higher E X S A ↔ Comparison E X S A := by
  constructor
  · intro H k hk hi m hm hmk hn d
    obtain ⟨f,hf,ha⟩ := H k hk hi m hm hmk hn
    refine ⟨f,hf,fun j hj => ?_⟩
    rw [value_zero]
    rcases hj.eq_or_lt with e|e
    · rw [value_maximal A j (powerTarget j m hm e) hi hm (powerTarget_step j m hm e)]
      exact (ha j).2 e
    · exact ⟨1,one_ne_zero,by rw [(ha j).1 e,value_above A j e,smul_zero]⟩
  · intro H k hk hi m hm hmk hn d
    obtain ⟨f,hf,ha⟩ := H k hk hi m hm hmk hn
    refine ⟨f,hf,fun j => ⟨fun hj => ?_,fun hj => ?_⟩⟩
    · obtain ⟨c,_,hc⟩ := ha j hj.le
      rw [value_zero,value_above A j hj,smul_zero] at hc
      exact hc
    · obtain ⟨c,hc,eq⟩ := ha j hj.le
      rw [value_zero,value_maximal A j (powerTarget j m hm hj) hi hm
        (powerTarget_step j m hm hj)] at eq
      exact ⟨c,hc,eq⟩
end
end Cartan
end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering.Integral

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers.Juxtaposition
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube JamesPowerColumns Topology
open scoped unitInterval
variable {n m d e : ℕ}

def west (x : ℝ) := -Real.exp (-x)
def east (x : ℝ) := Real.exp x

lemma west_mono : StrictMono west := fun _ _ h => neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg h))
lemma east_mono : StrictMono east := fun _ _ h => Real.exp_lt_exp.mpr h
lemma between (x y : ℝ) : west x < east y :=
  lt_trans (neg_neg_of_pos (Real.exp_pos (-x))) (Real.exp_pos y)

def points (x : Config n) (y : Config m) : Config (n+m) :=
  ⟨Fin.append (fun i => (west (x.val i).1,(x.val i).2))
    (fun j => (east (y.val j).1,(y.val j).2)),by
      apply Fin.append_injective_iff.mpr
      refine ⟨fun i j h => x.property (Prod.ext (west_mono.injective (congrArg Prod.fst h))
        (Prod.mk.inj h).2),fun i j h => y.property (Prod.ext
        (east_mono.injective (congrArg Prod.fst h)) (Prod.mk.inj h).2),?_⟩
      exact fun i j h => (between _ _).ne (congrArg Prod.fst h)⟩

abbrev Input (n : ℕ) := Config n × Box n
def join (x : Input n) (y : Input m) : Input (n+m) :=
  (points x.1 y.1,Fin.append x.2 y.2)

lemma join_continuous : Continuous (fun z : Input n × Input m => join z.1 z.2) := by
  unfold join points
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
      simp only [Fin.append_left,Fin.append_right,west,east]
    · have h : Continuous (fun z : Input n × Input m => z.1.1.val a) :=
        (continuous_apply _).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      exact ((Real.continuous_exp.comp h.fst.neg).neg.prodMk h.snd)
    · have h : Continuous (fun z : Input n × Input m => z.2.1.val b) :=
        (continuous_apply _).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      exact (Real.continuous_exp.comp h.fst).prodMk h.snd
  · apply continuous_pi
    intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
      simp only [Fin.append_left,Fin.append_right] <;> fun_prop

def permSum (s₁ : Equiv.Perm (Fin n)) (s₂ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (n+m)) :=
  finSumFinEquiv.symm.trans ((s₁.sumCongr s₂).trans finSumFinEquiv)

lemma relabel_join (x : Input n) (y : Input m) (s₁ : Equiv.Perm (Fin n)) (s₂ : Equiv.Perm (Fin m)) :
    join (relabel s₁ x) (relabel s₂ y) = relabel (permSum s₁ s₂) (join x y) := by
  apply Prod.ext
  · apply Subtype.ext
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
      simp [join,points,relabel,perm,permSum]
  · funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
      simp [join,relabel,permSum]

def disk (x : Disk n) (y : Disk m) : Disk (n+m) :=
  Quot.lift (fun a : Input n => Quot.lift (fun b : Input m => proj _ (join a b))
    (by
      rintro b _ ⟨s₂,rfl⟩
      exact (proj_eq _ _).mpr ⟨_,relabel_join a b (Equiv.refl _) s₂⟩) y)
    (by
      rintro a _ ⟨s₁,rfl⟩
      induction y using Quot.ind with
      | _ b => exact (proj_eq _ _).mpr ⟨_,relabel_join a b s₁ (Equiv.refl _)⟩) x

lemma disk_continuous : Continuous (fun z : Disk n × Disk m => disk z.1 z.2) :=
  ((open_proj n).prodMap (open_proj m)).isQuotientMap.continuous_iff.mpr
    ((open_proj (n+m)).continuous.comp join_continuous)

lemma disk_face (x : Disk n) (y : Disk m) : Face (disk x y) ↔ Face x ∨ Face y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change (∃ i, Fin.append a.2 b.2 i = 0 ∨ Fin.append a.2 b.2 i = 1) ↔
        (∃ i, a.2 i = 0 ∨ a.2 i = 1) ∨ (∃ i, b.2 i = 0 ∨ b.2 i = 1)
      constructor
      · rintro ⟨i,hi⟩
        revert hi
        refine Fin.addCases (fun j h => Or.inl ⟨j,?_⟩) (fun j h => Or.inr ⟨j,?_⟩) i <;>
          simpa using h
      · rintro (⟨i,h⟩|⟨i,h⟩)
        · exact ⟨Fin.castAdd m i,by simpa using h⟩
        · exact ⟨Fin.natAdd n i,by simpa using h⟩

lemma separated_join {x : Config n} {y : Config m} (hx : separated d x) (hy : separated e y) :
    separated (d+e) (points x y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  let f := Fin.append (Fin.castAdd m ∘ a) (Fin.natAdd n ∘ b)
  have eq : (fun i => ((points x y).val (f i)).1) =
      Fin.append (fun i => west (x.val (a i)).1) (fun j => east (y.val (b j)).1) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [points,f]
  refine ⟨f,eq.symm ▸ ?_⟩
  exact Fin.append_injective_iff.mpr ⟨west_mono.injective.comp ha,east_mono.injective.comp hb,
    fun _ _ => (between _ _).ne⟩

lemma disk_stage {x : Disk n} {y : Disk m} (hx : x ∈ stage n d) (hy : y ∈ stage m e) :
    disk x y ∈ stage (n+m) (d+e) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact separated_join (x := a.1) (y := b.1) hx hy

def stageProduct : C(stage n d × stage m e,stage (n+m) (d+e)) :=
  ⟨fun z => ⟨disk z.1.val z.2.val,disk_stage z.1.property z.2.property⟩,
    (disk_continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩


def concat (b : Blocks n d) (c : Blocks m e) : Blocks (n+m) (d+e) where
  col := Fin.append (Fin.castAdd e ∘ b.col) (Fin.natAdd d ∘ c.col)
  mono := by
    intro i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      refine Fin.addCases (fun z => ?_) (fun z => ?_) j <;>
      simp only [Fin.append_left,Fin.append_right,Function.comp_apply]
    · intro h; have := b.mono (show a ≤ z by simp only [Fin.le_def,Fin.val_castAdd] at *; omega); simp only [Fin.le_def,Fin.val_castAdd] at *; omega
    · simp only [Fin.le_def,Fin.val_castAdd,Fin.val_natAdd] at *; omega
    · simp only [Fin.le_def,Fin.val_castAdd,Fin.val_natAdd] at *; omega
    · intro h; have := c.mono (show a ≤ z by simp only [Fin.le_def,Fin.val_natAdd] at *; omega); simp only [Fin.le_def,Fin.val_natAdd] at *; omega
  onto := by
    intro j
    refine Fin.addCases (fun u => ?_) (fun v => ?_) j
    · obtain ⟨i,rfl⟩ := b.onto u
      exact ⟨Fin.castAdd m i,by simp⟩
    · obtain ⟨i,rfl⟩ := c.onto v
      exact ⟨Fin.natAdd n i,by simp⟩

lemma size_left (b : Blocks n d) (c : Blocks m e) (i : Fin d) :
    (concat b c).size (Fin.castAdd e i) = b.size i := by
  unfold Blocks.size
  symm
  apply Finset.card_bij (fun j _ => Fin.castAdd m j)
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    simp [concat,(Finset.mem_filter.mp hj).2]
  · intros; simp only [Fin.ext_iff,Fin.val_castAdd] at *; omega
  · intro j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · intro h
      exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [concat] using (Finset.mem_filter.mp h).2⟩,rfl⟩
    · intro h; exfalso; have hh := (Finset.mem_filter.mp h).2; simp [concat] at hh; simp only [Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] at *; omega

lemma size_right (b : Blocks n d) (c : Blocks m e) (i : Fin e) :
    (concat b c).size (Fin.natAdd d i) = c.size i := by
  unfold Blocks.size
  symm
  apply Finset.card_bij (fun j _ => Fin.natAdd n j)
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    simp [concat,(Finset.mem_filter.mp hj).2]
  · intros; simp only [Fin.ext_iff,Fin.val_natAdd] at *; omega
  · intro j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · intro h; exfalso; have hh := (Finset.mem_filter.mp h).2; simp [concat] at hh; simp only [Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] at *; omega
    · intro h
      exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [concat] using (Finset.mem_filter.mp h).2⟩,rfl⟩

theorem word_concat (b : Blocks n d) (c : Blocks m e) :
    (concat b c).word.val = b.word.val ++ c.word.val := by
  change List.ofFn (concat b c).size = List.ofFn b.size ++ List.ofFn c.size
  rw [List.ofFn_add]
  exact congrArg₂ List.append (congrArg List.ofFn (funext (size_left b c)))
    (congrArg List.ofFn (funext (size_right b c)))

variable {b : Blocks n d} {c : Blocks m e} {x : Input n} {y : Input m}

lemma core_join (hx : core b x) (hy : core c y) : core (concat b c) (join x y) := by
  intro i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun z => ?_) (fun z => ?_) j <;>
    simp only [concat,join,points,Fin.append_left,Fin.append_right,Function.comp_apply]
  · intro h; rw [hx a z (by simp only [Fin.ext_iff,Fin.val_castAdd] at *; omega)]
  · intro h; exfalso; simp only [Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] at *; omega
  · intro h; exfalso; simp only [Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] at *; omega
  · intro h; rw [hy a z (by simp only [Fin.ext_iff,Fin.val_natAdd] at *; omega)]

lemma tube_join (tx : x ∈ tube b) (ty : y ∈ tube c) (hx : core b x) (hy : core c y) :
    join x y ∈ tube (concat b c) := by
  constructor
  · intro i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      refine Fin.addCases (fun z => ?_) (fun z => ?_) j <;>
      simp only [concat,join,points,Fin.append_left,Fin.append_right,Function.comp_apply]
    · intro h l; exact tx.1 a z (by simp only [Fin.ext_iff,Fin.lt_def,Fin.val_castAdd] at *; omega) (by simp only [Fin.ext_iff,Fin.lt_def,Fin.val_castAdd] at *; omega)
    · intro h; exfalso; simp only [Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] at *; omega
    · intro h; exfalso; simp only [Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] at *; omega
    · intro h l; exact ty.1 a z (by simp only [Fin.ext_iff,Fin.lt_def,Fin.val_natAdd] at *; omega) (by simp only [Fin.ext_iff,Fin.lt_def,Fin.val_natAdd] at *; omega)
  · intro i j k l hij
    rw [core_join hx hy i j hij,sub_self,sub_pos]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) k <;>
      refine Fin.addCases (fun z => ?_) (fun z => ?_) l <;>
      simp only [concat,join,points,Fin.append_left,Fin.append_right,Function.comp_apply]
    · intro h; exact west_mono (tube_order tx (i := a) (j := z) (by simp only [Fin.ext_iff,Fin.lt_def,Fin.val_castAdd] at *; omega))
    · intro _; exact between _ _
    · intro h; exfalso; simp only [Fin.ext_iff,Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at *; omega
    · intro h; exact east_mono (tube_order ty (i := a) (j := z) (by simp only [Fin.ext_iff,Fin.lt_def,Fin.val_natAdd] at *; omega))

open JointGeometry.Spectra.Specs JamesSplittingSpec
open private expLaw from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

abbrev AugDisk (n : ℕ) := Disk n ⊕ Unit

def ontoPower (n : ℕ) : AugDisk n → power n 1 :=
  fun a => configurationThom n (Quot.mk (collapseRel (atFace n)) a)

lemma quotient_power (n : ℕ) : IsQuotientMap (ontoPower n) :=
  (configurationThom n).isQuotientMap.comp isQuotientMap_quot_mk

lemma onto_base {x : AugDisk n} (hx : atFace n x) : ontoPower n x = (power n 1).point :=
  (congrArg (configurationThom n) (Quot.sound (r := collapseRel (atFace n))
    (a := x) (b := .inr ()) ⟨hx,trivial⟩)).trans (configurationThom_base n)

def raw (x : AugDisk n) (y : AugDisk m) : power (n+m) 1 :=
  match x,y with
  | .inl a,.inl b => ontoPower _ (.inl (disk a b))
  | _,_ => (power (n+m) 1).point

lemma raw_base {a : AugDisk n} {b : AugDisk m} (h : atFace n a ∨ atFace m b) :
    raw a b = (power (n+m) 1).point := by
  cases a <;> cases b <;> try rfl
  exact onto_base ((disk_face _ _).mpr h)

def thomProduct (x : Thom n) (y : Thom m) : power (n+m) 1 :=
  Quot.lift (fun a : AugDisk n => Quot.lift (raw a) (by
    intro b b' h
    exact (raw_base (Or.inr h.1)).trans (raw_base (Or.inr h.2)).symm) y)
    (by
      intro a a' h
      induction y using Quot.ind with
      | _ b => exact (raw_base (a := a) (b := b) (Or.inl h.1)).trans (raw_base (a := a') (b := b) (Or.inl h.2)).symm) x

def product (x : power n 1) (y : power m 1) : power (n+m) 1 :=
  thomProduct ((configurationThom n).symm x) ((configurationThom m).symm y)

lemma product_apply (x : AugDisk n) (y : AugDisk m) :
    product (ontoPower _ x) (ontoPower _ y) = raw x y := by
  unfold product ontoPower
  erw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  rfl

lemma raw_continuous : Continuous (fun z : AugDisk n × AugDisk m => raw z.1 z.2) := by
  apply Homeomorph.sumProdDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sum_dom.mpr
  refine ⟨?_,continuous_const⟩
  apply Homeomorph.prodSumDistrib.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sum_dom.mpr
  exact ⟨(quotient_power (n+m)).continuous.comp (continuous_inl.comp disk_continuous),continuous_const⟩

lemma product_base {a : power n 1} {b : power m 1}
    (h : a = (power n 1).point ∨ b = (power m 1).point) :
    product a b = (power (n+m) 1).point := by
  rcases h with rfl|rfl
  · obtain ⟨y,rfl⟩ := (quotient_power m).surjective b
    rw [← onto_base (x := (Sum.inr () : AugDisk n)) trivial,product_apply]
    exact raw_base (.inl trivial)
  · obtain ⟨x,rfl⟩ := (quotient_power n).surjective a
    rw [← onto_base (x := (Sum.inr () : AugDisk m)) trivial,product_apply]
    exact raw_base (.inr trivial)

lemma product_continuous (hn : IsCGWH (power n 1)) (hm : IsCGWH (power m 1)) :
    Continuous[TopologicalSpace.compactlyGenerated.{0} (power n 1 × power m 1),inferInstance]
      (fun z : power n 1 × power m 1 => product z.1 z.2) := by
  let := hn.1
  let := hm.1
  let := diskLC n
  have h : Continuous (fun z : AugDisk n × power m 1 => product (ontoPower n z.1) z.2) := by
    apply Homeomorph.sumProdDistrib.symm.isQuotientMap.continuous_iff.mpr
    apply continuous_sum_dom.mpr
    constructor
    · apply (quotient_power m).continuous_lift_prod_right
      change Continuous (fun z : Disk n × AugDisk m =>
        product (ontoPower _ (.inl z.1)) (ontoPower _ z.2))
      simp only [product_apply]
      exact raw_continuous.comp ((continuous_inl.comp continuous_fst).prodMk continuous_snd)
    · apply (quotient_power m).continuous_lift_prod_right
      change Continuous (fun z : Unit × AugDisk m =>
        product (ontoPower n (.inr z.1)) (ontoPower _ z.2))
      simp only [product_apply]
      exact raw_continuous.comp ((continuous_inr.comp continuous_fst).prodMk continuous_snd)
  have h' (x : power n 1) : Continuous (product (m := m) x) := by
    obtain ⟨a,rfl⟩ := (quotient_power n).surjective x
    exact h.comp (continuous_const.prodMk continuous_id)
  let f := fun x : power n 1 => (⟨_,h' x⟩ : C(power m 1,power (n+m) 1))
  apply (expLaw f).mp
  apply (quotient_power n).continuous_iff.mpr
  exact (ContinuousMap.curry ⟨_,h⟩).continuous

def multiply (hn : IsCGWH (power n 1)) (hm : IsCGWH (power m 1)) :
    BasedMap (smash (power n 1) (power m 1)) (power (n+m) 1) := by
  let f := fun z : power n 1 × power m 1 => product z.1 z.2
  refine ⟨⟨Quot.lift f ?_,@continuous_quot_lift _ _ (TopologicalSpace.compactlyGenerated.{0} _)
      _ _ f _ (product_continuous hn hm)⟩,?_⟩
  · intro a b h
    exact (product_base h.1).trans (product_base h.2).symm
  · exact product_base (a := (power n 1).point) (b := (power m 1).point) (Or.inl rfl)

/-- The configuration factors used to build the products are themselves
compactly generated and weak Hausdorff, also for zero points. -/
lemma powerCG (n : ℕ) : IsCGWH (power n 1) := by
  let := diskHausdorff n
  let := diskLC n
  let : SecondCountableTopology (Disk n) := (open_proj n).secondCountableTopology
  have sep (x y : AugDisk n) (hx : ¬ atFace n x) (hxy : x ≠ y) :
      Disjoint (𝓝 (ontoPower n x)) (𝓝 (ontoPower n y)) := by
    cases x with
    | inr => exact (hx trivial).elim
    | inl x =>
      have closed : IsClosed {a : AugDisk n | atFace n a} :=
        isClosed_sum_iff.mpr ⟨face_closed n,isClosed_univ⟩
      let B := ({y} : Set (AugDisk n)) ∪ {a | atFace n a}
      have hd : Disjoint ({x} : Set (Disk n)) (Sum.inl ⁻¹' B) :=
        Set.disjoint_singleton_left.mpr (fun h => Or.elim h hxy hx)
      obtain ⟨v,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
        ((isClosed_singleton.union closed).preimage continuous_inl) hd
      let f : AugDisk n → ℝ := Sum.elim v (fun _ => 1)
      have hf : Continuous f := continuous_sum_dom.mpr ⟨v.continuous,continuous_const⟩
      have hB (z : AugDisk n) (hz : z ∈ B) : f z = 1 := by
        cases z with
        | inl a => exact h₁ (show a ∈ Sum.inl ⁻¹' B from hz)
        | inr => rfl
      have compat : ∀ a b, collapseRel (atFace n) a b → f a = f b :=
        fun a b h => (hB a (Or.inr h.1)).trans (hB b (Or.inr h.2)).symm
      let g : Thom n → ℝ := Quot.lift f compat
      have hg : Continuous g := continuous_quot_lift _ hf
      let u := g ∘ (configurationThom n).symm
      have hu : Continuous u := hg.comp (configurationThom n).symm.continuous
      have ev (a : AugDisk n) : u (ontoPower n a) = f a := by
        unfold u ontoPower
        change g ((configurationThom n).symm ((configurationThom n) _)) = _
        erw [Homeomorph.symm_apply_apply]
      apply (hu.tendsto _).disjoint _ (hu.tendsto _)
      rw [ev,ev,show f (.inl x) = 0 from h₀ (Set.mem_singleton _),
        show f y = 1 from hB y (Or.inl (Set.mem_singleton _))]
      exact disjoint_nhds_nhds.mpr zero_ne_one
  let : T2Space (power n 1) := by
    apply t2Space_iff_disjoint_nhds.mpr
    intro a b h
    obtain ⟨x,rfl⟩ := (quotient_power n).surjective a
    obtain ⟨y,rfl⟩ := (quotient_power n).surjective b
    by_cases hx : atFace n x
    · apply Disjoint.symm
      exact sep y x (fun hy => h ((onto_base hx).trans (onto_base hy).symm))
        (fun e => h (congrArg _ e.symm))
    exact sep x y hx (fun e => h (congrArg _ e))
  refine ⟨?_,fun K a b => isClosed_eq a.continuous b.continuous⟩
  exact uCompactlyGeneratedSpace_of_coinduced (quotient_power n).continuous
    (quotient_power n).eq_coinduced

theorem multiply_chart (x : Input n) (y : Input m) :
    multiply (powerCG n) (powerCG m)
      (SpaceBridge.smashPoint _ _ (ontoPower n (.inl (proj n x))) (ontoPower m (.inl (proj m y)))) =
        ontoPower (n+m) (.inl (proj _ (join x y))) :=
  product_apply (.inl (proj n x)) (.inl (proj m y))

end IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers.Juxtaposition

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers.Juxtaposition
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube JamesPowerColumns Topology
open scoped unitInterval
variable {n m d e : ℕ}
open JamesPowerColumns.Cells.Sequence.Degrees
open scoped Classical
set_option maxHeartbeats 1200000

variable (b : Blocks n d) (c : Blocks m e)

def offsetSum (i : Fin (n+m)) : b.Normal × c.Normal →ₗ[ℝ] ℝ :=
  Fin.append (fun j => (Refinement.coord b j).comp (LinearMap.fst ℝ _ _))
    (fun j => (Refinement.coord c j).comp (LinearMap.snd ℝ _ _)) i

@[simp] lemma offset_left (i : Fin n) (v : b.Normal × c.Normal) :
    offsetSum b c (Fin.castAdd m i) v = b.offset v.1 i := by
  unfold offsetSum
  rw [Fin.append_left]; rfl

@[simp] lemma offset_right (i : Fin m) (v : b.Normal × c.Normal) :
    offsetSum b c (Fin.natAdd n i) v = c.offset v.2 i := by
  unfold offsetSum
  rw [Fin.append_right]; rfl

def transverse : b.Normal × c.Normal →ₗ[ℝ] (concat b c).Normal :=
  LinearMap.pi fun i => offsetSum b c i.val -
    offsetSum b c ((concat b c).anchor ((concat b c).col i.val))

lemma offset_transverse (v : b.Normal × c.Normal) (i : Fin (n+m)) :
    (concat b c).offset (transverse b c v) i = offsetSum b c i v -
      offsetSum b c ((concat b c).anchor ((concat b c).col i)) v := by
  by_cases h : i ∈ Set.range (concat b c).anchor
  · obtain ⟨j,rfl⟩ := h; simp
  · exact (concat b c).offset_free _ ⟨i,h⟩

lemma preserve_difference (v : b.Normal × c.Normal) (i j : Fin (n+m))
    (h : (concat b c).col i = (concat b c).col j) :
    ((concat b c).point (transverse b c v) i).1 -
      ((concat b c).point (transverse b c v) j).1 =
        offsetSum b c i v - offsetSum b c j v := by
  simp only [Blocks.point,offset_transverse,h]
  ring

lemma transverse_injective : Function.Injective (transverse b c) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have eq (i j) (h : (concat b c).col i = (concat b c).col j) :
      offsetSum b c i v = offsetSum b c j v := by
    apply sub_eq_zero.mp
    rw [← preserve_difference b c v i j h,hv]
    simp [Blocks.point,h,Blocks.offset]
  apply Prod.ext
  · funext i
    have h := eq (Fin.castAdd m i.val) (Fin.castAdd m (b.anchor (b.col i.val))) (by simp [concat])
    simpa using h
  · funext i
    have h := eq (Fin.natAdd n i.val) (Fin.natAdd n (c.anchor (c.col i.val))) (by simp [concat])
    simpa using h

def normalEquiv : (b.Normal × c.Normal) ≃ₗ[ℝ] (concat b c).Normal := by
  apply LinearMap.linearEquivOfInjective (transverse b c) (transverse_injective b c)
  have le : d ≤ n := by simpa using Fintype.card_le_of_surjective _ b.onto
  have le' : e ≤ m := by simpa using Fintype.card_le_of_surjective _ c.onto
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,Module.finrank_pi,
    ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    b.free_card,c.free_card,(concat b c).free_card]
  omega

abbrev Params := (b.Normal × c.Normal) × (Box n × Box m)

def initial (z : Params b c) :=
  join (b.slice z.1.1 z.2.1).val (c.slice z.1.2 z.2.2).val

def finalSlice (z : Params b c) :=
  (concat b c).slice (normalEquiv b c z.1) (Fin.append z.2.1 z.2.2)

lemma initial_cont : Continuous (initial b c) :=
  join_continuous.comp
    ((continuous_subtype_val.comp (b.slice_cont.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))).prodMk
    (continuous_subtype_val.comp (c.slice_cont.comp
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))))

set_option maxHeartbeats 250000 in
lemma final_cont : Continuous (finalSlice b c) := by
  have l : Continuous (fun z : Params b c => normalEquiv b c z.1) :=
    ((normalEquiv b c).toLinearMap.continuous_of_finiteDimensional).comp continuous_fst
  have r : Continuous (fun z : Params b c => Fin.append z.2.1 z.2.2) := by
    apply continuous_pi
    intro j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;>
      simp only [Fin.append_left,Fin.append_right] <;> fun_prop
  have h := (concat b c).slice_cont.comp (l.prodMk r)
  exact h

lemma horizontal (z : Params b c) (i j : Fin (n+m)) :
    ((initial b c z).1.val i).1 < ((initial b c z).1.val j).1 ↔
      ((finalSlice b c z).val.1.val i).1 < ((finalSlice b c z).val.1.val j).1 := by
  have distinct (a u) (h : (concat b c).col a < (concat b c).col u) :
      ((initial b c z).1.val a).1 < ((initial b c z).1.val u).1 := by
    revert h
    refine Fin.addCases (fun x => ?_) (fun x => ?_) a <;>
      refine Fin.addCases (fun y => ?_) (fun y => ?_) u <;>
      simp only [initial,concat,join,points,Fin.append_left,Fin.append_right,Function.comp_apply,
        Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd]
    · exact fun h => west_mono (tube_order (b.slice z.1.1 z.2.1).property (i := x) (j := y) h)
    · exact fun _ => between _ _
    · omega
    · exact fun h => east_mono (tube_order (c.slice z.1.2 z.2.2).property (i := x) (j := y)
        (Nat.lt_of_add_lt_add_left h))
  have dest (a u) (h : (concat b c).col a < (concat b c).col u) :
      ((finalSlice b c z).val.1.val a).1 < ((finalSlice b c z).val.1.val u).1 :=
    tube_order (finalSlice b c z).property h
  rcases lt_trichotomy ((concat b c).col i) ((concat b c).col j) with h|h|h
  · exact iff_of_true (distinct i j h) (dest i j h)
  · change _ ↔ ((concat b c).point (transverse b c z.1) i).1 <
        ((concat b c).point (transverse b c z.1) j).1
    conv_rhs => rw [← sub_pos,preserve_difference b c _ j i h.symm,sub_pos]
    revert h
    refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;>
      refine Fin.addCases (fun y => ?_) (fun y => ?_) j <;>
      simp only [initial,concat,join,points,Fin.append_left,Fin.append_right,Function.comp_apply,
        offset_left,offset_right,Blocks.slice,Blocks.point,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
    · intro he; rw [west_mono.lt_iff_lt,he,add_lt_add_iff_left]
    · omega
    · omega
    · intro he; rw [east_mono.lt_iff_lt,Nat.add_left_cancel he,add_lt_add_iff_left]
  · exact iff_of_false (distinct j i h).not_gt (dest j i h).not_gt

def pathPoint (t : I) (z : Params b c) (i : Fin (n+m)) : ℝ × ℝ :=
  let a := (initial b c z).1.val i
  let u := (finalSlice b c z).val.1.val i
  (Blocks.mix t a.1 u.1,Blocks.mix t a.2 u.2)

lemma path_horizontal (t : I) (z : Params b c) (i j : Fin (n+m)) :
    (pathPoint b c t z i).1 = (pathPoint b c t z j).1 ↔
      ((finalSlice b c z).val.1.val i).1 = ((finalSlice b c z).val.1.val j).1 := by
  constructor
  · intro h
    exact le_antisymm
      (le_of_not_gt fun lt => (Blocks.mix_lt t ((horizontal b c z j i).mpr lt) lt).ne h.symm)
      (le_of_not_gt fun lt => (Blocks.mix_lt t ((horizontal b c z i j).mpr lt) lt).ne h)
  · intro h
    have eq : ((initial b c z).1.val i).1 = ((initial b c z).1.val j).1 :=
      le_antisymm (le_of_not_gt fun lt => ((horizontal b c z j i).mp lt).ne h.symm)
        (le_of_not_gt fun lt => ((horizontal b c z i j).mp lt).ne h)
    simp only [pathPoint,eq,h]

lemma path_injective (t : I) (z : Params b c) : Function.Injective (pathPoint b c t z) := by
  have ne (i j : Fin (n+m)) (h : i < j) : pathPoint b c t z i ≠ pathPoint b c t z j := by
    intro eq
    have he := (path_horizontal b c t z i j).mp (congrArg Prod.fst eq)
    have hc : (concat b c).col i = (concat b c).col j := by
      rcases ((concat b c).mono h.le).eq_or_lt with hc|hc
      · exact hc
      · exact ((tube_order (finalSlice b c z).property hc).ne he).elim
    have hv : ((initial b c z).1.val i).2 < ((initial b c z).1.val j).2 := by
      clear he eq
      revert h hc
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
        refine Fin.addCases (fun u => ?_) (fun u => ?_) j <;>
        simp only [initial,concat,join,points,Fin.append_left,Fin.append_right,Function.comp_apply,
          Fin.lt_def,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
      · exact fun lt _ => b.point_vertical _ a u lt
      · omega
      · omega
      · exact fun lt _ => c.point_vertical _ a u (Nat.lt_of_add_lt_add_left lt)
    exact (Blocks.mix_lt t hv ((finalSlice b c z).property.1 i j hc h)).ne (congrArg Prod.snd eq)
  intro i j eq
  exact le_antisymm (le_of_not_gt fun h => ne j i h eq.symm)
    (le_of_not_gt fun h => ne i j h eq)

def path (t : I) (z : Params b c) : Input (n+m) :=
  (⟨pathPoint b c t z,path_injective b c t z⟩,Fin.append z.2.1 z.2.2)

lemma path_zero (z : Params b c) : path b c 0 z = initial b c z := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  funext i
  simp [path,pathPoint,Blocks.mix]

lemma path_one (z : Params b c) : path b c 1 z = (finalSlice b c z).val := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  funext i
  simp [path,pathPoint,Blocks.mix]

lemma path_stage (t : I) (z : Params b c) (q : ℕ) :
    proj _ (path b c t z) ∈ stage (n+m) q ↔ proj _ (finalSlice b c z).val ∈ stage (n+m) q := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,fun i j h => ha ((path_horizontal b c t z (a i) (a j)).mpr h)⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,fun i j h => ha ((path_horizontal b c t z (a i) (a j)).mp h)⟩

theorem path_next (t : I) (z : Params b c) :
    proj _ (path b c t z) ∉ stage (n+m) (d+e+1) ↔ z.1 = 0 := by
  rw [path_stage,← (concat b c).normal_zero]
  unfold finalSlice
  rw [Blocks.normal_slice,map_eq_zero_iff _ (normalEquiv b c).injective]

lemma path_face (t : I) (z : Params b c) :
    Face (proj _ (path b c t z)) ↔
      Face (proj n (b.slice z.1.1 z.2.1).val) ∨ Face (proj m (c.slice z.1.2 z.2.2).val) :=
  disk_face (proj n (b.slice z.1.1 z.2.1).val) (proj m (c.slice z.1.2 z.2.2).val)

lemma path_continuous : Continuous (fun p : I × Params b c => path b c p.1 p.2) := by
  apply Continuous.prodMk _ (continuous_snd.comp ((initial_cont b c).comp continuous_snd))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have h₀ : Continuous (fun p : I × Params b c => (initial b c p.2).1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp
      (continuous_fst.comp ((initial_cont b c).comp continuous_snd)))
  have h₁ : Continuous (fun p : I × Params b c => (finalSlice b c p.2).val.1.val i) :=
    ((concat b c).point_cont i).comp ((final_cont b c).comp continuous_snd)
  have w : Continuous (fun p : I × Params b c => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact (((continuous_const.sub w).mul h₀.fst).add (w.mul h₁.fst)).prodMk
    (((continuous_const.sub w).mul h₀.snd).add (w.mul h₁.snd))

/-- The juxtaposed normal disks deform to the standard slice on the
concatenated word. The wall and punctured stratum stay fixed as sets
in the parameter space, by path_face and path_next. -/
def sliceHomotopy : C(I × Params b c,stage (n+m) (d+e)) :=
  ⟨fun p => ⟨proj _ (path b c p.1 p.2),
      (path_stage b c p.1 p.2 _).mpr (tube_stage (finalSlice b c p.2).property)⟩,
    ((open_proj _).continuous.comp (path_continuous b c)).subtype_mk _⟩

end IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers.Juxtaposition

noncomputable section
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering.Integral.Product
open Bar JamesPowerColumns.Cells.Sequence
variable {p N M d e : ℕ} [hp : Fact p.Prime]
set_option maxHeartbeats 800000

/-- The bidegree restriction is essential since charts ignore all values
outside their pure words. -/
def cut (N d : ℕ) (f g : Word → ZMod p) (w : Word) :=
  if (w.take d).sum = N then f (w.take d) * g (w.drop d) else 0

lemma cut_cons (a : ℕ) (f g : Word → ZMod p) (w : Word) :
    cut N (d+1) f g (a::w) =
      if a ≤ N then cut (N-a) d (fun t => f (a::t)) g w else 0 := by
  simp only [cut,List.take_succ_cons,List.drop_succ_cons,List.sum_cons]
  split_ifs <;> first | omega | rfl

lemma differential (N d : ℕ) (f g : Word → ZMod p) (w : Word) (hw : d+1 ≤ w.length) :
    δ (cut N d f g) w =
      cut N (d+1) (δ f) g w + (-1 : ZMod p)^d * cut N d f (δ g) w := by
  induction d generalizing N f w with
  | zero =>
    have hz : cut N 1 (δ f) g w = 0 := by
      cases w <;> simp [cut,δ]
    rw [hz]
    by_cases h : N = 0
    · subst N
      have hh := linear (f []) g (0 : Word → ZMod p) w
      simpa [cut,zero_δ] using! hh
    · have hh : cut N 0 f g = 0 := by funext t; simp [cut,Ne.symm h]
      rw [hh,zero_δ]; simp [cut,Ne.symm h]
  | succ d ih =>
    rcases w with _|⟨a,_|⟨b,t⟩⟩
    · simp at hw
    · simp at hw
    rw [face,cut_cons,cut_cons,cut_cons a f (δ g)]
    have h (u : Word) := cut_cons (N := N) (d := d) a f g u
    by_cases ha : a ≤ N
    · have hh : (fun u => cut N (d+1) f g (a::u)) = cut (N-a) d (fun u => f (a::u)) g :=
        funext fun u => (h u).trans (ite_eq_left ha)
      rw [hh,ih _ _ _ (by simp at hw ⊢; omega),ite_eq_left ha,ite_eq_left ha]
      simp only [cut,List.take_succ_cons,List.drop_succ_cons,List.sum_cons,face,pow_succ]
      split_ifs <;> first | omega | ring
    · have hh : (fun u => cut N (d+1) f g (a::u)) = 0 :=
        funext fun u => (h u).trans (ite_eq_right ha)
      rw [hh,zero_δ,ite_eq_right (by omega : ¬ a+b ≤ N),ite_eq_right ha,ite_eq_right ha]
      simp

lemma parts {w : Word} (h : Pure (N+M) (d+e) w) (hw : (w.take d).sum = N) :
    Pure N d (w.take d) ∧ Pure M e (w.drop d) := by
  obtain ⟨hp',hs,hl⟩ := h
  have sum := List.sum_take_add_sum_drop w d
  refine ⟨⟨fun a ha => hp' a (List.mem_of_mem_take ha),hw,?_⟩,
    ⟨fun a ha => hp' a (List.mem_of_mem_drop ha),by omega,?_⟩⟩
  · rw [List.length_take]; omega
  · rw [List.length_drop]; omega

lemma cut_left_zero {f : Word → ZMod p} (hf : ∀ u, Pure N d u → f u = 0)
    (g : Word → ZMod p) {w : Word} (hw : Pure (N+M) (d+e) w) : cut N d f g w = 0 := by
  rw [cut]; split
  · rename_i h; rw [hf _ (parts hw h).1,zero_mul]
  · rfl

lemma cut_right_zero {g : Word → ZMod p} (hg : ∀ u, Pure M e u → g u = 0)
    (f : Word → ZMod p) {w : Word} (hw : Pure (N+M) (d+e) w) : cut N d f g w = 0 := by
  rw [cut]; split
  · rename_i h; rw [hg _ (parts hw h).2,mul_zero]
  · rfl

def multiply (x : cycles p N d) (y : cycles p M e) : cycles p (N+M) (d+e) :=
  ⟨cut N d x.val y.val,by
    intro w hw
    rw [differential _ _ _ _ _ (by rw [hw.2.2]; omega),
      cut_left_zero x.property _ (show Pure (N+M) (d+1+e) w by rwa [add_right_comm]),
      cut_right_zero y.property _ (show Pure (N+M) (d+(e+1)) w by rwa [← add_assoc])]
    simp⟩

lemma boundary_left (x : cycles p N d) (y : cycles p M e) (hx : Boundary x) :
    Boundary (multiply x y) := by
  obtain ⟨f,hf⟩ := hx
  cases d with
  | zero =>
    refine ⟨0,fun w hw => ?_⟩
    rw [zero_δ]
    apply cut_left_zero _ _ hw
    intro u hu
    rw [hf u hu,List.length_eq_zero_iff.mp hu.2.2]; rfl
  | succ d =>
    refine ⟨cut N d f y.val,fun w hw => ?_⟩
    rw [differential _ _ _ _ _ (by rw [hw.2.2]; omega),
      cut_right_zero y.property _ (show Pure (N+M) (d+(e+1)) w by
        rw [← add_assoc,add_right_comm]; exact hw),mul_zero,add_zero]
    change cut N (d+1) x.val y.val w = _
    rw [cut,cut]; split
    · rename_i h; rw [hf _ (parts hw h).1]
    · rfl

lemma boundary_right (x : cycles p N d) (y : cycles p M e) (hy : Boundary y) :
    Boundary (multiply x y) := by
  obtain ⟨g,hg⟩ := hy
  cases e with
  | zero =>
    refine ⟨0,fun w hw => ?_⟩
    rw [zero_δ]
    apply cut_right_zero _ _ hw
    intro u hu
    rw [hg u hu,List.length_eq_zero_iff.mp hu.2.2]; rfl
  | succ e =>
    let a := (-1 : ZMod p)^d
    refine ⟨fun l => a * cut N d x.val g l - (0 : Word → ZMod p) l,fun w hw => ?_⟩
    rw [linear,zero_δ,sub_zero,differential _ _ _ _ _ (by rw [hw.2.2]; omega),
      cut_left_zero x.property _ (show Pure (N+M) (d+1+e) w by
        rw [add_right_comm,add_assoc]; exact hw),zero_add,← mul_assoc]
    rw [show a * (-1 : ZMod p)^d = 1 by unfold a; rw [← mul_pow,neg_mul_neg,one_mul,one_pow],one_mul]
    change cut N d x.val y.val w = _
    rw [cut,cut]; split
    · rename_i h; rw [hg _ (parts hw h).2]
    · rfl

lemma sub_left (x x' : cycles p N d) (y : cycles p M e) :
    multiply (x-x') y = multiply x y - multiply x' y := by
  apply Subtype.ext
  funext w
  change cut N d (x.val-x'.val) y.val w = cut N d x.val y.val w - cut N d x'.val y.val w
  simp only [cut,Pi.sub_apply]
  split <;> simp [sub_mul]

lemma sub_right (x : cycles p N d) (y y' : cycles p M e) :
    multiply x (y-y') = multiply x y - multiply x y' := by
  apply Subtype.ext
  funext w
  change cut N d x.val (y.val-y'.val) w = cut N d x.val y.val w - cut N d x.val y'.val w
  simp only [cut,Pi.sub_apply]
  split <;> simp [mul_sub]

section
variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
  (A : Chart p N d G) (B : Chart p M e H) (C : Chart p (N+M) (d+e) K)

lemma congruent {x x' : cycles p N d} {y y' : cycles p M e}
    (hx : A.q x = A.q x') (hy : B.q y = B.q y') :
    C.q (multiply x y) = C.q (multiply x' y') := by
  trans C.q (multiply x' y)
  · rw [← sub_eq_zero,← map_sub,← sub_left,C.ker]
    exact boundary_left _ _ ((A.ker _).mp (by rw [map_sub,hx,sub_self]))
  · rw [← sub_eq_zero,← map_sub,← sub_right,C.ker]
    exact boundary_right _ _ ((B.ker _).mp (by rw [map_sub,hy,sub_self]))

def liftProduct (x : G) (y : H) :=
  C.q (multiply (A.onto x).choose (B.onto y).choose)

lemma lift_apply (x : cycles p N d) (y : cycles p M e) :
    liftProduct A B C (A.q x) (B.q y) = C.q (multiply x y) :=
  congruent A B C (A.onto _).choose_spec (B.onto _).choose_spec

lemma lift_sub_left (x x' : G) (y : H) :
    liftProduct A B C (x-x') y = liftProduct A B C x y - liftProduct A B C x' y := by
  obtain ⟨x,rfl⟩ := A.onto x
  obtain ⟨x',rfl⟩ := A.onto x'
  obtain ⟨y,rfl⟩ := B.onto y
  rw [← map_sub,lift_apply,lift_apply,lift_apply,sub_left,map_sub]

lemma lift_sub_right (x : G) (y y' : H) :
    liftProduct A B C x (y-y') = liftProduct A B C x y - liftProduct A B C x y' := by
  obtain ⟨x,rfl⟩ := A.onto x
  obtain ⟨y,rfl⟩ := B.onto y
  obtain ⟨y',rfl⟩ := B.onto y'
  rw [← map_sub,lift_apply,lift_apply,lift_apply,sub_right,map_sub]

def bilinear : G →+ H →+ K where
  toFun x := {
    toFun := liftProduct A B C x
    map_zero' := by simpa using lift_sub_right A B C x 0 0
    map_add' := fun y z => by
      have h := lift_sub_right A B C x (y+z) z
      rw [add_sub_cancel_right] at h
      exact (eq_sub_iff_add_eq.mp h).symm }
  map_zero' := by
    ext y
    simpa using lift_sub_left A B C 0 0 y
  map_add' := by
    intro x z
    ext y
    have h := lift_sub_left A B C (x+z) z y
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm

theorem bilinear_apply (x : cycles p N d) (y : cycles p M e) :
    bilinear A B C (A.q x) (B.q y) = C.q (multiply x y) :=
  lift_apply A B C x y
end

/-- Evaluation of the cup product in a fixed bidegree. -/
lemma multiply_eq {x : cycles p N d} {y : cycles p M e}
    (u v : Word) (hu : Pure N d u) :
    (multiply x y).val (u++v) = x.val u * y.val v := by
  change cut N d x.val y.val (u++v) = _
  simp only [cut,← hu.2.2,List.take_left,List.drop_left,hu.2.1,ite_true]

variable {f : Co}
def reduction (N d : ℕ) (hf : Divisible p f) : cycles p N d :=
  ⟨fun w => (f w : ZMod p),by
    intro w hw
    rw [← reduceAux]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hf _ hw.1)⟩

def singleton (p a : ℕ) [Fact p.Prime] : cycles p (p^(a+1)) 1 :=
  reduction _ _ ((wedge_div (p := p) []).atom a)

def doublet (p a : ℕ) [Fact p.Prime] : cycles p (p^(a+1)) 2 :=
  reduction _ _ ((wedge_div (p := p) []).pair a)

lemma multiply_atom (a : ℕ) (hf : Divisible p f) :
    multiply (singleton p a) (reduction M e hf) =
      reduction _ _ (hf.atom a) := by
  apply Subtype.ext
  funext w
  change cut _ 1 (fun l => (atom p a empty l : ZMod p)) (fun l => (f l : ZMod p)) w =
    (atom p a f w : ZMod p)
  cases w with
  | nil => simp [cut,atom]
  | cons x w =>
    simp only [cut,List.take_succ_cons,List.take_zero,List.sum_singleton,
      List.drop_succ_cons,List.drop_zero,atom]
    split <;> simp [empty]

lemma multiply_pair (a : ℕ) (hf : Divisible p f) :
    multiply (doublet p a) (reduction M e hf) =
      reduction _ _ (hf.pair a) := by
  apply Subtype.ext
  funext w
  change cut _ 2 (fun l => (pair p a empty l : ZMod p)) (fun l => (f l : ZMod p)) w =
    (pair p a f w : ZMod p)
  rcases w with _|⟨x,_|⟨y,w⟩⟩
  · simp [cut,pair]
  · simp [cut,pair]
  simp [cut,pair,empty,divCoeff]
  exact fun h e => (h e).elim

section
variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]

lemma prepend_atom (a : ℕ) (A : Chart p (p^(a+1)) 1 G) (B : Chart p M e H)
    (C : Chart p (p^(a+1)+M) (1+e) K) (hf : Divisible p f) :
    bilinear A B C (A.q (singleton p a)) (B.q (reduction M e hf)) =
      C.q (reduction _ _ (hf.atom a)) := by
  rw [bilinear_apply,multiply_atom]

lemma prepend_pair (a : ℕ) (A : Chart p (p^(a+1)) 2 G) (B : Chart p M e H)
    (C : Chart p (p^(a+1)+M) (2+e) K) (hf : Divisible p f) :
    bilinear A B C (A.q (doublet p a)) (B.q (reduction M e hf)) =
      C.q (reduction _ _ (hf.pair a)) := by
  rw [bilinear_apply,multiply_pair]
end

end IndexGeometry.TOP05.JamesPowerOperations.JamesPowerLowering.Integral.Product

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers.Juxtaposition
open TheoriesSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec HomotopicalAlgebra
open CofibrantObject.HoCat JamesSplittingSpec ModOperationsSpec
open scoped Enriched
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (P : Presentation.{0})

/-- Derived-to-strict comparison without a cofibrancy assumption on the
configuration spaces. -/
def derivedToStrict (A B : Sp.{0}) :
    letI := P.strict
    letI := P.derived
    orthQ.obj A ⊗ orthQ.obj B ⟶ orthQ.obj (A ⊗ B) := by
  let := P.model
  let := P.strict
  let := P.closedCof
  let := P.derived
  let := P.descent
  have iso (Z : Sp.{0}) : IsIso (orthQ.map (pResolutionObj Z)) := by
    apply orthWeak.Q_inverts
    rw [← P.weak_eq]
    exact (weakEquivalence_iff _).mp inferInstance
  let L := CofibrantObject.ι ⋙ orthQ.{0}
  exact (inv (orthQ.map (pResolutionObj A)) ⊗ₘ inv (orthQ.map (pResolutionObj B))) ≫
    Functor.LaxMonoidal.μ L (CofibrantObject.mk (resolutionObj A)) (CofibrantObject.mk (resolutionObj B)) ≫
      orthQ.map (pResolutionObj A ⊗ₘ pResolutionObj B)

def suspensionComparison (X : Spaces.Objects.{0}) :
    underlying P (Sequential.suspensionSpectrumOf X) ≅ orthQ.obj (Enriched.F X 0) := by
  let R := Sequential.suspensionSpectrumOf X
  let T := restrict (Enriched.F X 0)
  let f := (Equiv.ofBijective _ (Enriched.seqZero X T)).symm (Enriched.generator X 0)
  let g := (Equiv.ofBijective _ (Enriched.restrictedFree X R)).symm (BasedMap.id _)
  have hf : f.hom.level 0 = Enriched.generator X 0 :=
    (Equiv.ofBijective _ (Enriched.seqZero X T)).apply_symm_apply _
  have hg : (g.hom.level 0).comp (Enriched.generator X 0) = BasedMap.id _ :=
    (Equiv.ofBijective _ (Enriched.restrictedFree X R)).apply_symm_apply _
  let t : R ≅ T :=
    ⟨f,g,(Enriched.seqZero X R).injective ((congrArg (g.hom.level 0).comp hf).trans hg),
      (Enriched.restrictedFree X T).injective ((congrArg (f.hom.level 0).comp hg).trans hf)⟩
  exact (EMAssembly.image P).mapIso t ≪≫ (EMAssembly.represents P).app _

abbrev object (n : ℕ) : Spaces.Objects.{0} := ⟨power n 1,powerCG n⟩
abbrev spectrum (n : ℕ) := underlying P (Sequential.suspensionSpectrumOf (object n))

def stableProduct (n m : ℕ) :
    letI := P.derived
    spectrum P n ⊗ spectrum P m ⟶ spectrum P (n+m) := by
  let := P.strict
  let := P.derived
  let A := Enriched.F (object n) 0
  let B := Enriched.F (object m) 0
  let f : Convolution.spaceSmash (object n) (object m) ⟶ object (n+m) :=
    multiply (powerCG n) (powerCG m)
  exact ((suspensionComparison P (object n)).hom ⊗ₘ (suspensionComparison P (object m)).hom) ≫
    derivedToStrict P A B ≫ orthQ.map ((Convolution.freeIso (P.d A B)).hom ≫
      (Enriched.freeFunctor 0).map f) ≫ (suspensionComparison P (object (n+m))).inv


theorem compare_on_cofibrant {A B : Sp.{0}} :
    letI := P.model
    letI := P.strict
    letI := P.closedCof
    letI := P.derived
    letI := P.descent
    ∀ (Q R : CofibrantObject Sp.{0}) (f : Q.obj ⟶ A) (g : R.obj ⟶ B),
      (orthQ.map f ⊗ₘ orthQ.map g) ≫ derivedToStrict P A B =
        Functor.LaxMonoidal.μ (CofibrantObject.ι ⋙ orthQ) Q R ≫ orthQ.map (f ⊗ₘ g) := by
  let := P.model
  let := P.strict
  let := P.closedCof
  let := P.derived
  let := P.descent
  intro Q R f g
  have lift {X : Sp.{0}} (Z : CofibrantObject Sp.{0}) (v : Z.obj ⟶ X) :
      ∃ a : Z.obj ⟶ resolutionObj X, a ≫ pResolutionObj X = v := by
    have sq : CommSq (Limits.initial.to _) (Limits.initial.to Z.obj) (pResolutionObj X) v :=
      ⟨by simp⟩
    exact ⟨sq.lift,sq.fac_right⟩
  obtain ⟨a,ha⟩ := lift Q f
  obtain ⟨b,hb⟩ := lift R g
  have iso (Z : Sp.{0}) : IsIso (orthQ.map (pResolutionObj Z)) := by
    apply orthWeak.Q_inverts
    rw [← P.weak_eq]
    exact (weakEquivalence_iff _).mp inferInstance
  let L := CofibrantObject.ι ⋙ orthQ.{0}
  have h : (orthQ.map a ⊗ₘ orthQ.map b) ≫ Functor.LaxMonoidal.μ L
      (CofibrantObject.mk (resolutionObj A)) (CofibrantObject.mk (resolutionObj B)) =
      Functor.LaxMonoidal.μ L Q R ≫ orthQ.map (a ⊗ₘ b) :=
    Functor.LaxMonoidal.μ_natural L (show Q ⟶ CofibrantObject.mk (resolutionObj A) from ⟨a⟩)
      (show R ⟶ CofibrantObject.mk (resolutionObj B) from ⟨b⟩)
  rw [← ha,← hb,derivedToStrict,← Category.assoc,tensorHom_comp_tensorHom,
    Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc (orthQ.map b),
    IsIso.hom_inv_id,IsIso.hom_inv_id,Category.comp_id,Category.comp_id,
    ← Category.assoc,h,Category.assoc,← Functor.map_comp,tensorHom_comp_tensorHom]

theorem compare_natural {A B A' B' : Sp.{0}} (f : A ⟶ A') (g : B ⟶ B') :
    letI := P.strict
    letI := P.derived
    (orthQ.map f ⊗ₘ orthQ.map g) ≫ derivedToStrict P A' B' =
      derivedToStrict P A B ≫ orthQ.map (f ⊗ₘ g) := by
  let := P.model
  let := P.strict
  let := P.closedCof
  let := P.derived
  let := P.descent
  have iso (Z : Sp.{0}) : IsIso (orthQ.map (pResolutionObj Z)) := by
    apply orthWeak.Q_inverts
    rw [← P.weak_eq]
    exact (weakEquivalence_iff _).mp inferInstance
  let Q := CofibrantObject.mk (resolutionObj A)
  let R := CofibrantObject.mk (resolutionObj B)
  apply (cancel_epi (orthQ.map (pResolutionObj A) ⊗ₘ orthQ.map (pResolutionObj B))).mp
  rw [← Category.assoc,tensorHom_comp_tensorHom,← Functor.map_comp,← Functor.map_comp,
    compare_on_cofibrant P Q R,← Category.assoc,compare_on_cofibrant P Q R,
    Category.assoc,← Functor.map_comp,tensorHom_comp_tensorHom]

theorem coefficient_comparison (p : ℕ)
    (h : IsSpectrum (LinearizeSpec.HB (field.{0} p))) :
    letI := P.strict
    letI := P.derived
    letI := P.braiding
    let H := EMSpec.HSp h
    let E := underlying P (restrict H)
    ∀ [M : MonObj E], derivedProduct P p h M →
    ∃ (e : orthQ.obj H ≅ E) (μ : H ⊗ H ⟶ H) (b : Pairing H H H),
      EMSpec.represents h h (· * ·) b ∧
      (∀ i j x y, (show Map _ _ from μ).level _ ((P.d H H).p i j x y) = b.pair i j x y) ∧
      (e.hom ⊗ₘ e.hom) ≫ M.mul = derivedToStrict P H H ≫ orthQ.map μ ≫ e.hom := by
  let := P.model
  let := P.strict
  let := P.closedCof
  let := P.derived
  let := P.braiding
  let := P.descent
  intro H E M hM
  obtain ⟨z,Q,q,w,μ,b,hb,hμ,eq⟩ := hM
  let e := (P.comparison.counitIso.app (orthQ.obj H)).symm ≪≫
    P.comparison.functor.mapIso (z.app H)
  refine ⟨e,μ,b,hb,hμ,?_⟩
  have iso := orthWeak.Q_inverts q w
  apply (cancel_epi (orthQ.map q ⊗ₘ orthQ.map q)).mp
  rw [← Category.assoc,tensorHom_comp_tensorHom,← Category.assoc (orthQ.map q ⊗ₘ _),
    compare_on_cofibrant P Q Q,Category.assoc,← Category.assoc (orthQ.map _),
    ← Functor.map_comp]
  exact eq

section
variable {D : Type 1} [Category.{1} D] [MonoidalCategory D] [SymmetricCategory D]
  [Preadditive D] [∀ Y : D, (tensorLeft Y).Additive] [∀ Y : D, (tensorRight Y).Additive]
  {U V W X Y Z : D} (E : D) [MonObj E]

def pairHomology (a : W ⟶ U ⊗ V) (f : X ⊗ Y ⟶ Z) :
    (U ⟶ E ⊗ X) →+ (V ⟶ E ⊗ Y) →+ (W ⟶ E ⊗ Z) := by
  let r := homCross E X Y ≫ E ◁ f
  let L (x : U ⟶ E ⊗ X) : (V ⟶ E ⊗ Y) →+ (W ⟶ E ⊗ Z) := {
    toFun y := a ≫ (tensorRight V).map x ≫ (tensorLeft (E ⊗ X)).map y ≫ r
    map_zero' := by rw [Functor.map_zero]; simp
    map_add' := by intros; rw [Functor.map_add]; simp [Preadditive.add_comp,Preadditive.comp_add] }
  exact {
    toFun := L
    map_zero' := by ext y; simp only [L,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Functor.map_zero,Limits.zero_comp,Limits.comp_zero]; rfl
    map_add' := by intros; ext y; simp only [L,AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddMonoidHom.add_apply,Functor.map_add,Preadditive.add_comp,Preadditive.comp_add] }

lemma pairHomology_apply (a : W ⟶ U ⊗ V) (f : X ⊗ Y ⟶ Z)
    (x : U ⟶ E ⊗ X) (y : V ⟶ E ⊗ Y) :
    pairHomology E a f x y = a ≫ (x ⊗ₘ y) ≫ homCross E X Y ≫ E ◁ f := by
  rw [MonoidalCategory.tensorHom_def,Category.assoc _ _ (homCross E X Y ≫ E ◁ f)]
  rfl
end

open CategoryTheory.Limits JamesPowerLowering.Integral

/-- Homology product on the unshifted finite summands. -/
def finiteProduct [Preadditive Ho.{0}] (E : Ho.{0}) (S : ℤ → Ho.{0})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))
    (n m : ℕ) (r s : ℤ) :
    letI := P.derived
    ∀ [MonObj E], (S r ⟶ E ⊗ spectrum P n) →+ (S s ⟶ E ⊗ spectrum P m) →+
      (S (r+s) ⟶ E ⊗ spectrum P (n+m)) := by
  let := P.derived
  let := P.braiding
  intro _
  let left := (shifts P S π nat).2
  let := RightBasis.coproducts.{0}
  let : HasCoproducts.{0} Ho.{0} := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence P.comparison.inverse
  let adj := RightBasis.leftAdjoints P
  let right (Y : Ho.{0}) := RightBasis.additiveTensor (tensorRight Y)
  exact pairHomology E ((shifts P S π nat).1 r s).some.inv (stableProduct P n m)

end IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers.Juxtaposition
open CategoryTheory MonoidalCategory

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers
open JamesPowerLowering JamesPowerLowering.Integral MilnorSpec Lowering
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open TriangleSpec JamesPowerOperationsSpec TheoriesSpec ModOperationsSpec JamesFilteredPowersSpec
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
theorem below_first_higher {p i : ℕ} [Fact p.Prime]
    (P : Presentation.{0}) [Preadditive Ho.{0}]
    (R : ConvenientSpectrum.{0}) (S : ℤ → Ho.{0})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))
    (hi : 0 < i) (h : IsCGWH (JamesSplittingSpec.power (p*i) 1)) :
    letI := P.derived
    letI := P.braiding
    let E := underlying P R
    ∀ [MonObj E], Duality E S (field.{0} p) →
    let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
    let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
        ∃ v : ∀ k, Index p k → (S (k : ℕ) ⟶ E ⊗ X),
          (∀ l z, ∃ n : ℕ, z = n • v 0 l) ∧
          ∀ k, 0 < k → k ≤ i → k < (if p = 2 then 2 else dropSize p) → ∀ l : Index p k,
          let r := l.val.1.length
          if 0 < r ∧ ¬(p = 2 ∧ r = 1) then
            ∃ d < k, ∃ (T : Ho.{0}) (_ : (tensorLeft T).Additive)
              (a : S d ⟶ T ⊗ S k) (b : T ⊗ E ⟶ E) (w : Index p k → Vec p d),
              ∀ j : Index p k, j.val.1.length ≤ r →
                Pattern r j (w j) ∧
                act (S := S) X a b (v k j) = ∑ z ∈ (w j).support, (w j z).val • v d z
          else
            ∃ w : Index p k → Vec p (k-1),
              (∀ j : Index p k, j.val.1.length ≤ r → Pattern r j (w j)) ∧
              Adjacent p i k P E X S (J := {j : Index p k // j.val.1.length ≤ r})
                (fun j => v k j.val)
                (fun j => ∑ z ∈ (w j.val).support, (w j.val z).val • v (k-1) z) := by
  let := P.derived
  let := P.braiding
  intro E M dual W X
  obtain ⟨v,gen,adj⟩ := adjacent_family P R S π nat hi h dual
  refine ⟨v,gen,fun k hk hki hsmall l => ?_⟩
  let r := l.val.1.length
  have short : ¬(0 < r ∧ ¬(p = 2 ∧ r = 1)) := by
    rintro ⟨hr,hn⟩
    have hbound : r * dropSize p ≤ k := by
      obtain ⟨b,t,e,_⟩ := decompose l.val.1 l.property.1 l.property.2.1
      have hd := lowered_degree (p := p) b t
      dsimp only at hd
      rw [← e] at hd
      have he := l.property.2.2.2.2
      unfold r
      omega
    split at hsmall
    · rename_i h₂
      have : dropSize p = 1 := by simp [dropSize,h₂]
      rw [this,mul_one] at hbound
      exact hn ⟨h₂,by omega⟩
    · have hle := Nat.mul_le_mul_right (dropSize p) (show 1 ≤ r from hr)
      rw [one_mul] at hle
      omega
  dsimp only
  rw [ite_eq_right short]
  exact adj k hk hki r short

end IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers

noncomputable section
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers.Juxtaposition
open JamesPowerColumns JamesPowerColumns.Cells.Sequence.Degrees
open Charts Orientation
set_option maxHeartbeats 1400000
variable {n m d e : ℕ}

def appendPlane (n m : ℕ) : (Plane n × Plane m) ≃ₗ[ℝ] Plane (n+m) where
  toFun z := Fin.append z.1 z.2
  invFun z := (fun i => z (Fin.castAdd m i),fun j => z (Fin.natAdd n j))
  left_inv z := by simp
  right_inv z := by
    funext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  map_add' x y := by
    funext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  map_smul' t x := by
    funext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i

def appendWhole (n m : ℕ) : (Whole n × Whole m) ≃ₗ[ℝ] Whole (n+m) :=
  (LinearEquiv.prodProdProdComm ℝ _ _ _ _).trans
    ((appendPlane n m).prodCongr (appendPlane n m))

variable (b : Blocks n d) (c : Blocks m e)

def appendVectors : (vectors b × vectors c) ≃ₗ[ℝ] vectors (concat b c) :=
  (LinearEquiv.prodProdProdComm ℝ _ _ _ _).trans
    ((normalEquiv b c).prodCongr (appendPlane n m))

variable (B : Bases n d) (C : Bases m e) (A : Bases (n+m) (d+e))

def appendSpace : (Space n d × Space m e) ≃ₗ[ℝ] Space (n+m) (d+e) :=
  (((B b).symm.prodCongr (C c).symm).trans (appendVectors b c)).trans (A (concat b c))

abbrev Source (n m d e : ℕ) := (Plane d × Plane e) × (Space n d × Space m e)

def combine : Source n m d e ≃ₗ[ℝ] Whole (n+m) :=
  ((LinearEquiv.prodProdProdComm ℝ _ _ _ _).trans
    ((bundle b (B b)).prodCongr (bundle c (C c)))).trans (appendWhole n m)

def viaAmbient : Source n m d e ≃ₗ[ℝ] Total (n+m) (d+e) :=
  (combine b c B C).trans (bundle (concat b c) (A (concat b c))).symm

lemma combine_fst (x : Plane d × Plane e) (v : vectors b × vectors c) (i : Fin (n+m)) :
    (combine b c B C (x,B b v.1,C c v.2)).1 i =
      appendPlane d e x ((concat b c).col i) + offsetSum b c i (v.1.1,v.2.1) := by
  unfold combine bundle
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodProdProdComm_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.symm_apply_apply]
  change Fin.append (fun j => x.1 (b.col j) + b.offset v.1.1 j)
    (fun j => x.2 (c.col j) + c.offset v.2.1 j) i = _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [appendPlane,concat]

lemma ambient_snd (z : Source n m d e) :
    (viaAmbient b c B C A z).2 = appendSpace b c B C A z.2 := by
  obtain ⟨x,y,w⟩ := z
  obtain ⟨v,rfl⟩ := (B b).surjective y
  obtain ⟨u,rfl⟩ := (C c).surjective w
  unfold viaAmbient appendSpace bundle
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,
    LinearEquiv.prodCongr_apply,LinearEquiv.symm_apply_apply]
  apply congrArg (A (concat b c))
  apply Prod.ext
  · funext i
    let j := (concat b c).anchor ((concat b c).col i)
    change (combine b c B C (x,B b v,C c u)).1 i -
      (combine b c B C (x,B b v,C c u)).1 j = offsetSum b c i (v.1,u.1) - offsetSum b c j (v.1,u.1)
    rw [combine_fst b c B C x (v,u),combine_fst b c B C x (v,u)]
    simp [j]
  · unfold combine bundle
    simp only [LinearEquiv.trans_apply,LinearEquiv.prodProdProdComm_apply,
      LinearEquiv.prodCongr_apply,LinearEquiv.symm_apply_apply]
    rfl

lemma ambient_fst (x : Plane d × Plane e) :
    (viaAmbient b c B C A (x,0)).1 = appendPlane d e x := by
  funext j
  change (combine b c B C (x,(0,0))).1 ((concat b c).anchor j) = _
  rw [← map_zero (B b),← map_zero (C c),combine_fst b c B C x (0,0)]
  simp

  exact map_zero _

def direct : Source n m d e ≃ₗ[ℝ] Total (n+m) (d+e) :=
  (appendPlane d e).prodCongr (appendSpace b c B C A)

lemma ambient_direct : ratio (viaAmbient b c B C A) (direct b c B C A) = 1 := by
  let g := direct b c B C A
  unfold ratio
  rw [dswap, triangular _ (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) _ _, drefl,drefl,one_mul]
  · intro x
    change (viaAmbient b c B C A ((appendPlane d e).symm x,
      (appendSpace b c B C A).symm 0)).1 = x
    rw [map_zero,ambient_fst,LinearEquiv.apply_symm_apply]
  · intro z
    change (viaAmbient b c B C A (g.symm z)).2 = z.2
    rw [ambient_snd]
    exact (appendSpace b c B C A).apply_symm_apply _

def normalized {n d : ℕ} (B : Bases n d) :=
  ∀ b, ratio (bundle b (B b)) (reference n d (by simpa using Fintype.card_le_of_surjective _ b.onto)) = 1

lemma canonical_normalized (hn : 0 < n) :
    normalized (d := d) (fun b => (bases_exist hn b).choose) :=
  fun b => (bases_exist hn b).choose_spec

lemma ratio_bundle (h : normalized B) (b' : Blocks n d) :
    ratio (bundle b (B b)) (bundle b' (B b')) = 1 := by
  have q := h b
  rw [ratio_chain _ (bundle b' (B b')), h b',one_mul] at q
  exact q

lemma ratio_combine (h : normalized B) (k : normalized C)
    (b' : Blocks n d) (c' : Blocks m e) :
    ratio (combine b c B C) (combine b' c' B C) = 1 := by
  unfold combine
  rw [ratio_comp,ratio_self,mul_one,ratio_comp,ratio_self,one_mul]
  change delta (((bundle b (B b)).trans (bundle b' (B b')).symm).prodCongr
    ((bundle c (C c)).trans (bundle c' (C c')).symm)) = _
  rw [dprod]
  exact (congrArg₂ (· * ·) (ratio_bundle b B h b') (ratio_bundle c C k c')).trans (one_mul _)

lemma ratio_via (h : normalized B) (k : normalized C) (l : normalized A)
    (b' : Blocks n d) (c' : Blocks m e) :
    ratio (viaAmbient b c B C A) (viaAmbient b' c' B C A) = 1 := by
  have q := ratio_comp (viaAmbient b c B C A) (viaAmbient b' c' B C A)
    (bundle (concat b c) (A (concat b c))) (bundle (concat b' c') (A (concat b' c')))
  rw [ratio_bundle _ A l,mul_one] at q
  rw [← q]
  unfold viaAmbient
  have cancel (b : Blocks n d) (c : Blocks m e) :
      ((combine b c B C).trans (bundle (concat b c) (A (concat b c))).symm).trans
        (bundle (concat b c) (A (concat b c))) = combine b c B C := by
    ext x <;> simp
  rw [cancel,cancel,ratio_combine b c B C h k]

theorem uniform_orientation (h : normalized B) (k : normalized C) (l : normalized A)
    (b' : Blocks n d) (c' : Blocks m e) :
    ratio (appendSpace b c B C A) (appendSpace b' c' B C A) = 1 := by
  have q := ambient_direct b c B C A
  rw [ratio_chain _ (viaAmbient b' c' B C A),ratio_via b c B C A h k l,mul_one,
    ratio_chain _ (direct b' c' B C A),ambient_direct,mul_one] at q
  change delta (((appendPlane d e).trans (appendPlane d e).symm).prodCongr
    ((appendSpace b' c' B C A).trans (appendSpace b c B C A).symm)) = 1 at q
  rw [dprod,LinearEquiv.self_trans_symm,drefl,one_mul] at q
  exact dinv _ q

open JointGeometry.Spectra.Specs Cells Topology TopologicalSpace
open scoped OnePoint unitInterval
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F]
    [LocallyCompactSpace E] [LocallyCompactSpace F]
    {X Y : BasedSpace.{0}} (a : X ≃ₜ OnePoint E) (b : Y ≃ₜ OnePoint F)
    (ha : a X.point = ∞) (hb : b Y.point = ∞)

def interiorPair (E F : Type) := Set.range (fun z : E × F => (OnePoint.some z.1, OnePoint.some z.2))

omit [T2Space E] [T2Space F] [LocallyCompactSpace E] [LocallyCompactSpace F] in
lemma pair_open : IsOpenEmbedding (fun z : E × F => (OnePoint.some z.1, OnePoint.some z.2)) :=
  OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe

def pairRead (z : X × Y) : OnePoint (E × F) :=
  (pair_open (E := E) (F := F)).isEmbedding.toHomeomorph.symm.onePointCongr
    (collapseOutside (interiorPair E F) (a z.1,b z.2))

omit [T2Space E] [T2Space F] [LocallyCompactSpace E] [LocallyCompactSpace F] in
lemma pairRead_finite (x : E) (y : F) :
    pairRead a b (a.symm x,b.symm y) = OnePoint.some (x,y) := by
  unfold pairRead
  simp only [Homeomorph.apply_symm_apply]
  rw [inside_eq _ _ (show (OnePoint.some x,OnePoint.some y) ∈ interiorPair E F from ⟨(x,y),rfl⟩)]
  exact congrArg OnePoint.some (pair_open.isEmbedding.toHomeomorph.symm_apply_apply (x,y))

include ha hb in
omit [T2Space E] [T2Space F] [LocallyCompactSpace E] [LocallyCompactSpace F] in
lemma pairRead_base (z : X × Y) (h : z.1 = X.point ∨ z.2 = Y.point) :
    pairRead a b z = ∞ := by
  unfold pairRead
  rw [outside_eq]
  · rfl
  rintro ⟨⟨x,y⟩,he⟩
  rcases h with h|h
  · exact OnePoint.coe_ne_infty x ((congrArg Prod.fst he).trans ((congrArg a h).trans ha))
  · exact OnePoint.coe_ne_infty y ((congrArg Prod.snd he).trans ((congrArg b h).trans hb))

def pairQuot (X Y : BasedSpace.{0}) (z : X × Y) : smash X Y := Quot.mk _ z

def readSmash : BasedMap (smash X Y) (compactified (E × F)) := by
  have h : Continuous (pairRead a b) :=
    (Homeomorph.continuous _).comp ((outside_cont _ pair_open.isOpen_range).comp
      (a.continuous.prodMap b.continuous))
  refine ⟨⟨Quot.lift (pairRead a b) ?_,@continuous_quot_lift _ _ (compactlyGenerated.{0} _)
    _ _ _ _ (continuous_from_compactlyGenerated _ (fun _ f => h.comp f.continuous))⟩,?_⟩
  · intro x y h
    exact (pairRead_base a b ha hb x h.1).trans (pairRead_base a b ha hb y h.2).symm
  · exact pairRead_base a b ha hb _ (.inl rfl)

include ha hb
omit [T2Space E] [T2Space F] [LocallyCompactSpace E] [LocallyCompactSpace F] in
lemma smash_cases (z : smash X Y) :
    z = (smash X Y).point ∨ ∃ x : E, ∃ y : F, z = pairQuot X Y (a.symm x,b.symm y) := by
  induction z using Quot.ind with
  | _ p =>
    by_cases h : p.1 = X.point ∨ p.2 = Y.point
    · exact .inl (Quot.sound ⟨h,.inl rfl⟩)
    obtain ⟨x,hx⟩ := OnePoint.ne_infty_iff_exists.mp
      (show a p.1 ≠ ∞ from fun e => h (.inl (a.injective (e.trans ha.symm))))
    obtain ⟨y,hy⟩ := OnePoint.ne_infty_iff_exists.mp
      (show b p.2 ≠ ∞ from fun e => h (.inr (b.injective (e.trans hb.symm))))
    exact .inr ⟨x,y,by rw [hx,hy,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]; rfl⟩

lemma finiteSmash (x : E) (y : F) :
    readSmash a b ha hb (pairQuot X Y (a.symm x,b.symm y)) = OnePoint.some (x,y) :=
  pairRead_finite a b x y

lemma readSmash_bijective : Function.Bijective (readSmash a b ha hb) := by
  have base : readSmash a b ha hb (smash X Y).point = ∞ := (readSmash a b ha hb).point_eq
  constructor
  · intro z w eq
    rcases smash_cases a b ha hb z with rfl|⟨x,y,rfl⟩ <;>
      rcases smash_cases a b ha hb w with rfl|⟨u,v,rfl⟩
    · rfl
    · rw [base,finiteSmash] at eq
      exact (OnePoint.coe_ne_infty _ eq.symm).elim
    · rw [base,finiteSmash] at eq
      exact (OnePoint.coe_ne_infty _ eq).elim
    · rw [finiteSmash,finiteSmash] at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (OnePoint.coe_injective eq)
      rfl
  · intro z
    cases z using OnePoint.rec with
    | infty => exact ⟨_,base⟩
    | coe x => exact ⟨_,finiteSmash a b ha hb x.1 x.2⟩

def smashCoordinates : smash X Y ≃ₜ OnePoint (E × F) := by
  let : T2Space X := a.symm.t2Space
  let : T2Space Y := b.symm.t2Space
  let : CompactSpace X := a.symm.compactSpace
  let : CompactSpace Y := b.symm.compactSpace
  let : CompactSpace (smash X Y) := by
    have h : Continuous (pairQuot X Y) := by
      rw [eq_compactlyGenerated.{0} (X := X × Y)]
      exact @continuous_quot_mk _ (compactlyGenerated.{0} _) _
    exact Function.Surjective.compactSpace h (by intro z; induction z using Quot.ind; exact ⟨_,rfl⟩)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (readSmash_bijective a b ha hb)) (readSmash a b ha hb).hom.continuous

lemma smashCoordinates_base : smashCoordinates a b ha hb (smash X Y).point = ∞ :=
  (readSmash a b ha hb).point_eq

lemma smashCoordinates_finite (x : E) (y : F) :
    smashCoordinates a b ha hb (pairQuot X Y (a.symm x,b.symm y)) = OnePoint.some (x,y) :=
  finiteSmash a b ha hb x y
end

open CategoryTheory
local instance (n d : ℕ) : Finite (WordsAt n d) := finite_words n d

abbrev sourceSphere (n m d e : ℕ) := Convolution.spaceSmash (S n d) (S m e)

def inputChart (n m d e : ℕ) :
    (sourceSphere n m d e).val ≃ₜ OnePoint (Space n d × Space m e) :=
  smashCoordinates (X := (S n d).val) (Y := (S m e).val)
    (displayCells n d).single (displayCells m e).single
      (displayCells n d).single_pt (displayCells m e).single_pt

lemma inputChart_base : inputChart n m d e (sourceSphere n m d e).val.point = ∞ :=
  smashCoordinates_base (X := (S n d).val) (Y := (S m e).val)
    (displayCells n d).single (displayCells m e).single
      (displayCells n d).single_pt (displayCells m e).single_pt

def sphereHomeo : (sourceSphere n m d e).val ≃ₜ (S (n+m) (d+e)).val :=
  ((inputChart n m d e).trans
    (appendSpace b c B C A).toContinuousLinearEquiv.toHomeomorph.onePointCongr).trans
      (displayCells (n+m) (d+e)).single.symm

lemma sphereHomeo_base : sphereHomeo b c B C A (sourceSphere n m d e).val.point =
    (S (n+m) (d+e)).val.point := by
  unfold sphereHomeo
  erw [Homeomorph.trans_apply,Homeomorph.trans_apply,inputChart_base]
  exact (displayCells (n+m) (d+e)).single.symm_apply_eq.mpr
    (displayCells (n+m) (d+e)).single_pt.symm

def sphereMap : BasedMap (sourceSphere n m d e).val (S (n+m) (d+e)).val :=
  ⟨⟨sphereHomeo b c B C A,(sphereHomeo b c B C A).continuous⟩,sphereHomeo_base b c B C A⟩

def sphereIso : Additivity.Obj (sourceSphere n m d e) ≅ Additivity.Obj (S (n+m) (d+e)) :=
  transportW (sourceSphere n m d e).property (S (n+m) (d+e)).property
    (sphereHomeo b c B C A) (sphereHomeo_base b c B C A)

lemma sphereIso_hom : (sphereIso b c B C A).hom =
    Additivity.lift (X := sourceSphere n m d e) (Y := S (n+m) (d+e)) (sphereMap b c B C A) :=
  rfl

lemma sphereMap_finite (x : vectors b) (y : vectors c) :
    sphereMap b c B C A (pairQuot (S n d).val (S m e).val
      (Collapse.coords (frame B) b x, Collapse.coords (frame C) c y)) =
      Collapse.coords (frame A) (concat b c) (appendVectors b c (x,y)) := by
  have h := smashCoordinates_finite (X := (S n d).val) (Y := (S m e).val)
    (displayCells n d).single (displayCells m e).single
      (displayCells n d).single_pt (displayCells m e).single_pt (B b x) (C c y)
  refine (congrArg (fun z => (displayCells (n+m) (d+e)).single.symm
    ((appendSpace b c B C A).toContinuousLinearEquiv.toHomeomorph.onePointCongr z)) h).trans ?_
  change (displayCells (n+m) (d+e)).single.symm
    (OnePoint.some (appendSpace b c B C A (B b x,C c y))) = _
  simp only [appendSpace,LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply,
    LinearEquiv.symm_apply_apply]
  rfl

open Matrix Matrix.SpecialLinearGroup

/-- With incidence-normalized bases the sphere factor of juxtaposition is
independent of both block decompositions in fixed weights and lengths. -/
theorem sphereIso_eq (hn : 0 < n) (hm : 0 < m)
    (h : normalized B) (k : normalized C) (l : normalized A)
    (b' : Blocks n d) (c' : Blocks m e) :
    sphereIso b c B C A = sphereIso b' c' B C A := by
  apply Iso.ext
  rw [sphereIso_hom,sphereIso_hom]
  let r := 2*(n+m)-(d+e)
  have hd : d ≤ n := by simpa using Fintype.card_le_of_surjective _ b.onto
  have he : e ≤ m := by simpa using Fintype.card_le_of_surjective _ c.onto
  let : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by unfold r; omega)
  let u := appendSpace b c B C A
  let v := appendSpace b' c' B C A
  have det : Orientation.delta (v.symm.trans u) = 1 := by
    rw [dswap]
    exact uniform_orientation b c B C A h k l b' c'
  let M : SpecialLinearGroup (Fin r) ℝ :=
    ⟨LinearMap.toMatrix' (v.symm.trans u).toLinearMap,(LinearMap.det_toMatrix' _).trans det⟩
  obtain ⟨p⟩ := joined_sl M
  let L := v.toContinuousLinearEquiv.toHomeomorph
  let D := fun t : I => (SpecialLinearGroup.toLin' (p t)).toContinuousLinearEquiv.toHomeomorph
  let g := fun t => L.trans (D t)
  refine Collapse.joint_eval (X := sourceSphere n m d e) (Y := S (n+m) (d+e))
    (inputChart n m d e) (displayCells (n+m) (d+e)).single.symm inputChart_base
    ((displayCells (n+m) (d+e)).single.symm_apply_eq.mpr (displayCells (n+m) (d+e)).single_pt.symm)
    g ?_ ?_ _ _ ?_ ?_
  · have hp : Continuous (fun z : I × (Space n d × Space m e) => (p z.1).val) :=
      (p.continuous.comp continuous_fst).subtype_val
    exact hp.matrix_mulVec (L.continuous.comp continuous_snd)
  · have hp : Continuous (fun z : I × Plane r => ((p z.1)⁻¹).val) :=
      (p.continuous.comp continuous_fst).inv.subtype_val
    have q (t : I) (x : Plane r) : (D t).symm x = ((p t)⁻¹).val *ᵥ x := by
      change (SpecialLinearGroup.toLin' (p t))⁻¹ x = SpecialLinearGroup.toLin' ((p t)⁻¹) x
      rw [map_inv]
    change Continuous (fun z : I × Plane r => L.symm ((D z.1).symm z.2))
    simp_rw [q]
    exact L.symm.continuous.comp (hp.matrix_mulVec continuous_snd)
  · intro x
    have hg : g 0 = L := by
      ext1 y
      change SpecialLinearGroup.toLin' (p 0) (v y) = v y
      rw [p.source,map_one]; rfl
    rw [hg]; rfl
  · intro x
    have hg : g 1 = u.toContinuousLinearEquiv.toHomeomorph := by
      ext1 y
      change SpecialLinearGroup.toLin' (p 1) (v y) = u y
      rw [p.target,SpecialLinearGroup.toLin'_apply]
      change Matrix.toLin' (LinearMap.toMatrix' (v.symm.trans u).toLinearMap) (v y) = _
      rw [Matrix.toLin'_toMatrix']
      exact congrArg u (v.symm_apply_apply _)
    rw [hg]; rfl

end IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers.Juxtaposition

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers.Juxtaposition
open TheoriesSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec HomotopicalAlgebra
open CofibrantObject.HoCat JamesSplittingSpec ModOperationsSpec _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube
open scoped Enriched
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem powers : JamesFiniteProductsSpec.Powers :=
  ⟨powerCG, fun n => Enriched.freeSpec (object n) 0⟩

theorem horizontal_product (n t : ℕ) :
    JamesFiniteProductsSpec.Horizontal (product (n := n) (m := t)) := by
  refine ⟨fun _ => product_base (.inr rfl),fun _ => product_base (.inl rfl),?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := (Cube.quotient parameter.some n).surjective x
  obtain ⟨b,rfl⟩ := (Cube.quotient parameter.some t).surjective y
  refine ⟨cover parameter.some _ (join a b),rfl,?_,multiply_chart a b⟩
  funext j
  change labels parameter.some (Fin.append a.2 b.2) j =
    Fin.append (labels parameter.some a.2) (labels parameter.some b.2) j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp [labels]

variable (P : Presentation.{0})

def strictJuxtaposition (n t : ℕ) :
    letI := P.strict
    powers.F n ⊗ powers.F t ⟶ powers.F (n+t) := by
  let := P.strict
  let f : Convolution.spaceSmash (object n) (object t) ⟶ object (n+t) :=
    multiply (powerCG n) (powerCG t)
  exact (Convolution.freeIso (P.d (Enriched.F (object n) 0) (Enriched.F (object t) 0))).hom ≫
    (Enriched.freeFunctor 0).map f

theorem strict_generator (n t : ℕ) :
    letI := P.strict
    ∀ (x : power n 1) (y : power t 1),
      (show Map _ _ from strictJuxtaposition P n t).level 0
        ((P.d (powers.F n) (powers.F t)).p 0 0
          (EnrichedSpec.gen 0 (object n) x) (EnrichedSpec.gen 0 (object t) y)) =
        EnrichedSpec.gen 0 (object (n+t)) (product x y) := by
  let := P.strict
  intro x y
  let A := object n
  let B := object t
  let r := P.d (Enriched.F A 0) (Enriched.F B 0)
  let f : Convolution.spaceSmash A B ⟶ object (n+t) := multiply (powerCG n) (powerCG t)
  let h := (show Map _ _ from (Enriched.freeFunctor 0).map f).level 0
  refine (congrArg h (Convolution.liftP r (Convolution.freePair A B 0 0) 0 0
    (EnrichedSpec.gen 0 A x) (EnrichedSpec.gen 0 B y))).trans ?_
  change h (Enriched.cell (Convolution.spaceSmash A B) (directSum (unit 0) (unit 0))
    (SpaceBridge.smashPoint _ _ x y)) = _
  rw [Convolution.dsUnit]
  rfl

def freeProduct (n t : ℕ) :
    letI := P.derived
    powers.Y n ⊗ powers.Y t ⟶ powers.Y (n+t) := by
  let := P.strict
  let := P.derived
  exact derivedToStrict P (powers.F n) (powers.F t) ≫ orthQ.map (strictJuxtaposition P n t)

theorem freeProduct_induced (n t : ℕ) :
    letI := P.derived
    JamesFiniteProductsSpec.Induced P powers n t (freeProduct P n t) := by
  let := P.model
  let := P.strict
  let := P.closedCof
  let := P.derived
  let := P.descent
  have w (A : Sp.{0}) : orthWeak (pResolutionObj A) := by
    rw [← P.weak_eq]
    exact (weakEquivalence_iff _).mp inferInstance
  let Q := CofibrantObject.mk (resolutionObj (powers.F n))
  let R := CofibrantObject.mk (resolutionObj (powers.F t))
  refine ⟨product,strictJuxtaposition P n t,horizontal_product n t,strict_generator P n t,
    Q,R,pResolutionObj _,pResolutionObj _,w _,w _,?_⟩
  rw [freeProduct,← Category.assoc,compare_on_cofibrant P Q R,Category.assoc,← Functor.map_comp]

open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open JamesPowerOperationsSpec TriangleSpec
open private shiftedTargetIso from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

def shiftObject (A : ConvenientSpectrum.{0}) (j : ℤ) (s : ℕ) :
    (U s).functor.obj (L.obj (convenientShift j A)) ≅ L.obj (convenientShift (j+s) A) := by
  induction s with
  | zero => rw [Nat.cast_zero,add_zero]; exact Iso.refl _
  | succ s ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact T.functor.mapIso ih ≪≫ shiftedTargetIso A (j+s)

def unshift [Preadditive Ho.{0}] (S : ℤ → Ho.{0})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))
    (u : letI := P.derived; S 0 ≅ 𝟙_ Ho.{0})
    (n s : ℕ) :
    letI := P.derived
    let W := L.obj (Sequential.suspensionSpectrumOf (object n))
    P.comparison.functor.obj ((U s).inverse.obj W) ⊗ S s ≅ powers.Y n := by
  let := P.derived
  let := P.braiding
  let A := Sequential.suspensionSpectrumOf (object n)
  let e : (U s).functor.obj (L.obj (convenientShift (-(s:ℤ)) A)) ≅ L.obj A :=
    shiftObject A (-(s:ℤ)) s ≪≫ eqToIso (by rw [neg_add_cancel]; rfl)
  let b := P.comparison.functor.mapIso ((U s).inverse.mapIso e.symm ≪≫
    ((U s).unitIso.app _).symm)
  obtain ⟨r,_,a⟩ := ModOperations.Coefficients.sphereSmash P S
    (fun j => (ModOperations.Coefficients.identifySphere P S π nat j).some)
  let c : S s ⊗ S (-(s:ℤ)) ≅ 𝟙_ Ho.{0} :=
    (r s (-(s:ℤ))).some ≪≫ eqToIso (by rw [add_neg_cancel]) ≪≫ u
  exact β_ _ _ ≪≫ (Iso.refl _ ⊗ᵢ (b ≪≫ (a A (-(s:ℤ))).some)) ≪≫
    (α_ _ _ _).symm ≪≫ (c ⊗ᵢ Iso.refl _) ≪≫ λ_ _ ≪≫ suspensionComparison P (object n)

end IndexGeometry.TOP05.JamesPowerOperations.JamesFilteredPowers.Juxtaposition

noncomputable section

namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProducts
open JamesFiniteProductsSpec JamesPowerLowering.Integral JamesPowerLowering.Integral.Product
open MilnorSpec Bar
variable {p i k : ℕ} [hp : Fact p.Prime]

def width (p : ℕ) : Letter → ℕ
  | .pad => 2
  | .ext _ => 1
  | .poly _ => if p = 2 then 1 else 2

omit hp in
lemma polyWeights (l : List ℕ) (hl : Positive l) :
    ((l.map Letter.poly).map (wt p)).sum = p * (l.map (cost p)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hl a (by simp)).ne'
    rw [List.map_cons,List.map_cons,List.sum_cons,ih (fun x h => hl x (by simp [h])),
      List.map_cons,List.sum_cons,Nat.mul_add]
    simp only [wt,cost,Nat.succ_sub_one,pow_succ']
    split <;> rfl

omit hp in
lemma extWeights (l : List ℕ) :
    ((l.map Letter.ext).map (wt p)).sum = p * (l.map (p^·)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Nat.mul_add]
    simp only [wt,pow_succ']

lemma letters_eq (j : Index p k) :
    letters p i j = List.replicate (padding i j) Letter.pad ++
      (j.val.1.map Letter.poly ++ j.val.2.map Letter.ext) := by
  unfold letters padding
  simp only [List.map_append,List.sum_append,polyWeights _ j.property.1,extWeights,
    ← Nat.mul_add,Nat.mul_div_cancel_left _ hp.out.pos]

lemma dimensions (j : Index p k) (hk : k ≤ i) :
    ((letters p i j).map (wt p)).sum = p*i ∧
    ((letters p i j).map (width p)).sum = 2*i-k := by
  have h := enough j hk
  have a := list_cost (p := p) _ j.property.1
  have b := wedge_cost (p := p) j.val.2
  have c := j.property.2.2.2.2
  rw [letters_eq]
  simp only [List.map_append,List.sum_append,polyWeights _ j.property.1,extWeights,
    List.map_replicate,List.sum_replicate,smul_eq_mul]
  constructor
  · change padding i j * p + _ = _
    rw [Nat.mul_comm (padding i j),← Nat.mul_add,← Nat.mul_add,padding,Nat.sub_add_cancel h]
  · have w (l : List ℕ) : ((l.map Letter.poly).map (width p)).sum =
        l.length * (if p = 2 then 1 else 2) := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_mul,one_mul,add_comm]
        rfl
    have v (l : List ℕ) : ((l.map Letter.ext).map (width p)).sum = l.length := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons,add_comm]
        rfl
    rw [w,v]
    simp only [width,padding]
    omega

def prepend (p : ℕ) : Letter → Co → Co
  | .pad => pair p 0
  | .poly a => Cartan.letter p a
  | .ext a => atom p a

def cochain (p : ℕ) (l : List Letter) := l.foldr (prepend p) empty

lemma divisible (l : List Letter) : Divisible p (cochain p l) := by
  induction l with
  | nil => exact wedge_div []
  | cons a l ih =>
    cases a with
    | pad => exact ih.pair 0
    | ext a => exact ih.atom a
    | poly a =>
      change Divisible p (Cartan.letter p a (cochain p l))
      rw [Cartan.letter]
      split
      · exact ih.atom _
      · exact ih.pair _

lemma same (j : Index p k) : Cartan.Same p (rep i j) (cochain p (letters p i j)) := by
  have w (l : List ℕ) : cochain p (l.map Letter.ext) = wedge p l := by
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (atom p a) ih
  have b (l e : List ℕ) : cochain p (l.map Letter.poly ++ e.map Letter.ext) =
      Cartan.prefixWord p l (wedge p e) := by
    induction l with
    | nil => exact w e
    | cons a l ih => exact congrArg (Cartan.letter p a) ih
  have a (n : ℕ) (l : List Letter) :
      cochain p (List.replicate n Letter.pad ++ l) = pad p n (cochain p l) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; exact congrArg (pair p 0) ih
  rw [letters_eq,a,b]
  exact (Cartan.normal _ _).pad _

lemma family_eq {G : ℕ → Type*} [∀ d, AddCommGroup (G d)] (A : Charts p i G)
    (j : Index p k) (hk : k ≤ i) :
    family A k j = (A k hk).q (reduction _ _ (divisible (p := p) (letters p i j))) := by
  rw [family,dite_eq_left hk,← sub_eq_zero,← map_sub,(A k hk).ker]
  obtain ⟨g,hg⟩ := same (i := i) j
  refine ⟨fun w => (g w : ZMod p),fun w hw => ?_⟩
  rw [← JamesPowerColumns.Cells.Sequence.reduceAux]
  exact hg w hw.1


variable {G : Type*} [AddCommGroup G]

lemma singleton_ne (a : ℕ) (A : Chart p (p^(a+1)) 1 G) :
    A.q (Product.singleton p a) ≠ 0 := by
  intro h
  obtain ⟨g,hg⟩ := (A.ker _).mp h
  have e := hg [p^(a+1)] (by simp [Bar.Pure,Positive,hp.out.pos])
  change (atom p a empty [p^(a+1)] : ZMod p) = 0 at e
  simp [atom,empty] at e

lemma doublet_ne (a : ℕ) (A : Chart p (p^(a+1)) 2 G) :
    A.q (doublet p a) ≠ 0 := by
  intro h
  obtain ⟨g,hg⟩ := (A.ker _).mp h
  let b := p^(a+1) - p^a
  have ha : 0 < p^a := pow_pos hp.out.pos _
  have hl : p^a < p^(a+1) := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
  have hb : 0 < b := by unfold b; omega
  have eq : p^a + b = p^(a+1) := by unfold b; omega
  have e := hg [p^a,b] (by simp [Bar.Pure,Positive,ha,hb,eq])
  have hd := hp.out.dvd_choose_pow ha.ne' hl.ne
  have hc : coef p (p^a) b = 0 := by
    rw [coef,eq,ZMod.natCast_eq_zero_iff]
    exact hd
  change (pair p a empty [p^a,b] : ZMod p) = δ g [p^a,b] at e
  simp only [pair,empty,ite_true,mul_one,δ,hc,zero_mul,sub_zero] at e
  have hn := Nat.choose_pos hl.le
  have hv := Nat.factorization_choose_prime_pow_add_factorization hp.out hl.le ha.ne'
  rw [Nat.factorization_pow_self hp.out] at hv
  rw [divCoeff,ite_eq_left eq,eq,Int.cast_natCast,ZMod.natCast_eq_zero_iff,
    Nat.dvd_div_iff_mul_dvd hd,← pow_two,hp.out.pow_dvd_iff_le_factorization hn.ne'] at e
  omega

lemma total_degree (j : Index p k) (hk : k ≤ i) :
    ((letters p i j).map (deg p)).sum = k+i*(p*2-2) := by
  have all (l : List Letter) :
      (l.map (deg p)).sum + (l.map (width p)).sum = 2 * (l.map (wt p)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have h : width p a ≤ 2 * wt p a := by
        have h₁ := hp.out.two_le
        have h₂ (n : ℕ) := Nat.one_le_pow n p hp.out.pos
        cases a with
        | pad => simp [width,wt]; omega
        | ext a => have := h₂ (a+1); simp only [width,wt]; omega
        | poly a =>
          have := h₂ (a+1)
          have := h₂ a
          simp only [width,wt]; split <;> omega
      have e : deg p a = 2 * wt p a - width p a := by cases a <;> rfl
      simp only [List.map_cons,List.sum_cons,e,Nat.mul_add]
      omega
  have h := all (letters p i j)
  obtain ⟨a,b⟩ := dimensions j hk
  rw [a,b] at h
  have bound : 2*i ≤ p*i := Nat.mul_le_mul_right i hp.out.two_le
  rw [Nat.mul_sub,← Nat.mul_assoc,Nat.mul_comm i 2,Nat.mul_comm (i*p) 2,
    Nat.mul_comm i p]
  omega

end IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProducts
noncomputable section
open JointGeometry.Spectra.Specs Topology TopologicalSpace
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProducts
open private expLaw intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private continuous_kprod_swap compactlyGenerated_interval_prod continuous_from_kification_id
  mappingCone_isCG continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

def KCont {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (b : X → Y → Z) :=
  Continuous[compactlyGenerated.{0} (X × Y),inferInstance] (fun z : X × Y => b z.1 z.2)

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {b : X → Y → Z}

lemma KCont.swap (h : KCont b) : KCont (fun y x => b x y) :=
  @Continuous.comp _ _ _ (compactlyGenerated.{0} (Y × X)) (compactlyGenerated.{0} (X × Y))
    _ _ _ h continuous_kprod_swap

lemma KCont.right [UCompactlyGeneratedSpace.{0} Y] (h : KCont b) (x : X) :
    Continuous (b x) :=
  @Continuous.comp _ _ _ _ (compactlyGenerated.{0} (X × Y)) _ _ _ h
    (intoK (continuous_const (y := x) |>.prodMk continuous_id))

lemma KCont.pull {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (h : KCont b) {u : M → X} {v : N → Y} (hu : Continuous u) (hv : Continuous v) :
    KCont (fun x y => b (u x) (v y)) := by
  apply continuous_from_compactlyGenerated
  intro K g
  exact @Continuous.comp _ _ _ _ (compactlyGenerated.{0} (X × Y)) _ _ _ h
    (continuous_to_kification (K := K) ⟨_, (hu.comp g.continuous.fst).prodMk (hv.comp g.continuous.snd)⟩)

lemma KCont.cylinder {W : BasedSpace.{0}} {V : BasedSpace.{0}} (f : BasedMap W V)
    {b : X → Y → W} (h : KCont b) {t : X × Y → I} (ht : Continuous t) :
    KCont (fun x y => coneCylinder f (t (x,y),b x y)) :=
  by
    apply continuous_from_compactlyGenerated
    intro K g
    have hb : Continuous (fun z => b (g z).1 (g z).2) :=
      @Continuous.comp _ _ _ _ (compactlyGenerated.{0} (X × Y)) _ _ _ h
        (continuous_to_kification (K := K) g)
    exact (coneCylinder f).continuous.comp ((ht.comp g.continuous).prodMk hb)

lemma KCont.cone {A B : BasedSpace.{0}} (f : BasedMap A B)
    [UCompactlyGeneratedSpace.{0} A] [UCompactlyGeneratedSpace.{0} B]
    [UCompactlyGeneratedSpace.{0} Y] (F : mappingCone f → Y → Z)
    (h : KCont (fun x => F (coneInclusion f x)))
    (k : KCont (fun x => F (coneCylinder f x))) : KCont F := by
  let : UCompactlyGeneratedSpace.{0} (I × A) := compactlyGenerated_interval_prod
  let : UCompactlyGeneratedSpace.{0} (mappingCone f) := mappingCone_isCG f inferInstance inferInstance
  have cont (x : mappingCone f) : Continuous (F x) := by
    induction x using Quot.ind with
    | _ z => cases z with
      | inl y => exact h.right y
      | inr y => exact k.right y
  let G (x : mappingCone f) : C(Y,Z) := ⟨_,cont x⟩
  apply (expLaw G).mp
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  exact continuous_sum_dom.mpr ⟨(expLaw (fun x : B => G (coneInclusion f x))).mpr h,
    (expLaw (fun x : I × A => G (coneCylinder f x))).mpr k⟩
end

structure PairMap (A B C : BasedSpace.{0}) where
  val : A → B → C
  cont : KCont val
  left : ∀ y, val A.point y = C.point
  right : ∀ x, val x B.point = C.point

variable {A B D E U V : BasedSpace.{0}}
  {f : BasedMap A B} {g : BasedMap D E} {h : BasedMap U V}

structure Relative (f : BasedMap A B) (g : BasedMap D E) (h : BasedMap U V) where
  bottom : PairMap B E V
  west : PairMap A E U
  east : PairMap B D U
  left : ∀ x y, h (west.val x y) = bottom.val (f x) y
  right : ∀ x y, h (east.val x y) = bottom.val x (g y)
  overlap : ∀ x y, west.val x (g y) = east.val (f x) y

namespace Relative
variable (r : Relative f g h)

def raw : B ⊕ (I × A) → E ⊕ (I × D) → mappingCone h
  | .inl x, .inl y => coneInclusion h (r.bottom.val x y)
  | .inr (t,x), .inl y => coneCylinder h (t,r.west.val x y)
  | .inl x, .inr (s,y) => coneCylinder h (s,r.east.val x y)
  | .inr (t,x), .inr (s,y) => coneCylinder h (max t s,r.west.val x (g y))

lemma raw_left (x x') (e : coneRel f x x') (y) : r.raw x y = r.raw x' y := by
  cases e <;> rcases y with y|⟨s,y⟩ <;>
    simp [raw,r.left,r.bottom.left,r.east.left,r.west.left,r.overlap,
      (show ∀ t : I, max 1 t = 1 from fun t => max_eq_left t.property.2)]

lemma raw_right (x y y') (e : coneRel g y y') : r.raw x y = r.raw x y' := by
  cases e <;> rcases x with x|⟨t,x⟩ <;>
    simp [raw,r.right,r.bottom.right,r.west.right,r.east.right,g.point_eq,
      (show ∀ t : I, max t 1 = 1 from fun t => max_eq_right t.property.2)]

def descend : mappingCone f → mappingCone g → mappingCone h :=
  Quot.lift (fun x => Quot.lift (r.raw x) (r.raw_right x)) (by
    intro x x' e
    funext y
    induction y using Quot.ind
    exact r.raw_left x x' e _)

lemma continuous [UCompactlyGeneratedSpace.{0} A] [UCompactlyGeneratedSpace.{0} B]
    [UCompactlyGeneratedSpace.{0} D] [UCompactlyGeneratedSpace.{0} E] :
    KCont r.descend := by
  let : UCompactlyGeneratedSpace.{0} (mappingCone g) := mappingCone_isCG g inferInstance inferInstance
  let : UCompactlyGeneratedSpace.{0} (I × A) := compactlyGenerated_interval_prod
  apply KCont.cone f
  · apply KCont.swap
    apply KCont.cone g
    · exact @Continuous.comp (E × B) V (mappingCone h) (compactlyGenerated.{0} (E × B)) _ _ _ _
        (coneInclusion h).hom.continuous r.bottom.cont.swap
    · exact KCont.cylinder h (r.east.cont.swap.pull continuous_snd continuous_id)
        (continuous_fst.comp continuous_fst)
  · apply KCont.swap
    apply KCont.cone g
    · exact KCont.cylinder h (r.west.cont.swap.pull continuous_id continuous_snd)
        (continuous_fst.comp continuous_snd)
    · exact KCont.cylinder h (r.west.cont.swap.pull (g.hom.continuous.comp continuous_snd)
        continuous_snd) ((continuous_fst.comp continuous_snd).max (continuous_fst.comp continuous_fst))

def cones [UCompactlyGeneratedSpace.{0} A] [UCompactlyGeneratedSpace.{0} B]
    [UCompactlyGeneratedSpace.{0} D] [UCompactlyGeneratedSpace.{0} E] :
    PairMap (mappingCone f) (mappingCone g) (mappingCone h) where
  val := r.descend
  cont := r.continuous
  left := by
    intro y
    induction y using Quot.ind with
    | _ z =>
      change r.raw (.inl B.point) z = _
      rcases z with y|⟨s,y⟩ <;> simp [raw,r.bottom.left,r.east.left]
  right := by
    intro x
    induction x using Quot.ind with
    | _ z =>
      change r.raw z (.inl E.point) = _
      rcases z with x|⟨t,x⟩ <;> simp [raw,r.bottom.right,r.west.right]
end Relative

def PairMap.smashMap (b : PairMap A D V) : BasedMap (smash A D) V :=
  Convolution.smashDesc b.val b.cont b.left b.right


open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube JamesPowerColumns
open JamesFilteredPowers.Juxtaposition

def addPair {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (a : C(X × Y,Z)) : PairMap (Cube.plus X) (Cube.plus Y) (Cube.plus Z) := by
  let b : X ⊕ Unit → Y ⊕ Unit → Z ⊕ Unit := fun x y =>
    Sum.elim (fun s => Sum.elim (fun t => Sum.inl (a (s,t))) Sum.inr y)
      Sum.inr x
  refine ⟨b,?_,fun _ => rfl,by rintro (x|⟨⟩) <;> rfl⟩
  have hc : Continuous (fun z : (X ⊕ Unit) × (Y ⊕ Unit) => b z.1 z.2) := by
    apply Homeomorph.sumProdDistrib.symm.isQuotientMap.continuous_iff.mpr
    apply continuous_sum_dom.mpr
    refine ⟨?_,continuous_inr.comp continuous_fst⟩
    apply Homeomorph.prodSumDistrib.symm.isQuotientMap.continuous_iff.mpr
    exact continuous_sum_dom.mpr ⟨continuous_inl.comp a.continuous,continuous_inr.comp continuous_snd⟩
  exact @Continuous.comp _ _ _ (compactlyGenerated.{0} ((X ⊕ Unit) × (Y ⊕ Unit)))
    instTopologicalSpaceProd _ _ _ hc continuous_from_kification_id

variable {n m d e k : ℕ}

def disks (n m : ℕ) (hk : k ≤ d+e) : C(stage n d × stage m e,stage (n+m) k) :=
  ⟨fun z => ⟨disk z.1.val z.2.val,stage_anti _ hk (disk_stage z.1.property z.2.property)⟩,
    (disk_continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

def stageRelative (n m : ℕ) (hk : k ≤ d+e) :
    Relative (stageInclusion n d) (stageInclusion m e) (stageInclusion (n+m) k) where
  bottom := addPair (disks n m hk)
  west := addPair ⟨fun z => ⟨disks n m hk (z.1.val,z.2),
    (disk_face _ _).mpr (.inl z.1.property)⟩,((disks n m hk).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  east := addPair ⟨fun z => ⟨disks n m hk (z.1,z.2.val),
    (disk_face _ _).mpr (.inr z.2.property)⟩,((disks n m hk).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  left := by rintro (x|⟨⟩) (y|⟨⟩) <;> rfl
  right := by rintro (x|⟨⟩) (y|⟨⟩) <;> rfl
  overlap := by rintro (x|⟨⟩) (y|⟨⟩) <;> rfl

lemma inputsCG (n d : ℕ) :
    IsCGWH (Cube.plus (StageWall n d)) ∧ IsCGWH (Cube.plus (stage n d)) := by
  let := diskHausdorff n
  let := diskLC n
  let : LocallyCompactSpace (stage n d) := (stage_open n d).locallyCompactSpace
  let : LocallyCompactSpace (StageWall n d) :=
    ((face_closed n).preimage (continuous_subtype_val (p := fun x => x ∈ stage n d))).locallyCompactSpace
  exact ⟨plusCG _,plusCG _⟩

def stages (n m : ℕ) (hk : k ≤ d+e) : PairMap (StageCone n d) (StageCone m e)
    (StageCone (n+m) k) := by
  let := (inputsCG n d).1.1
  let := (inputsCG n d).2.1
  let := (inputsCG m e).1.1
  let := (inputsCG m e).2.1
  exact (stageRelative n m hk).cones

set_option maxHeartbeats 1600000

def stepRelative (n m d e : ℕ) :
    Relative (stepMap n d) (stepMap m e) (stepMap (n+m) (d+e)) where
  bottom := stages n m le_rfl
  west := stages n m (by omega)
  east := stages n m (by omega)
  left := by
    intro x y
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        rcases a with (x|⟨⟩)|⟨t,x|⟨⟩⟩ <;> rcases b with (y|⟨⟩)|⟨s,y|⟨⟩⟩ <;> rfl
  right := by
    intro x y
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        rcases a with (x|⟨⟩)|⟨t,x|⟨⟩⟩ <;> rcases b with (y|⟨⟩)|⟨s,y|⟨⟩⟩ <;> rfl
  overlap := by
    intro x y
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        rcases a with (x|⟨⟩)|⟨t,x|⟨⟩⟩ <;> rcases b with (y|⟨⟩)|⟨s,y|⟨⟩⟩ <;> rfl

def relativeProduct (n m d e : ℕ) :
    PairMap (relativeStage n d) (relativeStage m e) (relativeStage (n+m) (d+e)) := by
  let := (stageCG n d).1
  let := (stageCG n (d+1)).1
  let := (stageCG m e).1
  let := (stageCG m (e+1)).1
  exact (stepRelative n m d e).cones

lemma relativeProduct_inclusion (x : StageCone n d) (y : StageCone m e) :
    (relativeProduct n m d e).val (coneInclusion (stepMap n d) x) (coneInclusion (stepMap m e) y) =
      coneInclusion (stepMap (n+m) (d+e)) ((stages n m le_rfl).val x y) := rfl

def terminal (n d : ℕ) := (comparison n).comp (toCone n d)

lemma terminal_product (hk : k ≤ d+e) (x : StageCone n d) (y : StageCone m e) :
    terminal (n+m) k ((stages n m hk).val x y) =
      JamesFilteredPowers.Juxtaposition.product (terminal n d x) (terminal m e y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      rcases a with (x|⟨⟩)|⟨t,x|⟨⟩⟩ <;> rcases b with (y|⟨⟩)|⟨s,y|⟨⟩⟩
      · exact (product_apply (.inl x.val) (.inl y.val)).symm
      all_goals first | exact (product_base (.inl rfl)).symm | exact (product_base (.inr rfl)).symm

end IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProducts
noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProducts
open JamesPowerLowering.Integral JamesPowerLowering.Integral.Product
open JamesPowerColumns.Cells JamesPowerColumns.Cells.Sequence
open TriangleSpec TheoriesSpec ModOperationsSpec MilnorSpec JamesFiniteProductsSpec
open JamesFilteredPowers.Juxtaposition
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {p n d q s : ℕ} [hp : Fact p.Prime] (P : Presentation.{0}) [Preadditive Ho.{0}]
  (R : ConvenientSpectrum.{0}) (S : ℤ → Ho.{0})
  (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
  (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))

include nat in
theorem proportional (hn : 0 < n) (f : Co) :
    letI := P.derived
    letI := P.braiding
    ∀ [MonObj (underlying P R)], Duality (underlying P R) S (field.{0} p) →
    ∀ x y, SliceLift P R s n S π hn (powerCG n) d q f x →
      SliceLift P R s n S π hn (powerCG n) d q f y →
      ∃ c : ZMod p, c ≠ 0 ∧ x = c.val • y := by
  let := P.derived
  let := P.braiding
  intro _ dual x y hx hy
  obtain ⟨h,u,b,hu,hb,rfl⟩ := hx
  obtain ⟨_,v,a,hv,ha,rfl⟩ := hy
  let z := initialCoord P R s n S π nat dual
  obtain ⟨t,_⟩ := chains hn
  let r := coord P R s n t z d
  have h₁ := (map_ne_zero_iff _ r.injective).mpr hu
  have h₂ := (map_ne_zero_iff _ r.injective).mpr hv
  let c := r u / r v
  have e : u = c.val • v := by
    apply r.injective
    rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]
    exact (div_mul_cancel₀ _ h₂).symm
  obtain ⟨w,hw,_⟩ := relative_pairs hn P R s z
  let F := filtration P R s n S π nat dual w hw
  have eq : b = c.val • a := by
    apply F.coord_inj d
    refine congrArg (w d) ?_
    rw [map_nsmul,hb,ha,e]
    exact map_nsmul ((value P R s n d).map (chain (orientedLeg hn d) f)).hom _ _
  refine ⟨c,div_ne_zero h₁ h₂,?_⟩
  rw [eq,← map_nsmul (finishAt P R s n S π h (comparisonZero n (powerCG n)))]
  exact congrArg (finishAt P R s n S π h (comparisonZero n (powerCG n)))
    (map_nsmul ((value P R s n d).map (JamesPowerLowering.toZero n d)).hom _ _)

def FreeLift (n d q : ℕ) (f : Co) :
    letI := P.derived
    (S q ⟶ underlying P R ⊗ powers.Y n) → Prop :=
  letI := P.derived
  fun x => ∃ hn : 0 < n,
    SliceLift P R 0 n S π hn (powerCG n) d q f
      (x ≫ underlying P R ◁ (JamesFilteredPowers.Juxtaposition.suspensionComparison P (object n)).inv)

def Good : Letter → Prop
  | .poly a => 0 < a
  | _ => True

lemma valid {i k : ℕ} (j : Index p k) : ∀ l ∈ letters p i j, Good l := by
  intro l hl
  rw [letters_eq] at hl
  rcases List.mem_append.mp hl with h|h
  · rw [(List.mem_replicate.mp h).2]; trivial
  rcases List.mem_append.mp h with h|h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact j.property.1 a ha
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  trivial

lemma letter_data (l : Letter) (hl : Good l) :
    0 < wt p l ∧ 0 < width p l ∧ degreeAt (wt p l) 0 (width p l) = (deg p l : ℤ) ∧
    ∀ {G : Type} [AddCommGroup G] (A : Chart p (wt p l) (width p l) G),
      A.q (reduction _ _ (divisible (p := p) [l])) ≠ 0 := by
  have h := hp.out.two_le
  have pos : 0 < wt p l := by
    cases l <;> simp only [wt] <;> first | exact hp.out.pos | exact pow_pos hp.out.pos _ |
      split <;> exact pow_pos hp.out.pos _
  refine ⟨pos,?_,?_,?_⟩
  · cases l <;> simp [width] <;> split <;> omega
  · have he : deg p l = 2*wt p l - width p l := by cases l <;> rfl
    have hw : width p l ≤ 2 := by cases l <;> simp [width] <;> split <;> omega
    rw [he]; unfold degreeAt; omega
  · intro G _ A
    cases l with
    | pad =>
      change Chart p p 2 G at A
      revert A
      have h0 := doublet_ne (p := p) (G := G) 0
      unfold doublet at h0
      rw [show p^(0+1) = p by simp] at h0
      exact h0
    | ext a => exact singleton_ne a A
    | poly a =>
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < a from hl).ne'
      have transport {n d n' d' : ℕ} {f f' : Co} (h : Divisible p f) (h' : Divisible p f')
          (en : n = n') (ed : d = d') (ef : f = f')
          (hA : ∀ B : Chart p n' d' G, B.q (reduction _ _ h') ≠ 0)
          (B : Chart p n d G) : B.q (reduction _ _ h) ≠ 0 := by
        subst n' d' f'
        exact hA B
      by_cases e : p = 2
      · refine transport _ ((wedge_div (p := p) []).atom b) ?_ ?_ ?_ (singleton_ne b) A
        all_goals simp [wt,width,e,cochain,prepend,Cartan.letter,JamesPowerLowering.Integral.wedge]
      · refine transport _ ((wedge_div (p := p) []).pair (b+1)) ?_ ?_ ?_ (doublet_ne (b+1)) A
        all_goals simp [wt,width,e,cochain,prepend,Cartan.letter,JamesPowerLowering.Integral.wedge]

include nat in
lemma letter_exists (l : Letter) (hl : Good l) :
    letI := P.derived
    letI := P.braiding
    let E := underlying P R
    ∀ [MonObj E], Duality E S (field.{0} p) →
    ∃ g : S (deg p l) ⟶ E ⊗ powers.Y (wt p l), g ≠ 0 ∧
      FreeLift P R S π (wt p l) (width p l) (deg p l) (cochain p [l]) g := by
  let := P.derived
  let := P.braiding
  intro E _ dual
  obtain ⟨hn,hd,hq,ne⟩ := letter_data (p := p) l hl
  let n := wt p l
  let d := width p l
  obtain ⟨C,u,hu,lift,_⟩ := paired_charts P R 0 n S π nat hn dual
  let a := reduction n d (divisible (p := p) [l])
  obtain ⟨b,hb,he⟩ := lift d hd a (cochain p [l]) (fun _ => rfl)
  let e := finishAt P R 0 n S π hq (comparisonZero n (powerCG n))
  let t := (tensorLeft E).mapIso (JamesFilteredPowers.Juxtaposition.suspensionComparison P (object n))
  let x := e ((C d hd).q a)
  refine ⟨x ≫ t.hom,?_,hn,hq,u d,b,hu d,hb,?_⟩
  · intro hz
    apply ne (C d hd)
    apply e.injective
    rw [map_zero]
    apply (cancel_mono t.hom).mp
    rw [Limits.zero_comp]
    exact hz
  · rw [he]
    change x = (x ≫ t.hom) ≫ t.inv
    rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]

/-- Binary compatibility needed only for one new factor on the left. -/
def Prepending (p : ℕ) :
    letI := P.derived
    ∀ [MonObj (underlying P R)], Join S → Prop :=
  letI := P.derived
  letI := P.braiding
  let E := underlying P R
  fun m =>
    ∀ l, Good l → ∀ n d q (f : Co), Divisible p f →
    ∀ (x : S (deg p l) ⟶ E ⊗ powers.Y (wt p l)) (y : S (q : ℕ) ⟶ E ⊗ powers.Y n),
      FreeLift P R S π (wt p l) (width p l) (deg p l) (cochain p [l]) x →
      FreeLift P R S π n d q f y →
      FreeLift P R S π (wt p l+n) (width p l+d) (deg p l+q) (prepend p l f)
        ((m (deg p l) q).hom ≫ (x ⊗ₘ y) ≫ homCross E _ _ ≫ E ◁ freeProduct P (wt p l) n)

theorem ordered_lift (ls : List Letter) (hne : ls ≠ []) (hv : ∀ l ∈ ls, Good l) :
    letI := P.derived
    letI := P.braiding
    let E := underlying P R
    ∀ [MonObj E] (m : Join S), Prepending P R S π p m →
    ∀ g : ∀ l, S (deg p l) ⟶ E ⊗ powers.Y (wt p l),
      (∀ l, Good l → FreeLift P R S π (wt p l) (width p l) (deg p l) (cochain p [l]) (g l)) →
    ∀ n d q : ℕ, (ls.map (wt p)).sum = n → (ls.map (width p)).sum = d →
      (ls.map (deg p)).sum = q →
      ∃ z, Ordered p powers E S m (freeProduct P) g ls n q z ∧
        FreeLift P R S π n d q (cochain p ls) z := by
  let := P.derived
  let := P.braiding
  intro E _ m mul g hg
  induction ls with
  | nil => contradiction
  | cons l ls ih =>
    have hl := hv l List.mem_cons_self
    rintro _ _ _ rfl rfl rfl
    by_cases h : ls = []
    · subst ls
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      exact ⟨g l,.single l,hg l hl⟩
    obtain ⟨z,hz,lift⟩ := ih h (fun a ha => hv a (List.mem_cons_of_mem l ha)) _ _ _ rfl rfl rfl
    simp only [List.map_cons,List.sum_cons]
    exact ⟨_,.cons l ls _ _ z hz,mul l hl _ _ _ _ (divisible ls) _ _ (hg l hl) lift⟩

open JamesPowerOperationsSpec OrthogonalComparison Functor
def undo (s : ℕ) (u : letI := P.derived; S 0 ≅ 𝟙_ Ho.{0})
    (m : letI := P.derived; Join S) :
    letI := P.derived
    ((U s).inverse ⋙ P.comparison.functor) ⋙ tensorRight (S s) ≅ P.comparison.functor := by
  let := P.derived
  let := P.braiding
  let C := P.comparison.functor
  let D := orthQ.obj ModShiftNaturality.circleFree.{0}
  let b := JointGeometry.StableModels.SuspensionStableComparison.suspensionLocalizationIso.{0}.some ≪≫
    JointGeometry.StableModels.stableShiftEquivalence_forward.some
  let v := ModShiftNaturality.descended P T.functor b
  let t : C ⋙ tensorRight D ≅ T.functor ⋙ C :=
    isoWhiskerLeft C ((BraidedCategory.tensorLeftIsoTensorRight D).symm ≪≫ v.symm) ≪≫
      isoWhiskerRight P.comparison.unitIso.symm (T.functor ⋙ C)
  let r (j : ℤ) : C.obj (Connectivity.D j) ≅ S j :=
    (ModOperations.Coefficients.identifySphere P S π nat j).some
  let d : D ≅ S 1 :=
    (λ_ D).symm ≪≫ (tensorRight D).mapIso (u.symm ≪≫ (r 0).symm) ≪≫
    t.app (Connectivity.D 0) ≪≫ C.mapIso (shiftSphere 0 1) ≪≫
    r (0+↑(1:ℕ)) ≪≫ eqToIso (by simp)
  let a : C ⋙ tensorRight (S 1) ≅ T.functor ⋙ C :=
    isoWhiskerLeft C ((curriedTensor _).flip.mapIso d.symm) ≪≫ t
  let forward : ∀ j : ℕ, C ⋙ tensorRight (S j) ≅ (U j).functor ⋙ C := by
    intro j
    induction j with
    | zero =>
      exact isoWhiskerLeft C ((curriedTensor _).flip.mapIso u) ≪≫
        NatIso.ofComponents (fun W => ρ_ (C.obj W)) (fun f => rightUnitor_naturality (C.map f))
    | succ j ih =>
      exact isoWhiskerLeft C ((curriedTensor _).flip.mapIso (m j 1) ≪≫
        tensorRightTensor (S j) (S 1)) ≪≫ isoWhiskerRight ih (tensorRight (S 1)) ≪≫
          isoWhiskerLeft (U j).functor a
  exact isoWhiskerLeft (U s).inverse (forward s) ≪≫ isoWhiskerRight (U s).counitIso C

open CategoryTheory.Limits
variable (u : letI := P.derived; S 0 ≅ 𝟙_ Ho.{0}) (m : letI := P.derived; Join S)

def raiseClass (hn : degreeAt n s d = (q:ℤ)) (W : stableCategory.{0})
    (x : (value P R s n d).obj W) : (value P R 0 n d).obj W := by
  let := P.derived
  have h : degreeAt n 0 d = ↑(q+s : ℕ) := by unfold degreeAt at *; omega
  let E := underlying P R
  let F := (U s).inverse ⋙ P.comparison.functor
  exact (atDegree P R 0 n S π h W).symm
    ((m q s).hom ≫ (atDegree P R s n S π hn W x ▷ S s) ≫
      (α_ E (F.obj W) (S s)).hom ≫ E ◁ (undo P S π nat s u m).hom.app W)

lemma raise_map (hn : degreeAt n s d = (q:ℤ)) {W W' : stableCategory.{0}}
    (f : W ⟶ W') (x : (value P R s n d).obj W) :
    raiseClass P R S π nat u m hn W' ((value P R s n d).map f x) =
      (value P R 0 n d).map f (raiseClass P R S π nat u m hn W x) := by
  let := P.derived
  have h : degreeAt n 0 d = ↑(q+s : ℕ) := by unfold degreeAt at *; omega
  apply (atDegree P R 0 n S π h W').injective
  rw [atDegree_map P R 0 n S π nat h]
  unfold raiseClass
  rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,atDegree_map P R s n S π nat hn]
  let F := (U s).inverse ⋙ P.comparison.functor
  let E := underlying P R
  have eq : F.map f ▷ S s ≫ (undo P S π nat s u m).hom.app W' =
      (undo P S π nat s u m).hom.app W ≫ P.comparison.functor.map f :=
    (undo P S π nat s u m).hom.naturality f
  simp only [comp_whiskerRight,whisker_assoc,Category.assoc,Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp,eq,MonoidalCategory.whiskerLeft_comp]
  rfl

lemma raise_ne (hn : degreeAt n s d = (q:ℤ)) (W : stableCategory.{0})
    {x : (value P R s n d).obj W} (hx : x ≠ 0) :
    raiseClass P R S π nat u m hn W x ≠ 0 := by
  let := P.derived
  let := P.braiding
  let e : S s ⊗ S (-(s:ℤ)) ≅ 𝟙_ Ho.{0} :=
    ((shifts P S π nat).1 s (-(s:ℤ))).some ≪≫ eqToIso (by rw [add_neg_cancel]) ≪≫ u
  let a : tensorRight (S s) ⋙ tensorRight (S (-(s:ℤ))) ≅ 𝟭 Ho.{0} :=
    (tensorRightTensor _ _).symm ≪≫ (curriedTensor _).flip.mapIso e ≪≫ rightUnitorNatIso _
  let faithful := a.faithful_of_comp
  let := RightBasis.coproducts.{0}
  let : HasCoproducts.{0} Ho.{0} := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence P.comparison.inverse
  let adj := RightBasis.leftAdjoints P
  let right := RightBasis.additiveTensor (tensorRight (S s))
  unfold raiseClass
  rw [ne_eq,map_eq_zero_iff _ (AddEquiv.injective _)]
  intro hz
  apply hx
  apply (atDegree P R s n S π hn W).injective
  apply (tensorRight (S s)).map_injective
  rw [map_zero,Functor.map_zero]
  rw [← Category.assoc,← Category.assoc] at hz
  exact zero_of_epi_comp (m q s).hom (zero_of_comp_mono (α_ _ _ _).hom
    (zero_of_comp_mono (underlying P R ◁ (undo P S π nat s u m).hom.app W) hz))

def targetIso (n s : ℕ) :
    letI := P.derived
    let W := L.obj (Sequential.suspensionSpectrumOf (object n))
    P.comparison.functor.obj ((U s).inverse.obj W) ⊗ S s ≅ powers.Y n :=
  letI := P.derived
  (undo P S π nat s u m).app _ ≪≫
    JamesFilteredPowers.Juxtaposition.suspensionComparison P (object n)

theorem raise_lift (hn : 0 < n) (f : Co) :
    letI := P.derived
    let E := underlying P R
    let W := L.obj (Sequential.suspensionSpectrumOf (object n))
    let X := P.comparison.functor.obj ((U s).inverse.obj W)
    ∀ x, SliceLift P R s n S π hn (powerCG n) d q f x →
      FreeLift P R S π n d (q+s) f ((m q s).hom ≫ (x ▷ S s) ≫
        (α_ E X (S s)).hom ≫ E ◁ (targetIso P S π nat u m n s).hom) := by
  let := P.derived
  rintro E W X _ ⟨h,v,b,hv,hb,rfl⟩
  have h' : degreeAt n 0 d = ↑(q+s : ℕ) := by unfold degreeAt at *; omega
  refine ⟨hn,h',raiseClass P R S π nat u m h _ v,raiseClass P R S π nat u m h _ b,
    raise_ne P R S π nat u m h _ hv,?_,?_⟩
  · change (value P R 0 n d).map _ _ = _
    rw [← raise_map,← raise_map]
    exact congrArg (raiseClass P R S π nat u m h _) hb
  · let z := JamesPowerLowering.toZero n d
    let c := comparisonZero n (powerCG n)
    change atDegree P R 0 n S π h' W ((value P R 0 n d).map c.hom
      ((value P R 0 n d).map z (raiseClass P R S π nat u m h _ b))) = _
    rw [← raise_map,← raise_map]
    unfold raiseClass
    rw [AddEquiv.apply_symm_apply]
    dsimp only [E]
    simp only [targetIso,Iso.trans_hom,Category.assoc,MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_hom_inv,Category.comp_id]
    rfl

open JamesPowerLowering Lowering JamesFilteredPowersSpec JamesFilteredPowers

include nat in
include u in
theorem assemble {i : ℕ} (hi : 0 < i) (h : IsCGWH (JamesSplittingSpec.power (p*i) 1)) :
    letI := P.derived
    letI := P.braiding
    let E := underlying P R
    ∀ [MonObj E], Duality E S (field.{0} p) → Prepending P R S π p m →
    let W := L.obj (Sequential.suspensionSpectrumOf ⟨JamesSplittingSpec.power (p*i) 1,h⟩)
    let X := P.comparison.functor.obj ((U (i*(p*2-2))).inverse.obj W)
      ∃ v : ∀ k, Index p k → (S (k : ℕ) ⟶ E ⊗ X),
        (∀ l z, ∃ n : ℕ, z = n • v 0 l) ∧
        Geometric p i P E X S m v ∧
        ∀ k, 0 < k → k ≤ i → ∀ l : Index p k,
        let r := l.val.1.length
        ¬(0 < r ∧ ¬(p = 2 ∧ r = 1)) →
          ∃ w : Index p k → Vec p (k-1),
            (∀ j : Index p k, j.val.1.length ≤ r → Pattern r j (w j)) ∧
            Adjacent p i k P E X S (J := {j : Index p k // j.val.1.length ≤ r})
              (fun j => v k j.val)
              (fun j => ∑ z ∈ (w j.val).support, (w j.val z).val • v (k-1) z) := by
  classical
  let := P.derived
  let := P.braiding
  intro E _ dual mul W X
  obtain ⟨A,hl,hb⟩ := adjacent_charts P R S π nat hi h dual
  refine ⟨family A,fun j => (family_zero A j).2,?_,?_⟩
  · have all (l : Letter) : ∃ g : S (deg p l) ⟶ E ⊗ powers.Y (wt p l),
        Good l → g ≠ 0 ∧ FreeLift P R S π (wt p l) (width p l) (deg p l) (cochain p [l]) g := by
      by_cases e : Good l
      · obtain ⟨g,hg⟩ := letter_exists P R S π nat l e dual
        exact ⟨g,fun _ => hg⟩
      exact ⟨0,fun h => (e h).elim⟩
    choose g hg using all
    let s := i*(p*2-2)
    let n := p*i
    have hn : 0 < n := Nat.mul_pos hp.out.pos hi
    let t := targetIso P S π nat u m n s
    refine ⟨powers,freeProduct P,t,g,freeProduct_induced P,?_⟩
    intro k hk j
    have hv := valid (i := i) j
    refine ⟨fun l h => (hg l (hv l h)).1,?_⟩
    obtain ⟨hw,hd⟩ := dimensions j hk
    have hne : letters p i j ≠ [] := by
      intro hz
      rw [hz,List.map_nil,List.sum_nil] at hw
      exact hn.ne hw
    obtain ⟨z,hz,hc⟩ := ordered_lift P R S π _ hne hv m mul g
      (fun l h => (hg l h).2) n (2*i-k) (k+s) hw hd (total_degree j hk)
    have hx : SliceLift P R s n S π hn (powerCG n) (2*i-k) k
        (cochain p (letters p i j)) (family A k j) := by
      rw [family_eq A j hk]
      exact hl k hk _ _ (fun _ => rfl)
    obtain ⟨_,hx'⟩ := raise_lift P R S π nat u m hn _ _ hx
    obtain ⟨_,hz'⟩ := hc
    obtain ⟨c,hc,eq⟩ := proportional P R S π nat hn _ dual _ _ hx' hz'
    refine ⟨c,z,hc,hz,?_⟩
    apply (cancel_mono ((tensorLeft E).map
      (JamesFilteredPowers.Juxtaposition.suspensionComparison P (object n)).inv)).mp
    rw [Preadditive.nsmul_comp]
    exact eq
  · intro k hk hki l r cond
    obtain ⟨w,hw⟩ := short_vectors A hk hki r cond
    refine ⟨w,fun j hj => (hw j hj).1,?_⟩
    let J := {j : Index p k // j.val.1.length ≤ r}
    have eq : (fun j : J => connecting A k hk hki (family A k j.val)) =
        fun j => ∑ z ∈ (w j.val).support, (w j.val z).val • family A (k-1) z :=
      funext fun j => (hw j.val j.property).2
    rw [← eq]
    exact hb k hk hki J (fun j => family A k j.val)

end IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProducts

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProducts
open JamesPowerLowering.Integral JamesPowerLowering.Integral.Product
open JamesPowerColumns.Cells JamesPowerColumns.Cells.Sequence
open TriangleSpec TheoriesSpec ModOperationsSpec MilnorSpec JamesFiniteProductsSpec
open JamesFilteredPowers.Juxtaposition
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory.Limits BraidedCategory
section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] {E : C} [MonObj E] {S : ℤ → C}
    {X Y X' Y' Z : C}

lemma cross_map (x : X ⟶ X') (y : Y ⟶ Y') :
    ((E ◁ x) ⊗ₘ (E ◁ y)) ≫ homCross E X' Y' =
      homCross E X Y ≫ E ◁ (x ⊗ₘ y) := by
  have h := tensorμ_natural (𝟙 E) x (𝟙 E) y
  simp only [tensorHom_id, id_whiskerRight, id_tensorHom] at h
  rw [homCross,homCross,← Category.assoc,h,Category.assoc,whisker_exchange,Category.assoc]

lemma line_unit_ne {p : ℕ} [Fact p.Prime] (dual : Duality E S (field.{0} p))
    (j : ℤ) (i : S j ≅ X) : MonObj.one (X := E) ▷ X ≠ 0 := by
  intro h
  obtain ⟨e,_⟩ := dual.2 j
  have hz : S j ◁ MonObj.one (X := E) = 0 := by
    apply (cancel_epi (β_ _ _).hom).mp
    rw [← braiding_naturality_left,comp_zero]
    have t := whisker_exchange (MonObj.one (X := E)) i.hom
    rw [h,comp_zero] at t
    rw [zero_of_comp_mono _ t.symm,zero_comp]
  have all (x : S j ⟶ S j ⊗ E) : x = 0 := by
    rw [← RightBasis.onGenerator x,hz,zero_comp,comp_zero]
  have r := congrArg e (all (e.symm 1))
  rw [AddEquiv.apply_symm_apply,map_zero] at r
  exact one_ne_zero r

lemma unit_cross (x : X ⟶ X') (y : Y ⟶ Y') :
    ((MonObj.one (X := E) ⊗ₘ x) ⊗ₘ (MonObj.one (X := E) ⊗ₘ y)) ≫ homCross E X' Y' =
      tensorμ _ _ _ _ ≫ (((λ_ _).hom ≫ MonObj.one (X := E)) ⊗ₘ (x ⊗ₘ y)) := by
  rw [homCross,← Category.assoc,tensorμ_natural,Category.assoc,← tensorHom_id,
    tensorHom_comp_tensorHom,Category.comp_id,MonObj.one_mul_hom]

variable {p : ℕ} [Fact p.Prime] (dual : Duality E S (field.{0} p))
include dual
lemma line_gen (j : ℤ) (e : S j ≅ X) {x : S j ⟶ E ⊗ X}
    (hx : x ≠ 0) (y : S j ⟶ E ⊗ X) : ∃ a : ℕ, y = a • x := by
  let r : E ⊗ X ≅ S j ⊗ E := (tensorLeft E).mapIso e.symm ≪≫ β_ _ _
  let c := (homPost (S j) r).trans ((dual.2 j).choose.trans AddEquiv.ulift)
  have h := (map_ne_zero_iff _ c.injective).mpr hx
  refine ⟨(c y / c x).val,c.injective ?_⟩
  rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ h]

variable [∀ Y : C, (tensorLeft Y).Additive] [∀ Y : C, (tensorRight Y).Additive]

lemma cross_ne (i j : ℤ) (a : S i ≅ X) (b : S j ≅ Y) (c : S (i+j) ≅ X ⊗ Y)
    {x : S i ⟶ E ⊗ X} {y : S j ⟶ E ⊗ Y} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x ⊗ₘ y) ≫ homCross E X Y ≠ 0 := by
  intro h
  let u := MonObj.one (X := E)
  let z := (λ_ (S i)).inv ≫ (u ⊗ₘ a.hom)
  let w := (λ_ (S j)).inv ≫ (u ⊗ₘ b.hom)
  have hz : (z ⊗ₘ w) ≫ homCross E X Y = 0 := by
    obtain ⟨l,hl⟩ := line_gen dual i a hx z
    obtain ⟨k,hk⟩ := line_gen dual j b hy w
    rw [hl,hk,MonoidalCategory.tensorHom_def,Category.assoc]
    change (tensorRight (S j)).map (l • x) ≫ (tensorLeft (E ⊗ X)).map (k • y) ≫
      homCross E X Y = 0
    rw [Functor.map_nsmul,Functor.map_nsmul,Preadditive.nsmul_comp,Preadditive.nsmul_comp,
      Preadditive.comp_nsmul,← Category.assoc]
    rw [MonoidalCategory.tensorHom_def] at h
    change ((tensorRight (S j)).map x ≫ (tensorLeft (E ⊗ X)).map y) ≫ homCross E X Y = 0 at h
    simp only [h,smul_zero]
  unfold z w at hz
  rw [← tensorHom_comp_tensorHom,Category.assoc,unit_cross] at hz
  have h₁ := zero_of_epi_comp _ hz
  have h₂ := congrArg (fun t => tensorδ (𝟙_ C) (S i) (𝟙_ C) (S j) ≫ t) h₁
  simp only [tensorδ_tensorμ_assoc,comp_zero] at h₂
  have eq : (((λ_ (𝟙_ C)).hom ≫ u) ⊗ₘ (a.hom ⊗ₘ b.hom)) =
      ((λ_ (𝟙_ C)).hom ⊗ₘ (a.hom ⊗ₘ b.hom)) ≫ (u ▷ (X ⊗ Y)) := by
    rw [← tensorHom_id,tensorHom_comp_tensorHom,Category.comp_id]
  rw [eq] at h₂
  exact line_unit_ne dual _ c (zero_of_epi_comp _ h₂)
end

section
variable {p n d q s : ℕ} [hp : Fact p.Prime] (P : Presentation.{0}) [Preadditive Ho.{0}]
  (R : ConvenientSpectrum.{0}) (S : ℤ → Ho.{0})
  (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
  (nat : ∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x))

open JamesPowerLowering
abbrev ground (n d : ℕ) := P.comparison.functor.obj (L.obj (A n d))
abbrev layer (n d : ℕ) := P.comparison.functor.obj (V n d)
abbrev ball (n d : ℕ) := P.comparison.functor.obj (cellSphere n d)
def outMap (n d : ℕ) : ground P n d ⟶ powers.Y n :=
  P.comparison.functor.map (toZero n d ≫ (comparisonZero n (powerCG n)).hom) ≫
    (JamesFilteredPowers.Juxtaposition.suspensionComparison P (object n)).hom
def layerMap (n d : ℕ) : ground P n d ⟶ layer P n d :=
  P.comparison.functor.map (L.map (convenientCofiberInclusion (arrow n d)))
def chainMap (hn : 0 < n) (d : ℕ) (f : Co) : ball P n d ⟶ layer P n d :=
  P.comparison.functor.map (chain (orientedLeg hn d) f)

include nat in
lemma free_iff (hn : 0 < n) (hq : degreeAt n 0 d = (q:ℤ)) (f : Co) :
    letI := P.derived
    let E := underlying P R
    ∀ x, FreeLift P R S π n d q f x ↔
    ∃ (v : S q ⟶ E ⊗ ball P n d) (b : S q ⟶ E ⊗ ground P n d),
      v ≠ 0 ∧ b ≫ E ◁ layerMap P n d = v ≫ E ◁ chainMap P hn d f ∧
      b ≫ E ◁ outMap P n d = x := by
  let := P.derived
  intro E x
  let a := atDegree P R 0 n S π hq
  let t := (tensorLeft E).mapIso (JamesFilteredPowers.Juxtaposition.suspensionComparison P (object n))
  have first (v : line P R 0 n d) (b : H P R 0 n d d) :
      quotient P R 0 n d d b = (value P R 0 n d).map (chain (orientedLeg hn d) f) v ↔
      a _ b ≫ E ◁ layerMap P n d = a _ v ≫ E ◁ chainMap P hn d f := by
    rw [← (a (V n d)).injective.eq_iff]
    exact iff_of_eq (congrArg₂ Eq (atDegree_map P R 0 n S π nat hq _ b)
      (atDegree_map P R 0 n S π nat hq _ v))
  have last (b : H P R 0 n d d) :
      finishAt P R 0 n S π hq (comparisonZero n (powerCG n))
        ((value P R 0 n d).map (toZero n d) b) = x ≫ t.inv ↔
      a _ b ≫ E ◁ outMap P n d = x := by
    rw [finishAt_map P R 0 n S π nat,← cancel_mono t.hom,Category.assoc,Category.assoc x,Iso.inv_hom_id,Category.comp_id,
      outMap,MonoidalCategory.whiskerLeft_comp]
    rfl
  constructor
  · rintro ⟨_,_,v,b,hv,hb,hx⟩
    exact ⟨a _ v,a _ b,(map_ne_zero_iff _ (a _).injective).mpr hv,
      (first v b).mp hb,(last b).mp hx⟩
  · rintro ⟨v,b,hv,hb,hx⟩
    obtain ⟨v,rfl⟩ := (a (cellSphere n d)).surjective v
    obtain ⟨b,rfl⟩ := (a (L.obj (A n d))).surjective b
    exact ⟨hn,hq,v,b,(map_ne_zero_iff _ (a _).injective).mp hv,
      (first v b).mpr hb,(last b).mpr hx⟩

def Diagrams (N D n d : ℕ) (hN : 0 < N) (hn : 0 < n) (f g z : Co) : Prop :=
  letI := P.derived
  ∃ (a : ground P N D ⊗ ground P n d ⟶ ground P (N+n) (D+d))
    (b : layer P N D ⊗ layer P n d ⟶ layer P (N+n) (D+d))
    (c : ball P N D ⊗ ball P n d ≅ ball P (N+n) (D+d)),
    (outMap P N D ⊗ₘ outMap P n d) ≫ freeProduct P N n = a ≫ outMap P (N+n) (D+d) ∧
    (layerMap P N D ⊗ₘ layerMap P n d) ≫ b = a ≫ layerMap P (N+n) (D+d) ∧
    (chainMap P hN D f ⊗ₘ chainMap P hn d g) ≫ b =
      c.hom ≫ chainMap P (Nat.add_pos_left hN n) (D+d) z

lemma square {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] {E : C} [MonObj E] {X Y Z X' Y' Z' A B : C}
    (x : A ⟶ E ⊗ X) (y : B ⟶ E ⊗ Y)
    (u : X ⟶ X') (v : Y ⟶ Y') (a : X ⊗ Y ⟶ Z) (b : X' ⊗ Y' ⟶ Z') (w : Z ⟶ Z')
    (h : (u ⊗ₘ v) ≫ b = a ≫ w) :
    ((x ≫ E ◁ u) ⊗ₘ (y ≫ E ◁ v)) ≫ homCross E _ _ ≫ E ◁ b =
      (x ⊗ₘ y) ≫ homCross E _ _ ≫ E ◁ a ≫ E ◁ w := by
  rw [← tensorHom_comp_tensorHom,Category.assoc,← Category.assoc _ (homCross E X' Y'),
    cross_map,Category.assoc,← MonoidalCategory.whiskerLeft_comp,h,MonoidalCategory.whiskerLeft_comp]

include nat in
theorem product_lift {N D Q : ℕ} (hN : 0 < N) (hn : 0 < n)
    (hQ : degreeAt N 0 D = (Q:ℤ)) (hq : degreeAt n 0 d = (q:ℤ))
    {f g z : Co} (diag : Diagrams P N D n d hN hn f g z) :
    letI := P.derived
    letI := P.braiding
    let E := underlying P R
    ∀ [MonObj E], Duality E S (field.{0} p) → ∀ (m : Join S) x y,
    FreeLift P R S π N D Q f x → FreeLift P R S π n d q g y →
    FreeLift P R S π (N+n) (D+d) (Q+q) z
      ((m Q q).hom ≫ (x ⊗ₘ y) ≫ homCross E _ _ ≫ E ◁ freeProduct P N n) := by
  let := P.derived
  let := P.braiding
  let left := (shifts P S π nat).2
  let := RightBasis.coproducts.{0}
  let : HasCoproducts.{0} Ho.{0} := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence P.comparison.inverse
  let adj := RightBasis.leftAdjoints P
  let right (Y : Ho.{0}) := RightBasis.additiveTensor (tensorRight Y)
  intro E M dual m x y hx hy
  obtain ⟨a,b,c,ha,hb,hc⟩ := diag
  obtain ⟨u,r,hu,hr,rfl⟩ := (free_iff P R S π nat hN hQ f x).mp hx
  obtain ⟨v,t,hv,ht,rfl⟩ := (free_iff P R S π nat hn hq g y).mp hy
  have hs : degreeAt (N+n) 0 (D+d) = ↑(Q+q : ℕ) := by unfold degreeAt at *; omega
  apply (free_iff P R S π nat (Nat.add_pos_left hN n) hs z _).mpr
  refine ⟨(m Q q).hom ≫ (u ⊗ₘ v) ≫ homCross E _ _ ≫ E ◁ c.hom,
    (m Q q).hom ≫ (r ⊗ₘ t) ≫ homCross E _ _ ≫ E ◁ a,?_,?_,?_⟩
  · have sph {i k j : ℕ} (e : degreeAt i 0 k = (j:ℤ)) : S j ≅ ball P i k :=
      eqToIso (congrArg S (show (j:ℤ) = 2*i-k by unfold degreeAt at e; omega)) ≪≫
        (ModOperations.Coefficients.identifySphere P S π nat _).some.symm
    let l := eqToIso (congrArg S (Nat.cast_add (R := ℤ) Q q).symm) ≪≫
      m Q q ≪≫ (sph hQ ⊗ᵢ sph hq)
    intro hz
    have hh := zero_of_epi_comp (m Q q).hom hz
    rw [← Category.assoc] at hh
    exact cross_ne dual _ _ (sph hQ) (sph hq) l hu hv (zero_of_comp_mono (E ◁ c.hom) hh)
  · simp only [Category.assoc]
    rw [← square r t _ _ _ _ _ hb,hr,ht,square u v _ _ _ _ _ hc]
  · simp only [Category.assoc]
    rw [square r t _ _ _ _ _ ha]
end

def LetterDiagrams : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Presentation.{0}) (l : Letter), Good l →
  ∀ (n d : ℕ) (f : Co) (hN : 0 < wt p l) (hn : 0 < n),
    Diagrams P (wt p l) (width p l) n d hN hn (cochain p [l]) f (prepend p l f)

theorem result_of_diagrams (hD : LetterDiagrams) : JamesFiniteProductsSpec.result := by
  intro p hp P add
  let := P.derived
  let := P.braiding
  intro hF E M comm S π u m a nat prod dual pres i hi h
  let R := OrthogonalSpec.restrict (EMSpec.HSp hF)
  apply assemble P R S π nat u m hi h dual
  intro l hl n d q f hf x y hx hy
  obtain ⟨hN,_,hQ,_⟩ := letter_data (p := p) l hl
  obtain ⟨hn,hq,_⟩ := id hy
  exact product_lift P R S π nat hN hn hQ hq (hD p P l hl n d f hN hn) dual m x y hx
    hy


open Bar JamesPowerLowering
attribute [local instance] addStable wordsFin wordsType
variable {p N D n d : ℕ}
def concatenate (a : WordsAt N D) (b : WordsAt n d) : WordsAt (N+n) (D+d) :=
  ⟨a.val ++ b.val,fun x hx => (List.mem_append.mp hx).elim (a.property.1 x) (b.property.1 x),
    by rw [List.sum_append,a.property.2.1,b.property.2.1],
    by rw [List.length_append,a.property.2.2,b.property.2.2]⟩

def cutZ (N D : ℕ) (f g : Co) : Co := fun w =>
  if (w.take D).sum = N then f (w.take D) * g (w.drop D) else 0

lemma cutZ_prepend (p : ℕ) (l : Letter) (hl : Good l) (f : Co) :
    cutZ (wt p l) (width p l) (cochain p [l]) f = prepend p l f := by
  have a (i : ℕ) : cutZ (p^(i+1)) 1 (atom p i Integral.empty) f = atom p i f := by
    funext w
    cases w <;> simp [cutZ,atom,Integral.empty] <;> grind
  have b (i : ℕ) : cutZ (p^(i+1)) 2 (pair p i Integral.empty) f = pair p i f := by
    funext w
    rcases w with _|⟨x,_|⟨y,w⟩⟩ <;> simp [cutZ,Integral.pair,Integral.empty,divCoeff] <;>
      grind
  cases l with
  | pad =>
    have t := b 0
    rw [show p^(0+1) = p by simp] at t
    exact t
  | ext i => exact a i
  | poly i =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < i from hl).ne'
    simp only [cochain,List.foldr_cons,List.foldr_nil,prepend,Cartan.letter,wt,width,Nat.succ_sub_one]
    split
    · exact a i
    · exact b (i+1)

lemma sum_concat {M : Type*} [AddCommGroup M] (f g : Co)
    (u : WordsAt (N+n) (D+d) → M) :
    ∑ a : WordsAt N D, ∑ b : WordsAt n d, (f a.val * g b.val) • u (concatenate a b) =
      ∑ w : WordsAt (N+n) (D+d), cutZ N D f g w.val • u w := by
  let j : WordsAt N D × WordsAt n d → WordsAt (N+n) (D+d) := fun z => concatenate z.1 z.2
  have left (a : WordsAt N D) (b : WordsAt n d) : (j (a,b)).val.take D = a.val := by
    change (a.val ++ b.val).take D = _
    exact (congrArg (fun t => (a.val ++ b.val).take t) a.property.2.2.symm).trans (List.take_left)
  have right (a : WordsAt N D) (b : WordsAt n d) : (j (a,b)).val.drop D = b.val := by
    change (a.val ++ b.val).drop D = _
    exact (congrArg (fun t => (a.val ++ b.val).drop t) a.property.2.2.symm).trans (List.drop_left)
  have inj : Function.Injective j := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    exact Prod.ext (Subtype.ext (by rw [← left a b,h,left]))
      (Subtype.ext (by rw [← right a b,h,right]))
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_of_injective j inj
  · intro w hw
    have h : (w.val.take D).sum ≠ N := by
      intro e
      obtain ⟨x,y⟩ := Product.parts w.property e
      exact hw ⟨(⟨_,x⟩,⟨_,y⟩),Subtype.ext (List.take_append_drop D w.val)⟩
    simp [cutZ,h]
  · rintro ⟨a,b⟩
    rw [cutZ,left,right,a.property.2.1,ite_eq_left rfl]

def CellDiagrams (P : Presentation.{0}) (N D n d : ℕ) (hN : 0 < N) (hn : 0 < n) : Prop :=
  letI := P.derived
  let C := P.comparison.functor
  ∃ (a : ground P N D ⊗ ground P n d ⟶ ground P (N+n) (D+d))
    (b : layer P N D ⊗ layer P n d ⟶ layer P (N+n) (D+d))
    (c : ball P N D ⊗ ball P n d ≅ ball P (N+n) (D+d)),
    (outMap P N D ⊗ₘ outMap P n d) ≫ freeProduct P N n = a ≫ outMap P (N+n) (D+d) ∧
    (layerMap P N D ⊗ₘ layerMap P n d) ≫ b = a ≫ layerMap P (N+n) (D+d) ∧
    ∀ v w, (C.map (orientedLeg hN D v) ⊗ₘ C.map (orientedLeg hn d w)) ≫ b =
      c.hom ≫ C.map (orientedLeg (Nat.add_pos_left hN n) (D+d) (concatenate v w))

lemma bilinear_sum {C : Type 1} [Category.{1} C] [Preadditive C] [MonoidalCategory C]
    [∀ Y : C, (tensorLeft Y).Additive] [∀ Y : C, (tensorRight Y).Additive]
    {X Y X' Y' Z W : C} (f g : Co)
    (i : WordsAt N D → (X ⟶ X')) (j : WordsAt n d → (Y ⟶ Y'))
    (k : WordsAt (N+n) (D+d) → (Z ⟶ W)) (b : X' ⊗ Y' ⟶ W) (c : X ⊗ Y ⟶ Z)
    (e : ∀ v w, (i v ⊗ₘ j w) ≫ b = c ≫ k (concatenate v w)) :
    ((∑ v, f v.val • i v) ⊗ₘ (∑ w, g w.val • j w)) ≫ b =
      c ≫ (∑ u, cutZ N D f g u.val • k u) := by
  rw [MonoidalCategory.tensorHom_def]
  simp only [MonoidalCategory.tensorHom_def] at e
  change ((tensorRight Y).map (∑ v, f v.val • i v) ≫
    (tensorLeft X').map (∑ w, g w.val • j w)) ≫ b = _
  rw [Functor.map_sum,Functor.map_sum,← sum_concat f g k,Preadditive.sum_comp,
    Preadditive.sum_comp,Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Preadditive.comp_sum,Preadditive.sum_comp,Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Functor.map_zsmul,Functor.map_zsmul,Preadditive.zsmul_comp,Preadditive.comp_zsmul,
    Preadditive.zsmul_comp,Preadditive.zsmul_comp,smul_smul,Preadditive.comp_zsmul]
  exact congrArg (fun t => (f v.val * g w.val) • t) (e v w)

theorem cell_chains (P : Presentation.{0}) (hN : 0 < N) (hn : 0 < n)
    (h : CellDiagrams P N D n d hN hn) (f g : Co) :
    Diagrams P N D n d hN hn f g (cutZ N D f g) := by
  let := P.derived
  let := P.braiding
  let := RightBasis.coproducts.{0}
  let : HasCoproducts.{0} Ho.{0} := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence P.comparison.inverse
  let := Preadditive.ofFullyFaithful P.comparison.fullyFaithfulInverse
  let adj := RightBasis.leftAdjoints P
  let right (Y : Ho.{0}) := RightBasis.additiveTensor (tensorRight Y)
  let adjL (Y : Ho.{0}) : (tensorLeft Y).IsLeftAdjoint :=
    ((Adjunction.ofIsLeftAdjoint (tensorRight Y)).ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight Y).symm).isLeftAdjoint
  let left (Y : Ho.{0}) := RightBasis.additiveTensor (tensorLeft Y)
  let : HasFiniteCoproducts stableCategory.{0} := hasFiniteCoproducts_of_hasCoproducts _
  let : HasZeroObject stableCategory.{0} := Preadditive.hasZeroObject_of_hasCoproduct.{0} _
  let : HasBinaryBiproducts stableCategory.{0} := HasBinaryBiproducts.of_hasBinaryCoproducts
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts P.comparison.functor
  let := Functor.additive_of_preservesBinaryBiproducts P.comparison.functor
  obtain ⟨a,b,c,ha,hb,hc⟩ := h
  refine ⟨a,b,c,ha,hb,?_⟩
  simp only [chainMap,chain,Functor.map_sum,Functor.map_zsmul]
  exact bilinear_sum f g _ _ _ b c.hom hc

theorem result_of_cells (h : ∀ (P : Presentation.{0}) (N D n d : ℕ)
    (hN : 0 < N) (hn : 0 < n), CellDiagrams P N D n d hN hn) : JamesFiniteProductsSpec.result := by
  apply result_of_diagrams
  intro p hp P l hl n d f hN hn
  rw [← cutZ_prepend p l hl f]
  exact cell_chains P hN hn (h P _ _ _ _ hN hn) _ _
end IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProducts

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProducts
open JamesPowerLowering JamesPowerLowering.Integral
open JamesPowerColumns JamesPowerColumns.Cells JamesPowerColumns.Cells.Sequence
open TriangleSpec TheoriesSpec OrthogonalSpec OrthogonalComparison Exactness
open JamesFilteredPowers.Juxtaposition
open scoped Enriched
open private smashQ from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

abbrev Space := Spaces.Objects.{0}
abbrev F (A : Space) := Enriched.F A 0
abbrev Y (A : Space) := orthQ.obj (F A)
abbrev fm {A B : Space} (f : BasedMap A.val B.val) : F A ⟶ F B :=
  (Enriched.freeFunctor 0).map (show A ⟶ B from f)
abbrev push {A B : Space} (f : BasedMap A.val B.val) : Y A ⟶ Y B :=
  orthQ.map (fm (A := A) (B := B) f)

variable (P : Presentation.{0}) {X Z W X' Z' W' : Space}

abbrev cmp (X : Space) := JamesFilteredPowers.Juxtaposition.suspensionComparison P X

def incFree (X : Space) : Sequential.suspensionSpectrumOf X ⟶ restrict (F X) :=
  (Equiv.ofBijective _ (Enriched.seqZero X (restrict (F X)))).symm (Enriched.generator X 0)

lemma inc_gen (X : Space) : (incFree X).hom.level 0 = Enriched.generator X 0 :=
  (Equiv.ofBijective _ (Enriched.seqZero X (restrict (F X)))).apply_symm_apply _

lemma cmp_nat (f : BasedMap X.val Z.val) :
    P.comparison.functor.map (fmap (X := X) (Y := Z) f) ≫ (cmp P Z).hom =
      (cmp P X).hom ≫ push (A := X) (B := Z) f := by
  let g := fm (A := X) (B := Z) f
  have sq : freeMap (X := X) (Y := Z) f ≫ incFree Z = incFree X ≫ restriction.map g := by
    apply (Enriched.seqZero X _).injective
    apply BasedMap.ext
    intro x
    exact (congrArg (fun a : BasedMap Z.val _ => a (f x)) (inc_gen Z)).trans
      (congrArg (fun a : BasedMap X.val _ => g.level 0 (a x)) (inc_gen X)).symm
  let J := EMAssembly.image P
  change J.map _ ≫ J.map (incFree Z) ≫ _ = (J.map (incFree X) ≫ _) ≫ _
  erw [← Category.assoc,← Functor.map_comp,sq,Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg (J.map (incFree X) ≫ ·) ((EMAssembly.represents P).hom.naturality g)

def box (X Z : Space) :
    letI := P.strict
    F X ⊗ F Z ≅ F (Convolution.spaceSmash X Z) :=
  letI := P.strict
  Convolution.freeIso (P.d (F X) (F Z))

def strict (X Z W : Space) (b : PairMap X.val Z.val W.val) :
    letI := P.strict
    F X ⊗ F Z ⟶ F W :=
  letI := P.strict
  (box P X Z).hom ≫ fm (A := Convolution.spaceSmash X Z) (B := W) b.smashMap

lemma strict_gen (X Z W : Space) (b : PairMap X.val Z.val W.val) (x : X.val) (z : Z.val) :
    letI := P.strict
    (show Map _ _ from strict P X Z W b).level 0 ((P.d (F X) (F Z)).p 0 0
      (Enriched.generator X 0 x) (Enriched.generator Z 0 z)) =
    Enriched.generator W 0 (b.val x z) := by
  let := P.strict
  let h := (fm (A := Convolution.spaceSmash X Z) (B := W) b.smashMap).level 0
  refine (congrArg h (Convolution.liftP (P.d (F X) (F Z)) (Convolution.freePair X Z 0 0)
    0 0 (Enriched.generator X 0 x) (Enriched.generator Z 0 z))).trans ?_
  change h (Enriched.cell (Convolution.spaceSmash X Z) (directSum (unit 0) (unit 0))
    (SpaceBridge.smashPoint _ _ x z)) = _
  rw [Convolution.dsUnit]
  rfl

def derived (X Z W : Space) (b : PairMap X.val Z.val W.val) :
    letI := P.derived
    Y X ⊗ Y Z ⟶ Y W :=
  letI := P.derived
  letI := P.strict
  derivedToStrict P (F X) (F Z) ≫ orthQ.map (strict P X Z W b)

lemma derived_nat (f : BasedMap X.val X'.val) (g : BasedMap Z.val Z'.val)
    (h : BasedMap W.val W'.val) (b : PairMap X.val Z.val W.val) (b' : PairMap X'.val Z'.val W'.val)
    (e : ∀ x z, b'.val (f x) (g z) = h (b.val x z)) :
    letI := P.derived
    (push (A := X) (B := X') f ⊗ₘ push (A := Z) (B := Z') g) ≫ derived P X' Z' W' b' =
      derived P X Z W b ≫ push (A := W) (B := W') h := by
  let := P.derived
  let := P.strict
  let u := fm (A := X) (B := X') f
  let v := fm (A := Z) (B := Z') g
  let w := fm (A := W) (B := W') h
  have sq : (u ⊗ₘ v) ≫ strict P X' Z' W' b' = strict P X Z W b ≫ w := by
    apply (cancel_epi (box P X Z).inv).mp
    apply Enriched.freeEquiv.injective
    apply BasedMap.ext
    intro y
    obtain ⟨⟨x,z⟩,rfl⟩ := (smashQ X.val Z.val).surjective y
    have gen : (show Map _ _ from (box P X Z).inv).level 0
        (Enriched.generator (Convolution.spaceSmash X Z) 0 (SpaceBridge.smashPoint _ _ x z)) =
        (P.d (F X) (F Z)).p 0 0 (Enriched.generator X 0 x) (Enriched.generator Z 0 z) :=
      (F X ⊗ F Z).property.identity 0 _
    let r := (show Map _ _ from strict P X' Z' W' b').level 0
    let t := (show Map _ _ from strict P X Z W b).level 0
    let a := (show Map _ _ from u ⊗ₘ v).level 0
    refine (congrArg (fun p => r (a p)) gen).trans ?_
    refine (congrArg r (P.maps u v 0 0 _ _)).trans ?_
    refine (strict_gen P X' Z' W' b' (f x) (g z)).trans ?_
    rw [e]
    exact (congrArg (fun p => w.level 0 (t p)) gen |>.trans
      (congrArg (w.level 0) (strict_gen P X Z W b x z))).symm
  rw [derived,derived,← Category.assoc,compare_natural P u v,Category.assoc,Category.assoc,
    ← Functor.map_comp,sq,Functor.map_comp]

open Degrees
abbrev rObj := Degrees.rel

def stagePair (n m d e : ℕ) :
    PairMap (stageObj n d).val (stageObj m e).val (stageObj (n+m) (d+e)).val :=
  stages n m le_rfl

def powerPair (n m : ℕ) : PairMap (object n).val (object m).val (object (n+m)).val :=
  ⟨JamesFilteredPowers.Juxtaposition.product,product_continuous (powerCG n) (powerCG m),
    fun _ => product_base (.inl rfl),fun _ => product_base (.inr rfl)⟩

lemma terminal_fmap (n d : ℕ) :
    toZero n d ≫ (comparisonZero n (powerCG n)).hom =
      fmap (X := stageObj n d) (Y := object n) (terminal n d) := by
  induction d with
  | zero =>
    rw [toZero,Category.id_comp]
    exact (fmapComp (A := stageObj n 0) (X := ⟨Cube.Cone n,Cube.coneCG n⟩)
      (Y := object n) (toCone n 0) (Cube.comparison n)).symm
  | succ d ih =>
    rw [toZero,Category.assoc,ih]
    have eq : (terminal n d).comp (stepMap n d) = terminal n (d+1) := by
      apply BasedMap.ext
      intro x
      exact congrArg (Cube.comparison n) (toCone_stageMap n (Nat.le_succ d) x)
    exact (fmapComp (A := stageObj n (d+1)) (X := stageObj n d) (Y := object n)
      (stepMap n d) (terminal n d)).symm.trans (congrArg
        (fmap (X := stageObj n (d+1)) (Y := object n)) eq)

lemma out_eq (n d : ℕ) :
    outMap P n d = (cmp P (stageObj n d)).hom ≫
      push (A := stageObj n d) (B := object n) (terminal n d) := by
  rw [outMap,terminal_fmap]
  exact cmp_nat P (X := stageObj n d) (Z := object n) (terminal n d)

def layerIso (n d : ℕ) : layer P n d ≅ Y (rel n d) :=
  P.comparison.functor.mapIso (changeCell n d).symm ≪≫ cmp P (rel n d)

lemma layer_eq (n d : ℕ) :
    layerMap P n d ≫ (layerIso P n d).hom = (cmp P (stageObj n d)).hom ≫
      push (A := stageObj n d) (B := rel n d) (coneInclusion (stepMap n d)) := by
  let j := coneInclusion (stepMap n d)
  have inc : freeMap (X := stageObj n d) (Y := rel n d) j ≫
      (coneIso n d).hom = convenientCofiberInclusion (arrow n d) := by
    apply ObjectProperty.hom_ext
    exact Triangles.free_ext (fun _ => rfl)
  rw [← cmp_nat P (X := stageObj n d) (Z := rel n d),layerMap,← inc,
    Functor.map_comp,Functor.map_comp,Category.assoc]
  change _ ≫ P.comparison.functor.map (changeCell n d).hom ≫
    P.comparison.functor.map (changeCell n d).inv ≫ _ = _
  rw [← Category.assoc (P.comparison.functor.map (changeCell n d).hom),← Functor.map_comp,
    Iso.hom_inv_id,CategoryTheory.Functor.map_id,Category.id_comp]

def groundProduct (n m d e : ℕ) :
    letI := P.derived
    ground P n d ⊗ ground P m e ⟶ ground P (n+m) (d+e) :=
  letI := P.derived
  ((cmp P (stageObj n d)).hom ⊗ₘ (cmp P (stageObj m e)).hom) ≫
    derived P _ _ _ (stagePair n m d e) ≫ (cmp P (stageObj (n+m) (d+e))).inv

def layerProduct (n m d e : ℕ) :
    letI := P.derived
    layer P n d ⊗ layer P m e ⟶ layer P (n+m) (d+e) :=
  letI := P.derived
  ((layerIso P n d).hom ⊗ₘ (layerIso P m e).hom) ≫
    derived P (rel n d) (rel m e) (rel (n+m) (d+e)) (relativeProduct n m d e) ≫
      (layerIso P (n+m) (d+e)).inv

lemma out_square (n m d e : ℕ) :
    letI := P.derived
    (outMap P n d ⊗ₘ outMap P m e) ≫ freeProduct P n m =
      groundProduct P n m d e ≫ outMap P (n+m) (d+e) := by
  let := P.derived
  rw [out_eq,out_eq,out_eq,← tensorHom_comp_tensorHom,Category.assoc,
    groundProduct,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]
  exact congrArg (_ ≫ ·) (derived_nat P (X := stageObj n d) (Z := stageObj m e)
    (W := stageObj (n+m) (d+e)) (X' := object n) (Z' := object m) (W' := object (n+m))
    _ _ _ (stagePair n m d e) (powerPair n m) (fun x y => (terminal_product le_rfl x y).symm))

lemma layer_square (n m d e : ℕ) :
    letI := P.derived
    (layerMap P n d ⊗ₘ layerMap P m e) ≫ layerProduct P n m d e =
      groundProduct P n m d e ≫ layerMap P (n+m) (d+e) := by
  let := P.derived
  apply (cancel_mono (layerIso P (n+m) (d+e)).hom).mp
  rw [layerProduct,Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id,
    Category.comp_id,← Category.assoc,tensorHom_comp_tensorHom,layer_eq,layer_eq,
    ← tensorHom_comp_tensorHom,Category.assoc,Category.assoc,layer_eq,
    groundProduct,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]
  exact congrArg (_ ≫ ·) (derived_nat P (X := stageObj n d) (Z := stageObj m e)
    (W := stageObj (n+m) (d+e)) (X' := rel n d) (Z' := rel m e) (W' := rel (n+m) (d+e))
    _ _ _ (stagePair n m d e) (relativeProduct n m d e) relativeProduct_inclusion)

open Degrees.Charts HomotopicalAlgebra
open private sphereStageCW from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
lemma sphere_cof (n d : ℕ) :
    letI := P.model
    IsCofibrant (F (S n d)) := by
  let := P.model
  have e (k : ℕ) : (Additivity.sphere k).val = (sphereStageCW.{0} k).toBasedSpace := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg suspension ih
  have h : Nonempty (Spaces.basedCells (S n d).val) := by
    rw [show (S n d).val = _ from e (2*n-d)]
    let W := sphereStageCW.{0} (2*n-d)
    let : T2Space W.toBasedSpace := W.hausdorff
    exact EMLetters.cells_of_vertex W.toBasedSpace ⟨W.cells,W.pointCell⟩
  exact EMAssembly.freeCof P ⟨_,(S n d).property,h⟩

def sourceProduct (X Z : Space) :
    letI := P.derived
    Y X ⊗ Y Z ⟶ Y (Convolution.spaceSmash X Z) :=
  letI := P.derived
  letI := P.strict
  derivedToStrict P (F X) (F Z) ≫ orthQ.map (box P X Z).hom

lemma source_iso (n m d e : ℕ) :
    letI := P.derived
    IsIso (sourceProduct P (S n d) (S m e)) := by
  let := P.model
  let := P.strict
  let := P.closedCof
  let := P.derived
  let := P.descent
  let A := F (S n d)
  let B := F (S m e)
  let Q : CofibrantObject _ := ⟨A,sphere_cof P n d⟩
  let R : CofibrantObject _ := ⟨B,sphere_cof P m e⟩
  have h := compare_on_cofibrant P Q R (𝟙 A) (𝟙 B)
  erw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,id_tensorHom_id,Category.id_comp,id_tensorHom_id,CategoryTheory.Functor.map_id,Category.comp_id] at h
  unfold sourceProduct
  rw [h]
  infer_instance

def actual {n : ℕ} (hn : 0 < n) (d : ℕ) (v : WordsAt n d) :
    BasedMap (S n d).val (relativeStage n d) :=
  (comparisonMap n d).comp (includeCell (orientedFrame hn d) v)

def domainIso {n d : ℕ} (v : WordsAt n d) :
    ball P n d ≅ Y (S n d) :=
  P.comparison.functor.mapIso (Charts.source v) ≪≫ cmp P (S n d)

lemma actual_eq {n d : ℕ} (hn : 0 < n) (v : WordsAt n d) :
    P.comparison.functor.map (orientedLeg hn d v) ≫ (layerIso P n d).hom =
      (domainIso P v).hom ≫ push (A := S n d) (B := rel n d) (actual hn d v) := by
  rw [domainIso,Iso.trans_hom,Category.assoc,← cmp_nat P (X := S n d) (Z := rel n d)]
  unfold orientedLeg vertex inc layerIso actual
  rw [fmapComp (A := S n d) (X := modelObj n d) (Y := rel n d)]
  simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Functor.map_comp,Category.assoc]
  erw [← Category.assoc (P.comparison.functor.map (changeCell n d).hom),← Functor.map_comp,
    Iso.hom_inv_id,CategoryTheory.Functor.map_id,Category.id_comp]
  rfl

def universalPair (X Z : Space) : PairMap X.val Z.val (Convolution.spaceSmash X Z).val where
  val x z := SpaceBridge.smashPoint _ _ x z
  cont := (smashQ X.val Z.val).continuous
  left _ := Quot.sound ⟨Or.inl rfl,Or.inl rfl⟩
  right _ := Quot.sound ⟨Or.inr rfl,Or.inl rfl⟩

lemma derived_universal (X Z : Space) :
    letI := P.derived
    derived P X Z _ (universalPair X Z) = sourceProduct P X Z := by
  let := P.strict
  let := P.derived
  have e : (show Convolution.spaceSmash X Z ⟶ Convolution.spaceSmash X Z from
      (universalPair X Z).smashMap) = 𝟙 _ := by
    apply BasedMap.ext
    intro z
    induction z using Quot.ind
    rfl
  unfold derived strict fm
  erw [e,CategoryTheory.Functor.map_id,Category.comp_id]
  rfl

variable {n m d e : ℕ}

def joinedCell (hn : 0 < n) (hm : 0 < m) (v : WordsAt n d) (w : WordsAt m e) :
    PairMap (S n d).val (S m e).val (relativeStage (n+m) (d+e)) where
  val x y := (relativeProduct n m d e).val (actual hn d v x) (actual hm e w y)
  cont := (relativeProduct n m d e).cont.pull (actual hn d v).hom.continuous
    (actual hm e w).hom.continuous
  left y := by rw [(actual hn d v).point_eq,PairMap.left]
  right x := by rw [(actual hm e w).point_eq,PairMap.right]

open Orientation
def bases (hn : 0 < n) (d : ℕ) : Bases n d := fun b => (bases_exist hn b).choose

def SliceComparison : Prop :=
  ∀ {n m d e : ℕ} (hn : 0 < n) (hm : 0 < m) (b : Blocks n d) (c : Blocks m e),
    fmap (X := sourceSphere n m d e) (Y := rel (n+m) (d+e))
      (joinedCell hn hm b.word c.word).smashMap =
    (JamesFilteredPowers.Juxtaposition.sphereIso b c (bases hn d) (bases hm e)
      (bases (Nat.add_pos_left hn m) (d+e))).hom ≫
      fmap (X := S (n+m) (d+e)) (Y := rel (n+m) (d+e))
        (actual (Nat.add_pos_left hn m) (d+e) (concatenate b.word c.word))

def uniform (hn : 0 < n) (hm : 0 < m) (b : Blocks n d) (c : Blocks m e) :
    Additivity.Obj (sourceSphere n m d e) ≅ Additivity.Obj (S (n+m) (d+e)) :=
  JamesFilteredPowers.Juxtaposition.sphereIso b c (bases hn d) (bases hm e)
    (bases (Nat.add_pos_left hn m) (d+e))

lemma uniform_eq (hn : 0 < n) (hm : 0 < m) (b b' : Blocks n d) (c c' : Blocks m e) :
    uniform hn hm b c = uniform hn hm b' c' :=
  sphereIso_eq b c _ _ _ hn hm (canonical_normalized hn) (canonical_normalized hm)
    (canonical_normalized (Nat.add_pos_left hn m)) b' c'

def onSpheres (hn : 0 < n) (hm : 0 < m) (b : Blocks n d) (c : Blocks m e) :
    letI := P.derived
    ball P n d ⊗ ball P m e ≅ ball P (n+m) (d+e) := by
  let := P.derived
  let := source_iso P n m d e
  exact (domainIso P b.word ⊗ᵢ domainIso P c.word) ≪≫ asIso (sourceProduct P (S n d) (S m e)) ≪≫
    (cmp P (sourceSphere n m d e)).symm ≪≫ P.comparison.functor.mapIso (uniform hn hm b c) ≪≫
    cmp P (S (n+m) (d+e)) ≪≫ (domainIso P (concatenate b.word c.word)).symm

lemma onSpheres_eq (hn : 0 < n) (hm : 0 < m) (b b' : Blocks n d) (c c' : Blocks m e) :
    letI := P.derived
    onSpheres P hn hm b c = onSpheres P hn hm b' c' := by
  let := P.derived
  unfold onSpheres
  rw [uniform_eq hn hm b b' c c']
  rfl

lemma slice_eq (h : SliceComparison) (hn : 0 < n) (hm : 0 < m)
    (b : Blocks n d) (c : Blocks m e) :
    letI := P.derived
    (P.comparison.functor.map (orientedLeg hn d b.word) ⊗ₘ
      P.comparison.functor.map (orientedLeg hm e c.word)) ≫ layerProduct P n m d e =
      (onSpheres P hn hm b c).hom ≫ P.comparison.functor.map
        (orientedLeg (Nat.add_pos_left hn m) (d+e) (concatenate b.word c.word)) := by
  let := P.derived
  let A := sourceSphere n m d e
  let B := S (n+m) (d+e)
  let Z := rel (n+m) (d+e)
  let v := concatenate b.word c.word
  let w := actual (Nat.add_pos_left hn m) (d+e) v
  let j := joinedCell hn hm b.word c.word
  have nat := derived_nat P (X := S n d) (Z := S m e) (W := A)
    (X' := rel n d) (Z' := rel m e) (W' := Z) (actual hn d b.word) (actual hm e c.word)
    j.smashMap (universalPair _ _) (relativeProduct n m d e) (fun _ _ => rfl)
  rw [derived_universal] at nat
  have eq : push (A := A) (B := Z) j.smashMap =
      (cmp P A).inv ≫ P.comparison.functor.map (uniform hn hm b c).hom ≫
        (cmp P B).hom ≫ push (A := B) (B := Z) w := by
    rw [← cmp_nat,← Category.assoc (P.comparison.functor.map _),← Functor.map_comp]
    rw [show (uniform hn hm b c).hom ≫ fmap (X := B) (Y := Z) w =
      fmap (X := A) (Y := Z) j.smashMap from (h hn hm b c).symm,cmp_nat,Iso.inv_hom_id_assoc]
  apply (cancel_mono (layerIso P (n+m) (d+e)).hom).mp
  rw [layerProduct,Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id,
    Category.comp_id,← Category.assoc,tensorHom_comp_tensorHom,actual_eq,actual_eq,
    ← tensorHom_comp_tensorHom,Category.assoc,nat,eq,Category.assoc,actual_eq]
  simp only [onSpheres,Iso.trans_hom,asIso_hom,Functor.mapIso_hom,Iso.symm_hom,
    Category.assoc,Iso.inv_hom_id_assoc]
  rfl

theorem result_of_slice (h : SliceComparison) : JamesFiniteProductsSpec.result := by
  apply result_of_cells
  intro P n d m e hn hm
  let := P.derived
  let := P.braiding
  by_cases hh : Nonempty (Blocks n d × Blocks m e)
  · obtain ⟨⟨b,c⟩⟩ := hh
    refine ⟨groundProduct P n m d e,layerProduct P n m d e,onSpheres P hn hm b c,
      out_square P n m d e,layer_square P n m d e,?_⟩
    intro v w
    obtain ⟨b',rfl⟩ := Blocks.word_surjective v
    obtain ⟨c',rfl⟩ := Blocks.word_surjective w
    rw [onSpheres_eq P hn hm b b' c c']
    exact slice_eq P h hn hm b' c'
  · let := addStable
    let := Preadditive.ofFullyFaithful P.comparison.fullyFaithfulInverse
    let a := (ModOperations.Coefficients.sphereSmash P (RightBasis.spheres P)
      (fun j => Iso.refl _)).1
    let t : ball P n d ⊗ ball P m e ≅ ball P (n+m) (d+e) :=
      (a (2*n-d) (2*m-e)).some ≪≫ eqToIso (congrArg (RightBasis.spheres P)
        (show (2:ℤ)*n-d+(2*m-e) = 2*↑(n+m : ℕ)-↑(d+e : ℕ) by omega))
    refine ⟨groundProduct P n m d e,layerProduct P n m d e,t,
      out_square P n m d e,layer_square P n m d e,?_⟩
    intro v w
    exact (hh ⟨(Blocks.wordEquiv n d |>.symm v, Blocks.wordEquiv m e |>.symm w)⟩).elim

end IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProducts

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProducts
open JamesPowerLowering.Integral
open JamesPowerColumns JamesPowerColumns.Cells JamesPowerColumns.Cells.Sequence
open TriangleSpec Exactness Topology
open JamesFilteredPowers.Juxtaposition
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube
open Degrees Degrees.Charts Degrees.Charts.Collapse
open scoped unitInterval OnePoint
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] freeFintype
variable {n m d e : ℕ}

def baseCell (x : stage n d) : relativeStage n d :=
  coneInclusion (stepMap n d) (coneInclusion (stageInclusion n d) (.inl x))

inductive Side (n d : ℕ) : relativeStage n d → Prop
  | point : Side n d (relativeStage n d).point
  | wall (t : I) (x : Cube.plus (StageWall n d)) :
      Side n d (coneInclusion (stepMap n d) (coneCylinder (stageInclusion n d) (t,x)))
  | outer (t : I) (x : StageCone n (d+1)) : Side n d (coneCylinder (stepMap n d) (t,x))

lemma side_left {x : relativeStage n d} (hx : Side n d x) (y : relativeStage m e) :
    Side (n+m) (d+e) ((relativeProduct n m d e).val x y) := by
  cases hx with
  | point => rw [PairMap.left]; exact .point
  | wall t x =>
    induction y using Quot.ind with
    | _ a =>
      rcases a with z|⟨s,z⟩
      · induction z using Quot.ind with
        | _ u =>
          rcases u with y|⟨s,y⟩
          · exact .wall t ((stageRelative n m (d := d) (e := e) le_rfl).west.val x y)
          · exact .wall (max t s) ((stageRelative n m (d := d) (e := e) le_rfl).west.val x
              (stageInclusion m e y))
      · exact .outer s ((stepRelative n m d e).east.val _ z)
  | outer t x =>
    induction y using Quot.ind with
    | _ a =>
      rcases a with z|⟨s,z⟩
      · exact .outer t ((stepRelative n m d e).west.val x z)
      · exact .outer (max t s) ((stepRelative n m d e).west.val x (stepMap m e z))

lemma side_right (x : relativeStage n d) {y : relativeStage m e} (hy : Side m e y) :
    Side (n+m) (d+e) ((relativeProduct n m d e).val x y) := by
  cases hy with
  | point => rw [PairMap.right]; exact .point
  | wall s y =>
    induction x using Quot.ind with
    | _ a =>
      rcases a with z|⟨t,z⟩
      · induction z using Quot.ind with
        | _ u =>
          rcases u with x|⟨t,x⟩
          · exact .wall s ((stageRelative n m (d := d) (e := e) le_rfl).east.val x y)
          · exact .wall (max t s) ((stageRelative n m (d := d) (e := e) le_rfl).west.val x
              (stageInclusion m e y))
      · exact .outer t ((stepRelative n m d e).west.val z _)
  | outer s y =>
    induction x using Quot.ind with
    | _ a =>
      rcases a with z|⟨t,z⟩
      · exact .outer s ((stepRelative n m d e).east.val z y)
      · exact .outer (max t s) ((stepRelative n m d e).west.val z (stepMap m e y))

variable (E : Frame n d) (b : Blocks n d)
def fullRadius : Radius := ⟨1,zero_lt_one,le_rfl⟩
abbrev readCell := globalMap E b.word fullRadius
abbrev origin := coords E b (OnePoint.some 0)

lemma point_ne : (S n d).val.point ≠ origin E b :=
  fun eq => OnePoint.infty_ne_coe _ ((coords E b).injective ((coords_pt E b).trans eq))

lemma tube_avoids (x : outer n d) (r : ℝ) :
    tubeValue E b.word r x.val ≠ origin E b := by
  have h := x.property
  obtain ⟨⟨c,z⟩,hz⟩ := (chartHomeo n d).surjective x.val
  rw [← hz] at h
  have hn := (chart_punctured c z).mp h
  rw [← hz,tube_chart,output]
  split
  · next e =>
      have bc := Blocks.word_injective e
      subst c
      intro bad
      have he := (ball_eq_zero _).mp ((coords E b).injective bad)
      have hv : vec b z ≠ 0 := fun k => hn (congrArg Prod.fst k)
      have hp : 0 < max r ‖vec b z‖ := lt_max_of_lt_right (norm_pos_iff.mpr hv)
      exact (smul_ne_zero (inv_ne_zero hp.ne') hv) he
  · exact point_ne E b

lemma side_avoids {x : relativeStage n d} (hx : Side n d x) :
    readCell E b x ≠ origin E b := by
  cases hx with
  | point => rw [BasedMap.point_eq]; exact point_ne E b
  | wall t x => exact point_ne E b
  | outer t x =>
    induction x using Quot.ind with
    | _ a =>
      rcases a with (x|⟨⟩)|⟨s,y⟩
      · let z : punctured n d := ⟨⟨x.val,stage_anti n (Nat.le_succ d) x.property⟩,x.property⟩
        change rowMap E b.word fullRadius (Excision.localRay (Excision.stageCut n d) t z) ≠ _
        unfold Excision.localRay
        split
        · next h =>
          let u : outer n d := ⟨⟨z.val,h⟩,z.property⟩
          exact tube_avoids E b u _
        · exact point_ne E b
      · exact point_ne E b
      · exact point_ne E b

def diskPt (x : b.Normal) (y : Box n) : stage n d :=
  (chartHomeo n d ⟨b,b.slice x y⟩).val

def inputPt (x : b.Normal) (y : Box n) :=
  coords E b (Collapse.ball (dilate 0 x,dilate 0 (centered y)))

lemma actual_point (hn : 0 < n) (x : b.Normal) (y : Box n) (hx : ‖x‖ ≤ 1) :
    actual hn d b.word (inputPt (orientedFrame hn d) b x y) = baseCell (diskPt b x y) := by
  have hy := centered_bound y
  change comparisonMap n d (includeCell _ _ _) = _
  rw [inputPt,include_draw _ b x y 0 0 ⟨hx,by simp⟩ ⟨hy,by simp⟩,
    draw,dite_eq_left rfl,drawRow,dite_eq_left rfl]
  let z : Cell b false false := (⟨x,hx,by simp⟩,⟨y,by simp [labelPart]⟩)
  exact congrArg (fun t : tubes n d => baseCell t.val) ((diskCorner n d).placeAll_val b z)

lemma outer_side (x : outer n d) (s : I) :
    Side n d (excisedMap n d (coneInclusion _ (Excision.ray (outer n d) s x))) := by
  exact .outer s (coneInclusion (stageInclusion n (d+1)) (.inl ⟨x.val.val.val,x.property⟩))

lemma edge_side (x : Excision.Rel (edges n d)) (t : I) :
    Side n d (excisedMap n d (coneCylinder _ (t,x))) := by
  induction x using Quot.ind with
  | _ a =>
    rcases a with (y|⟨⟩)|⟨s,y|⟨⟩⟩
    · exact .wall t (.inl y.val)
    · exact .wall t (.inr ())
    · exact .outer s (coneCylinder (stageInclusion n (d+1)) (t,.inl
        ⟨⟨y.val.val.val.val,y.property⟩,y.val.val.property⟩))
    · rw [show Quot.mk (coneRel (Excision.incl (edges n d))) (.inr (s,.inr ())) = _ from coneCylinder_point (Excision.incl (edges n d)) s,coneCylinder_point,BasedMap.point_eq]; exact .point

lemma actual_cases (hn : 0 < n) (z : (S n d).val) :
    Side n d (actual hn d b.word z) ∨ ∃ x y,
      z = inputPt (orientedFrame hn d) b x y ∧
      actual hn d b.word z = baseCell (diskPt b x y) := by
  rcases draw_cover (orientedFrame hn d) b z with h|⟨x,y,s,t,hx,hy,rfl⟩
  · rw [h,BasedMap.point_eq]
    exact .inl .point
  by_cases ht : t = 0
  · subst t
    by_cases hs : s = 0
    · subst s; exact .inr ⟨x,y,rfl,actual_point b hn x y hx.1⟩
    left
    unfold actual
    change Side _ _ (comparisonMap n d (includeCell _ _ _))
    rw [include_draw _ b x y s 0 hx hy,draw,dite_eq_left rfl,drawRow,dite_eq_right hs]
    let z : Cell b true false := (⟨x,hx.1,fun _ => hx.2 hs⟩,⟨y,by simp [labelPart]⟩)
    exact outer_side ((outerCorner n d).placeAll ⟨b,z⟩) s
  left
  change Side _ _ (comparisonMap n d (includeCell _ _ _))
  rw [include_draw _ b x y s t hx hy,draw,dite_eq_right ht]
  exact edge_side (wallRow n d (drawRow b x s hx ⟨y,fun _ => (centered_edge y).mp (hy.2 ht)⟩)) t

lemma core_hit (u : Blocks n d) (z : tube u) (hz : u.normal z = 0)
    (h : atStage E b.word fullRadius (chartHomeo n d ⟨u,z⟩).val = origin E b) :
    u = b ∧ centered z.val.2 = 0 := by
  rw [at_stage_core _ _ _ _ _ hz,output] at h
  split at h
  · next eq =>
    obtain rfl := Blocks.word_injective eq
    have e := (ball_eq_zero _).mp ((coords E u).injective h)
    simp only [fullRadius,inv_one,one_smul] at e
    exact ⟨rfl,congrArg Prod.snd e⟩
  · exact (point_ne E b h).elim

lemma hit_labels (x : Input n) (hx : proj n x ∈ stage n d)
    (h : atStage E b.word fullRadius ⟨_,hx⟩ = origin E b) : centered x.2 = 0 := by
  let a : stage n d := ⟨_,hx⟩
  have ht : a ∈ tubes n d := by
    by_contra hn
    exact point_ne E b ((at_stage_out E b.word fullRadius hn).symm.trans h)
  obtain ⟨⟨u,z⟩,hz⟩ := (chartHomeo n d).surjective ⟨a,ht⟩
  have eq : (chartHomeo n d ⟨u,z⟩).val = a := congrArg Subtype.val hz
  have hr : atStage E b.word fullRadius (chartHomeo n d ⟨u,z⟩).val = origin E b := eq.symm ▸ (show atStage E b.word fullRadius a = _ from h)
  have hn : u.normal z = 0 := (u.normal_zero z).mpr (fun p => avoids E fullRadius b _ p hr)
  obtain ⟨s,hs⟩ := (proj_eq z.val x).mp (congrArg Subtype.val eq)
  rw [hs]
  exact funext fun i => congrFun (core_hit E b u z hn hr).2 (s i)

variable (c : Blocks m e) (R : Frame (n+m) (d+e)) (r : Blocks (n+m) (d+e))

lemma path_hit (t : I) (z : Params b c)
    (h : atStage R r.word fullRadius (sliceHomotopy b c (t,z)) = origin R r) :
    z.1 = 0 ∧ centered z.2.1 = 0 ∧ centered z.2.2 = 0 := by
  have hl := hit_labels R r (path b c t z) (sliceHomotopy b c (t,z)).property h
  refine ⟨(path_next b c t z).mp (fun p => avoids R fullRadius r _ p h),?_,?_⟩
  · funext i
    simpa [centered,path] using congrFun hl (Fin.castAdd m i)
  · funext i
    simpa [centered,path] using congrFun hl (Fin.natAdd n i)

lemma initial_hit (z : Params b c)
    (h : atStage R r.word fullRadius (sliceHomotopy b c (0,z)) = origin R r) :
    concat b c = r := by
  have hn := (path_hit b c R r 0 z h).1
  have hu := (core_iff (b.slice z.1.1 z.2.1).property).mpr
    ((b.normal_zero _).mp (by rw [Blocks.normal_slice]; exact congrArg Prod.fst hn))
  have hv := (core_iff (c.slice z.1.2 z.2.2).property).mpr
    ((c.normal_zero _).mp (by rw [Blocks.normal_slice]; exact congrArg Prod.snd hn))
  let a : tube (concat b c) := ⟨initial b c z,tube_join (b.slice _ _).property (c.slice _ _).property hu hv⟩
  apply (core_hit R r (concat b c) a (((concat b c).normal_zero a).mpr
    ((core_iff a.property).mp (core_join hu hv))) ?_).1
  rw [show (chartHomeo _ _ ⟨concat b c,a⟩).val = sliceHomotopy b c (0,z) from
    Subtype.ext (congrArg (proj _) (path_zero b c z).symm)]
  exact h

lemma on_disk (z : Params b c) :
    (relativeProduct n m d e).val (baseCell (diskPt b z.1.1 z.2.1))
      (baseCell (diskPt c z.1.2 z.2.2)) = baseCell (sliceHomotopy b c (0,z)) := by
  let a : stage (n+m) (d+e) := ⟨proj _ (initial b c z),by
    rw [← path_zero]; exact (sliceHomotopy b c (0,z)).property⟩
  exact congrArg baseCell (show a = sliceHomotopy b c (0,z) from
    Subtype.ext (congrArg (proj _) (path_zero b c z).symm))

variable (hn : 0 < n) (hm : 0 < m)
abbrev testProduct :=
  (readCell R r).comp (joinedCell hn hm b.word c.word).smashMap
abbrev model := sphereMap b c (bases hn d) (bases hm e) (bases (Nat.add_pos_left hn m) (d+e))
abbrev centerPair := pairQuot (S n d).val (S m e).val
  (origin (orientedFrame hn d) b,origin (orientedFrame hm e) c)

lemma mkzero {U V : Type} [Zero U] [Zero V] : ((0 : U),(0 : V)) = 0 := rfl

lemma product_hit (x : (sourceSphere n m d e).val)
    (h : testProduct b c R r hn hm x = origin R r) :
    concat b c = r ∧ x = centerPair b c hn hm := by
  induction x using Quot.ind with
  | _ a =>
    rcases a with ⟨x,y⟩
    change readCell R r ((relativeProduct _ _ _ _).val (actual hn d b.word x)
      (actual hm e c.word y)) = _ at h
    rcases actual_cases b hn x with hx|⟨u,v,rfl,hx⟩
    · exact (side_avoids R r (side_left hx _) h).elim
    rcases actual_cases c hm y with hy|⟨s,t,rfl,hy⟩
    · exact (side_avoids R r (side_right _ hy) h).elim
    rw [hx,hy,on_disk b c ((u,s),(v,t))] at h
    refine ⟨initial_hit b c R r ((u,s),(v,t)) h,?_⟩
    obtain ⟨hu,hv,ht⟩ := path_hit b c R r 0 ((u,s),(v,t)) h
    change (u,s) = (0,0) at hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
    change centered v = 0 at hv
    change centered t = 0 at ht
    simp only [inputPt,hv,ht,dilate,smul_zero,mkzero,ball_zero]
    rfl

lemma product_center :
    testProduct b c R (concat b c) hn hm (centerPair b c hn hm) = origin R (concat b c) := by
  obtain ⟨y,hy⟩ := centered_surj (0 : Fin n → ℝ) (by simp)
  obtain ⟨w,hw⟩ := centered_surj (0 : Fin m → ℝ) (by simp)
  have base {l k : ℕ} (a : Blocks l k) (hl : 0 < l) (z : Box l) (hz : centered z = 0) :
      actual hl k a.word (origin (orientedFrame hl k) a) = baseCell (diskPt a 0 z) := by
    simpa only [inputPt,hz,dilate,smul_zero,mkzero,ball_zero] using actual_point a hl 0 z (by simp)
  change readCell R _ ((relativeProduct _ _ _ _).val (actual hn d b.word _) (actual hm e c.word _)) = _
  rw [base b hn y hy,base c hm w hw,on_disk b c ((0,0),(y,w))]
  let z : Params b c := (0,(y,w))
  have hu := (core_iff (b.slice 0 y).property).mpr
    ((b.normal_zero _).mp (by rw [Blocks.normal_slice]))
  have hv := (core_iff (c.slice 0 w).property).mpr
    ((c.normal_zero _).mp (by rw [Blocks.normal_slice]))
  let a : tube (concat b c) := ⟨initial b c z,tube_join (b.slice _ _).property (c.slice _ _).property hu hv⟩
  have hn' := ((concat b c).normal_zero a).mpr ((core_iff a.property).mp (core_join hu hv))
  change atStage R _ _ (sliceHomotopy b c (0,z)) = _
  have hl : centered a.val.2 = 0 := by
    change centered (Fin.append y w) = 0
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [centered] using congrFun hy j
    · simpa [centered] using congrFun hw j
  rw [show sliceHomotopy b c (0,z) = (chartHomeo _ _ ⟨concat b c,a⟩).val from
    Subtype.ext (congrArg (proj _) (path_zero b c z)),at_stage_core _ _ _ _ _ hn',output,ite_eq_left rfl,
    vec,hn',hl,mkzero,smul_zero,ball_zero]

open CategoryTheory.Limits
attribute [local instance] addStable

lemma detect {X : Spaces.Objects.{0}} (f g : Additivity.Obj X ⟶ Additivity.Obj (rel n d))
    (h : ∀ a : Blocks n d, f ≫ fmap (X := rel n d) (Y := S n d) (readCell E a) =
      g ≫ fmap (X := rel n d) (Y := S n d) (readCell E a)) : f = g := by
  classical
  letI : Finite (WordsAt n d) := finite_words n d
  letI := Fintype.ofFinite (WordsAt n d)
  let B := Bicone.ofColimitCocone (colim E)
  apply (cancel_mono (relativeIso n d).inv).mp
  apply (biconeIsBilimitOfColimitCoconeOfIsColimit (colim E)).isLimit.hom_ext
  rintro ⟨w⟩
  let p := projection E w fullRadius
  have eq : B.π w = p.arrow := by
    apply (colim E).hom_ext
    rintro ⟨v⟩
    change B.ι v ≫ B.π w = inc E v ≫ p.arrow
    rw [p.test]
    by_cases hv : v = w
    · subst v
      rw [bicone_ι_π_self,p.diag,Category.id_comp,Iso.hom_inv_id]
    · rw [bicone_ι_π_ne _ hv,p.off v hv,zero_comp,comp_zero]
  change (f ≫ _) ≫ B.π w = (g ≫ _) ≫ B.π w
  rw [eq,Projection.arrow,Category.assoc,Category.assoc g,Iso.inv_hom_id_assoc,
    ← Category.assoc,← Category.assoc]
  obtain ⟨a,rfl⟩ := Blocks.word_surjective w
  exact congrArg (· ≫ (source a.word).inv) (h a)

end IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProducts

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
namespace IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProducts
open JamesPowerLowering.Integral
open JamesPowerColumns JamesPowerColumns.Cells JamesPowerColumns.Cells.Sequence
open TriangleSpec Exactness Topology
open JamesFilteredPowers.Juxtaposition
open _root_.IndexGeometry.TOP05.JamesPowerOperations.Cube
open Degrees Degrees.Charts Degrees.Charts.Collapse
open scoped unitInterval OnePoint
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] freeFintype
variable {n m d e : ℕ}

open Filter CategoryTheory.Limits
section
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

def shrink (x : U) : ℝ := (Real.sqrt (1+‖x‖^2))⁻¹
lemma shrink_pos (x : U) : 0 < shrink x := by unfold shrink; positivity
lemma shrink_le (x : U) : shrink x ≤ 1 := by
  apply inv_le_one_of_one_le₀
  simp
lemma shrink_cont : Continuous (shrink (U := U)) := by
  unfold shrink
  exact (by fun_prop : Continuous (fun x : U => Real.sqrt (1+‖x‖^2))).inv₀ (fun x => by positivity)

def stretch (t : I) (a : ℝ) (x : U) := Blocks.mix t (2*shrink x) a • x
lemma stretch_pos (t : I) {a : ℝ} (ha : 0 < a) (x : U) :
    0 < Blocks.mix t (2*shrink x) a := by
  simpa [Blocks.mix] using Blocks.mix_lt t (mul_pos (by norm_num : (0:ℝ)<2) (shrink_pos x)) ha
lemma stretch_bound (t : I) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {x : U} (h : ‖x‖ < 1/3) :
    ‖stretch t a x‖ ≤ 1 := by
  rw [stretch,norm_smul,Real.norm_eq_abs,abs_of_pos (stretch_pos t ha x)]
  have hle : Blocks.mix t (2*shrink x) a ≤ 2 := by
    unfold Blocks.mix
    nlinarith [t.property.1,mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (shrink_le x)),
      mul_nonneg t.property.1 (sub_nonneg.mpr ha')]
  nlinarith [norm_nonneg x]
lemma stretch_zero (t : I) {a : ℝ} (ha : 0 < a) (x : U) (h : stretch t a x = 0) : x = 0 :=
  (smul_eq_zero.mp h).resolve_left (stretch_pos t ha x).ne'
@[fun_prop] lemma stretch_cont : Continuous (fun p : I × ℝ × U => stretch p.1 p.2.1 p.2.2) := by
  unfold stretch Blocks.mix
  have := shrink_cont (U := U)
  fun_prop
lemma dilate_stretch (a : ℝ) (x : U) :
    dilate 0 (stretch 0 a x) = (Homeomorph.unitBall x).val := by
  change dilate 0 (stretch 0 a x) = shrink x • x
  simp only [dilate,stretch,Blocks.mix,show (0:I).val = 0 from rfl,smul_smul]
  congr 1
  ring
end

def labels (v : Fin n → ℝ) : Box n := fun i => Set.projIcc 0 1 zero_le_one ((v i+1)/2)
lemma labels_cont : Continuous (labels (n := n)) := by
  apply continuous_pi
  intro i
  exact continuous_projIcc.comp (by fun_prop : Continuous (fun v : Fin n → ℝ => (v i+1)/2))
lemma centered_labels {v : Fin n → ℝ} (h : ‖v‖ ≤ 1) : centered (labels v) = v := by
  funext i
  have hi := (norm_le_pi_norm v i).trans h
  rw [Real.norm_eq_abs,abs_le] at hi
  unfold centered labels
  rw [Set.projIcc_of_mem _ (show (v i+1)/2 ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)]
  dsimp
  ring

variable (b : Blocks n d) (c : Blocks m e)
abbrev Inputs := vectors b × vectors c
/-- Interpolate the two input radial factors to the single output radial factor. -/
def scaled (t : I) (x : Inputs b c) : Inputs b c :=
  (stretch t (shrink (appendVectors b c x)) x.1,stretch t (shrink (appendVectors b c x)) x.2)
def dataAt (t : I) (x : Inputs b c) : Params b c :=
  let v := scaled b c t x
  ((v.1.1,v.2.1),labels v.1.2,labels v.2.2)
lemma data_cont : Continuous (fun p : I × Inputs b c => dataAt b c p.1 p.2) := by
  have ha := shrink_cont.comp ((appendVectors b c).toContinuousLinearEquiv.continuous.comp
    (continuous_snd (X := I)))
  have hu : Continuous (fun p : I × Inputs b c => scaled b c p.1 p.2) :=
    (stretch_cont.comp (continuous_fst.prodMk (ha.prodMk (continuous_fst.comp continuous_snd)))).prodMk
      (stretch_cont.comp (continuous_fst.prodMk (ha.prodMk (continuous_snd.comp continuous_snd))))
  exact (hu.fst.fst.prodMk hu.snd.fst).prodMk
    ((labels_cont.comp hu.fst.snd).prodMk (labels_cont.comp hu.snd.snd))

lemma scale_bounds (t : I) (x : Inputs b c) (h : ‖x‖ < 1/3) :
    ‖(scaled b c t x).1‖ ≤ 1 ∧ ‖(scaled b c t x).2‖ ≤ 1 := by
  rw [Prod.norm_def,max_lt_iff] at h
  exact ⟨stretch_bound t (shrink_pos _) (shrink_le _) h.1,
    stretch_bound t (shrink_pos _) (shrink_le _) h.2⟩

lemma data_labels (t : I) (x : Inputs b c) (h : ‖x‖ < 1/3) :
    centered (dataAt b c t x).2.1 = (scaled b c t x).1.2 ∧
    centered (dataAt b c t x).2.2 = (scaled b c t x).2.2 := by
  obtain ⟨u,v⟩ := scale_bounds b c t x h
  rw [Prod.norm_def,max_le_iff] at u v
  exact ⟨centered_labels u.2,centered_labels v.2⟩

def travel : C(I × Inputs b c,stage (n+m) (d+e)) :=
  (sliceHomotopy b c).comp ⟨_,continuous_fst.prodMk (data_cont b c)⟩

variable (R : Frame (n+m) (d+e))
def observed (p : I × Inputs b c) :=
  atStage R (concat b c).word fullRadius (travel b c p)
lemma observed_cont : Continuous (observed b c R) :=
  (readCell R (concat b c)).hom.continuous.comp ((coneInclusion _).hom.continuous.comp
    ((coneInclusion _).hom.continuous.comp (continuous_inl.comp (travel b c).continuous)))

lemma observed_hit (t : I) (x : Inputs b c) (h : ‖x‖ < 1/3)
    (eq : observed b c R (t,x) = origin R (concat b c)) : x = 0 := by
  obtain ⟨hu,hv,hw⟩ := path_hit b c R (concat b c) t (dataAt b c t x) eq
  obtain ⟨l,k⟩ := data_labels b c t x h
  refine Prod.ext (stretch_zero t (shrink_pos (appendVectors b c x)) x.1 ?_)
    (stretch_zero t (shrink_pos (appendVectors b c x)) x.2 ?_)
  · have hh := congrArg Prod.fst hu
    exact Prod.ext hh (l.symm.trans hv)
  · have hh := congrArg Prod.snd hu
    exact Prod.ext hh (k.symm.trans hw)

lemma final_vec (x : Inputs b c) (h : ‖x‖ < 1/3) :
    vec (concat b c) (finalSlice b c (dataAt b c 1 x)) =
      (Homeomorph.unitBall (appendVectors b c x)).val := by
  have he : vec (concat b c) (finalSlice b c (dataAt b c 1 x)) =
      appendVectors b c (scaled b c 1 x) := by
    obtain ⟨l,k⟩ := data_labels b c 1 x h
    unfold vec finalSlice
    rw [Blocks.normal_slice]
    refine Prod.ext rfl ?_
    change centered (Fin.append (dataAt b c 1 x).2.1 (dataAt b c 1 x).2.2) =
      Fin.append (scaled b c 1 x).1.2 (scaled b c 1 x).2.2
    rw [← l,← k]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [centered]
  have hs : scaled b c 1 x = shrink (appendVectors b c x) • x := by
    simp [scaled,stretch,Blocks.mix]
    rfl
  rw [he,hs,map_smul]
  rfl

lemma observed_one :
    ∀ᶠ x in 𝓝 (0 : Inputs b c), ‖x‖ < 1/3 ∧
      observed b c R (1,x) = coords R (concat b c) (appendVectors b c x) := by
  let f : Inputs b c → stage (n+m) (d+e) := fun x => travel b c (1,x)
  have hf : Continuous f := (travel b c).continuous.comp (continuous_const.prodMk continuous_id)
  have hz : f 0 ∉ punctured (n+m) (d+e) :=
    (path_next b c 1 (dataAt b c 1 0)).mpr (by simp [dataAt,scaled,stretch])
  have hu : ∀ᶠ x in 𝓝 (0 : Inputs b c), ‖x‖ < 1/3 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [hu,hf.continuousAt.eventually ((Excision.stageCut _ _).low _ hz)] with x hx hy
  refine ⟨hx,?_⟩
  let u := finalSlice b c (dataAt b c 1 x)
  have he : f x = (chartHomeo _ _ ⟨concat b c,u⟩).val :=
    Subtype.ext (congrArg (proj _) (path_one b c (dataAt b c 1 x)))
  change atStage R _ _ (f x) = _
  rw [he,at_stage_in,tube_chart,← he,Collapse.radius,hy,output,ite_eq_left rfl]
  change coords R _ (press (1 * (1 - (0:ℝ))) _) = _
  rw [sub_zero,mul_one,press_pos zero_lt_one,inv_one,one_smul,final_vec b c x hx,ball_in]

variable (hn : 0 < n) (hm : 0 < m)
abbrev jointFrame (_ : 0 < m) := orientedFrame (Nat.add_pos_left hn m) (d+e)
abbrev isoModel := sphereHomeo b c (bases hn d) (bases hm e)
  (bases (Nat.add_pos_left hn m) (d+e))
def localSource (x : Inputs b c) : (sourceSphere n m d e).val :=
  pairQuot (S n d).val (S m e).val
    (coords (orientedFrame hn d) b x.1, coords (orientedFrame hm e) c x.2)

lemma source_formula (x : Inputs b c) :
    isoModel b c hn hm (localSource b c hn hm x) =
      coords (jointFrame (d := d) (e := e) hn hm) (concat b c) (appendVectors b c x) :=
  sphereMap_finite b c (bases hn d) (bases hm e) (bases (Nat.add_pos_left hn m) (d+e)) x.1 x.2

lemma source_open : IsOpenEmbedding (localSource b c hn hm) := by
  let a := (appendVectors b c).toContinuousLinearEquiv.toHomeomorph
  have he := (isoModel b c hn hm).symm.isOpenEmbedding.comp
    ((coords (jointFrame (d := d) (e := e) hn hm) (concat b c)).isOpenEmbedding.comp
      (OnePoint.isOpenEmbedding_coe.comp a.isOpenEmbedding))
  convert he using 1
  funext x
  exact ((isoModel b c hn hm).symm_apply_eq.mpr (source_formula b c hn hm x).symm).symm

lemma input_scaled (a : ℝ) (x : vectors b) (y : Box n)
    (hl : centered y = (stretch 0 a x).2) (hx : ‖stretch 0 a x‖ ≤ 1) :
    actual hn d b.word (coords (orientedFrame hn d) b x) =
      baseCell (diskPt b (stretch 0 a x).1 y) := by
  rw [Prod.norm_def,max_le_iff] at hx
  have he := actual_point b hn (stretch 0 a x).1 y hx.1
  rw [inputPt,hl,show (dilate 0 (stretch 0 a x).1,dilate 0 (stretch 0 a x).2) =
    dilate 0 (stretch 0 a x) from rfl,dilate_stretch,ball_in] at he
  exact he

lemma observed_zero (x : Inputs b c) (h : ‖x‖ < 1/3) :
    observed b c R (0,x) =
      testProduct b c R (concat b c) hn hm (localSource b c hn hm x) := by
  obtain ⟨l,k⟩ := data_labels b c 0 x h
  obtain ⟨u,v⟩ := scale_bounds b c 0 x h
  let a := shrink (appendVectors b c x)
  change _ = readCell R _ ((relativeProduct n m d e).val
    (actual hn d b.word (coords (orientedFrame hn d) b x.1))
    (actual hm e c.word (coords (orientedFrame hm e) c x.2)))
  rw [input_scaled b hn a x.1 _ l u,input_scaled c hm a x.2 _ k v]
  exact congrArg (readCell R (concat b c)) (on_disk b c (dataAt b c 0 x)).symm

abbrev outputCoord := coords (orientedFrame (Nat.add_pos_left hn m) (d+e)) (concat b c)
abbrev projectedProduct := testProduct b c (orientedFrame (Nat.add_pos_left hn m) (d+e))
  (concat b c) hn hm

/-- Near the center, the path of configurations and the radial rescaling together
compare the geometric pairing with the oriented sphere homeomorphism. -/
def localGerm : Germ (outputCoord b c hn).symm (projectedProduct b c hn hm)
    (model b c hn hm) (centerPair b c hn hm) := by
  classical
  let A := localSource b c hn hm
  let D := outputCoord b c hn
  let F := orientedFrame (Nat.add_pos_left hn m) (d+e)
  let H := observed b c F
  have op := source_open b c hn hm
  have inv : Function.LeftInverse (Function.invFun A) A := Function.leftInverse_invFun op.injective
  apply Classical.choice
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp (observed_one b c F)
  let L : I × (sourceSphere n m d e).val → OnePoint (vectors (concat b c)) :=
    fun p => D.symm (H (p.1,Function.invFun A p.2))
  have lc (t : I) (x : Inputs b c) : L (t,A x) = D.symm (H (t,x)) := by
    simp only [L,inv x]
  refine ⟨⟨?_,A '' U,op.isOpenMap _ ho,⟨0,hz,rfl⟩,L,?_,?_,?_,?_⟩⟩
  · intro y hy
    apply (isoModel b c hn hm).injective
    change _ = isoModel b c hn hm (localSource b c hn hm 0)
    rw [source_formula,map_zero]
    exact D.symm_apply_eq.mp hy
  · rintro t _ ⟨x,hx,rfl⟩
    have h := (show IsOpenEmbedding (id : I → I) from (Homeomorph.refl I).isOpenEmbedding).prodMap op
    apply (h.continuousAt_iff (x := (t,x)) (g := L)).mp
    have eq : L ∘ Prod.map id A = D.symm ∘ H := funext fun p => lc p.1 p.2
    rw [eq]
    exact (D.symm.continuous.comp (observed_cont b c F)).continuousAt
  · rintro _ ⟨x,hx,rfl⟩
    rw [lc]
    exact congrArg D.symm (observed_zero b c F hn hm x (hU hx).1)
  · rintro _ ⟨x,hx,rfl⟩
    rw [lc]
    exact congrArg D.symm ((hU hx).2.trans (source_formula b c hn hm x).symm)
  · rintro t _ ⟨x,hx,rfl⟩ he
    rw [lc] at he
    have eq := observed_hit b c F t x (hU hx).1 (D.symm_apply_eq.mp he)
    subst x
    rfl

attribute [local instance] addStable
lemma main_cell :
    fmap (X := sourceSphere n m d e) (Y := S (n+m) (d+e)) (projectedProduct b c hn hm) =
    fmap (X := sourceSphere n m d e) (Y := S (n+m) (d+e)) (model b c hn hm) := by
  let : T2Space (sourceSphere n m d e).val := (inputChart n m d e).symm.t2Space
  let : CompactSpace (sourceSphere n m d e).val := (inputChart n m d e).symm.compactSpace
  let D := outputCoord b c hn
  let F := orientedFrame (Nat.add_pos_left hn m) (d+e)
  let p : Unit → (sourceSphere n m d e).val := fun _ => centerPair b c hn hm
  have hf : ∀ x, D.symm (projectedProduct b c hn hm x) = OnePoint.some 0 ↔ x ∈ Set.range p := by
    intro x
    rw [D.symm_apply_eq]
    constructor
    · exact fun h => ⟨(),(product_hit b c F (concat b c) hn hm x h).2.symm⟩
    · rintro ⟨_,rfl⟩
      exact product_center b c F hn hm
  have eq := germ_sum (X := sourceSphere n m d e) (Y := S (n+m) (d+e))
    (Additivity.wedge Unit (2*(n+m)-(d+e))) D.symm
    (D.symm_apply_eq.mpr (coords_pt F _).symm)
    (projectedProduct b c hn hm) p (fun _ _ _ => Subsingleton.elim _ _) hf
    (fun _ => model b c hn hm) (fun _ => localGerm b c hn hm)
  simpa only [Fintype.sum_unique] using eq

lemma other_cell (r : Blocks (n+m) (d+e)) (h : concat b c ≠ r) :
    fmap (X := sourceSphere n m d e) (Y := S (n+m) (d+e)) (testProduct b c R r hn hm) = 0 := by
  let : T2Space (sourceSphere n m d e).val := (inputChart n m d e).symm.t2Space
  let : CompactSpace (sourceSphere n m d e).val := (inputChart n m d e).symm.compactSpace
  let D := coords R r
  let p : Empty → (sourceSphere n m d e).val := Empty.elim
  have hf : ∀ x, D.symm (testProduct b c R r hn hm x) = OnePoint.some 0 ↔ x ∈ Set.range p := by
    intro x
    rw [D.symm_apply_eq]
    constructor
    · exact fun e => (h (product_hit b c R r hn hm x e).1).elim
    · rintro ⟨a,_⟩
      exact a.elim
  have eq := germ_sum (X := sourceSphere n m d e) (Y := S (n+m) (d+e))
    (Additivity.wedge Empty (2*(n+m)-(d+e))) D.symm
    (D.symm_apply_eq.mpr (coords_pt R r).symm)
    (testProduct b c R r hn hm) p (fun a => a.elim) hf
    (fun a => a.elim) (fun a => a.elim)
  simpa using eq

theorem slice_comparison : SliceComparison := by
  intro n m d e hn hm b c
  let R := orientedFrame (Nat.add_pos_left hn m) (d+e)
  let X := sourceSphere n m d e
  let Y := S (n+m) (d+e)
  let Z := rel (n+m) (d+e)
  have he : concatenate b.word c.word = (concat b c).word :=
    Subtype.ext (word_concat b c).symm
  rw [he]
  apply detect (X := X) R
  intro r
  let p := projection R r.word fullRadius
  let j := (joinedCell hn hm b.word c.word).smashMap
  let i := actual (Nat.add_pos_left hn m) (d+e) (concat b c).word
  rw [Category.assoc,← fmapComp (A := X) (X := Z) (Y := Y) j (readCell R r),
    ← fmapComp (A := Y) (X := Z) (Y := Y) i (readCell R r)]
  change fmap (X := X) (Y := Y) (testProduct b c R r hn hm) =
    fmap (X := X) (Y := Y) (model b c hn hm) ≫
      Additivity.lift (X := Y) (Y := Y) (p.map.comp i)
  by_cases h : concat b c = r
  · subst r
    have hd : Additivity.lift (X := Y) (Y := Y) (p.map.comp i) = 𝟙 _ := p.diag
    rw [hd,Category.comp_id]
    exact main_cell b c hn hm
  · have ho : Additivity.lift (X := Y) (Y := Y) (p.map.comp i) = 0 :=
      p.off _ (fun e => h (Blocks.word_injective e))
    rw [ho,comp_zero]
    exact other_cell b c R hn hm r h

theorem result : JamesFiniteProductsSpec.result := result_of_slice slice_comparison

end IndexGeometry.TOP05.JamesPowerOperations.JamesFiniteProducts
