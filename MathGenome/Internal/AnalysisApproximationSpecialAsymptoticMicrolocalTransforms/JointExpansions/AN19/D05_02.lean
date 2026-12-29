import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.GoodSupport

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 Filter Topology
open FourVolumes.AN05.GermSeries TopCat.Presheaf
universe u
namespace JointExpansions.AN19
open AnalyticSpec OperatorSpec FiltrationSpec CharacteristicSpec
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
namespace CharProof
variable {X : TopCat.{u}} {A : ComplexAtlas X} {O : HolomorphicRingSheaf A}
  {M : Modules (operatorSheaf O)} {U V W B C : Opens X} {F G : Pieces O M}

def Shift (F G : Pieces O M) (U : Opens X) (c : ℕ) : Prop :=
  ∀ V : Opens X, V ≤ U → ∀ k : ℤ, F V k ⊆ G V (k+c)

lemma shiftExists (hf : goodOn O F B) (hg : goodOn O G C) (x : ↥(B ⊓ C)) :
    ∃ U : Opens X, x.val ∈ U ∧ U ≤ B ⊓ C ∧ ∃ c, Shift F G U c := by
  obtain ⟨D,hx,i,r,d,s,_,st,_⟩ := strictLifts O M F B hf ⟨x.val,x.property.1⟩
  let J := D ⊓ C
  have j : J ≤ D := inf_le_left
  have l : J ≤ C := inf_le_right
  have h : x.val ∈ J := ⟨hx,x.property.2⟩
  choose k T t ht hk using fun a => hg.1.2.1 J l (restrict M j (s a)) ⟨x.val,h⟩
  obtain ⟨b,hb⟩ := (Set.finite_range (fun a => k a - d a)).bddAbove
  let L := J ⊓ ⨅ a, T a
  have p : L ≤ J := inf_le_left
  refine ⟨L,⟨h,?_⟩,le_inf (p.trans (j.trans i)) (p.trans l),b.toNat,?_⟩
  · change x.val ∈ (↑(iInf T) : Set X)
    rw [Opens.coe_iInf,Set.mem_iInter]
    exact ht
  intro V v m z hz
  rw [st.2 V (v.trans (p.trans j))] at hz
  apply (hg.1.1 V (v.trans (p.trans l)) _).2.2.2.1 z
  intro y
  obtain ⟨W,w,q,hy,a,ha,eq⟩ := hz y
  refine ⟨W,w,hy,?_⟩
  rw [← eq]
  have wc := w.trans (v.trans (p.trans l))
  let H := hg.1.1 W wc (m+b.toNat)
  let S : AddSubgroup (Sections M W) :=
    { carrier := G W (m+b.toNat)
      zero_mem' := H.1
      neg_mem' := fun u => by simpa using H.2.1 _ H.1 _ u
      add_mem' := fun u v => by simpa using H.2.1 _ u _ (H.2.1 _ H.1 _ v) }
  change ∑ a', a a' • restrict M q (s a') ∈ S
  apply S.sum_mem
  intro u _
  have wt : W ≤ T u := (w.trans v).trans (inf_le_right.trans (iInf_le T u))
  have g := (hg.1.1 _ ((t u).trans l) (k u)).2.2.1 W wt _ (hk u)
  rw [StrictProof.rr,StrictProof.rr] at g
  have h' := (hg.1.1 W wc (k u)).2.2.2.2.2 _ g _ _ (ha u)
  have bu : k u - d u ≤ b := hb (Set.mem_range_self u)
  exact (hg.1.1 W wc _).2.2.2.2.1 (m+b.toNat) (by omega) h'

lemma enlarge {a c : ℕ} (hg : filteredOn O G C) (u : U ≤ C)
    (h : Shift F G U a) (v : V ≤ U) (ac : a ≤ c) : Shift F G V c := by
  intro W w k
  exact (h W (w.trans v) k).trans
    ((hg.1 W (w.trans (v.trans u)) _).2.2.2.2.1 _ (by omega))

variable {d : ℕ}
lemma powOrder (P : filtration O U d) (N : ℕ) :
    P.val ^ N ∈ filtration O U (↑(N*d : ℕ)) := by
  induction N with
  | zero =>
    simp only [pow_zero,zero_mul,Nat.cast_zero]
    intro y a
    change (1 : Action O y.val) * AddMonoid.End.mulLeft a - AddMonoid.End.mulLeft a * 1 = 0
    rw [one_mul,mul_one,sub_self]
  | succ N ih =>
    rw [pow_succ,Nat.succ_mul,Nat.cast_add]
    exact filtration_mul O ih P.property

lemma iterateDrop (x : U) (P : filtration O U d) (h : annihilatesGradedAt O F x d P)
    (N : ℕ) (i : V ≤ U) (hx : x.val ∈ V) (k : ℤ) (m : Sections M V) (hm : m ∈ F V k) :
    inPieceAt O F ⟨x.val,hx⟩ (k + N*((d : ℤ)-1))
      ((operatorSheaf O).obj.map (homOfLE i).op (P.val ^ N) • m) := by
  induction N with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul,add_zero]
    change inPieceAt O F _ k ((1 : Scalars (operatorSheaf O) V) • m)
    rw [one_smul]
    exact ⟨V,le_rfl,hx,by rwa [StrictProof.rid]⟩
  | succ N ih =>
    obtain ⟨W,w,hw,g⟩ := ih
    obtain ⟨T,t,ht,b⟩ := h W (w.trans i) hw _ _ g
    rw [show k + (↑(N+1 : ℕ) : ℤ)*(d-1 : ℤ) = k + N*((d : ℤ)-1)+d-1 by push_cast; ring]
    refine ⟨T,t.trans w,ht,?_⟩
    rw [← StrictProof.rr w t,pow_succ']
    let R : Scalars (operatorSheaf O) V := restrictOp O (homOfLE i) P.val
    let a := (operatorSheaf O).obj.map (homOfLE i).op (P.val ^ N) • m
    change restrict M t (restrict M w ((R * (operatorSheaf O).obj.map (homOfLE i).op
      (P.val ^ N)) • m)) ∈ _
    rw [mul_smul]
    have eq : restrict M w (R • a) = (operatorSheaf O).obj.map (homOfLE w).op R • restrict M w a :=
      M.val.map_smul (homOfLE w).op R a
    rw [eq]
    exact b

lemma transfer {c : ℕ} (hg : filteredOn O G C) (v : V ≤ C)
    (f : Shift F G V c) (g : Shift G F V c) : transfers O F G V c := by
  intro W w x d P hp N hn
  refine ⟨⟨_,powOrder P N⟩,rfl,?_⟩
  intro U i hx k m hm
  obtain ⟨T,t,ht,h⟩ := iterateDrop x P hp N i hx _ m (g U (i.trans w) k hm)
  have tv := t.trans (i.trans w)
  refine ⟨T,t,ht,?_⟩
  apply (hg.1 T (tv.trans v) _).2.2.2.2.1 _ _ (f T tv _ h)
  push_cast
  rw [mul_sub,mul_one]
  omega

end CharProof
open CharProof

theorem compareGood : comparisonType.{u} := by
  intro X A O M F G B C hf hg x
  obtain ⟨U,hu,u,a,f⟩ := shiftExists hf hg x
  obtain ⟨V,hv,v,b,g⟩ := shiftExists hg hf ⟨x.val,x.property.2,x.property.1⟩
  have t : U ⊓ V ≤ B ⊓ C := inf_le_left.trans u
  have f' := enlarge hg.1 (u.trans inf_le_right) f (show U ⊓ V ≤ U from inf_le_left) (le_max_left a b)
  have g' := enlarge hf.1 (v.trans inf_le_right) g (show U ⊓ V ≤ V from inf_le_right) (le_max_right a b)
  refine ⟨U ⊓ V,⟨hu,hv⟩,t,max a b,?_,transfer hg.1 (t.trans inf_le_right) f' g',
    transfer hf.1 (t.trans inf_le_left) g' f'⟩
  intro W w k
  exact ⟨by simpa using f' W w (k-max a b),g' W w k⟩

namespace CharProof
open Jets Symbols SymbolSpec JetSpec
variable {X : TopCat.{u}} {A : ComplexAtlas X} {O : HolomorphicRingSheaf A}
  {M : Modules (operatorSheaf O)} {U V W B C : Opens X} {F G : Pieces O M}
  {n m d : ℕ} {e : coordinateChart A n}

lemma divided (h : U ≤ chartDomain e) (x : U) (ζ : Cn n) (P : filtration O U d)
    (hx : x.val ∈ V) (s : Scalars O.ring V)
    (hs : ∀ y : V, O.eval V s y =
        cotangentPairing ζ (e.val y.val - e.val x.val) ^ d / (d.factorial : ℂ)) :
    ev O e x.val (h x.property) (P.val.val x (germ O.ring.obj V x.val hx s)) =
      symbol O e d P.val x ζ := by
  let c := (d.factorial : ℂ)⁻¹
  have eq : E O e x.val (h x.property) (germ O.ring.obj V x.val hx s) =
      K n c * linearPart ζ ^ d := by
    apply Subtype.ext
    refine ((chartGerms O e x.val (h x.property)).2.2.choose_spec V hx s
      (fun z => cotangentPairing ζ (z - e.val x.val) ^ d / (d.factorial : ℂ))
      (Eventually.of_forall fun y hy => hs ⟨y,hy⟩)).trans ?_
    change _ = (K n c).val * (linearPart ζ).val ^ d
    rw [linVal]
    change _ = (fun z : Cn n => c * cotangentPairing ζ z ^ d :
      Filter.Germ (𝓝 (0 : Cn n)) ℂ)
    simp only [add_sub_cancel_right,div_eq_inv_mul,c]
  rw [show germ O.ring.obj V x.val hx s = (E O e x.val (h x.property)).symm
      (K n c * linearPart ζ ^ d) from (RingEquiv.eq_symm_apply _).mpr eq]
  change functional O e x P.val h _ = _
  rw [fLinear,fTest,← mul_assoc,inv_mul_cancel₀ (facNZ d),one_mul]

lemma vanish (h : U ≤ chartDomain e) (x : U) (ζ : Cn n) (P : filtration O U d) :
    symbolVanishes O e x ζ d P ↔ symbol O e d P.val x ζ = 0 := by
  constructor
  · rintro ⟨V,hx,_,_,s,t,hs,eq,z⟩
    rw [← divided h x ζ P hx s hs,eq,evalG,z]
  intro z
  let g := fun y => (pairMap ζ (y - e.val x.val)) ^ d / (d.factorial : ℂ)
  have hg : Differentiable ℂ g := by
    have h1 : Differentiable ℂ (fun y : Cn n => pairMap ζ (y - e.val x.val)) :=
      (pairMap ζ).differentiable.comp (differentiable_id.sub_const (e.val x.val))
    simp only [g,div_eq_mul_inv]
    exact (h1.pow d).mul_const _
  have H : (fun y : U => g (e.val y.val)) ∈ holo O U := by
    apply holoLocal O e h
    intro y
    exact ⟨g,Set.univ,isOpen_univ,trivial,(holomorphicIff isOpen_univ).mpr hg.differentiableOn,
      Eventually.of_forall fun _ _ => rfl⟩
  obtain ⟨s,hs⟩ := H
  obtain ⟨t,ht⟩ := (operator_regular O P.val).2 (𝟙 U) s
  have a (y : U) : O.eval U s y =
      cotangentPairing ζ (e.val y.val - e.val x.val) ^ d / (d.factorial : ℂ) := by
    simp only [hs,g,pairApply]
  refine ⟨U,x.property,h,le_rfl,s,t,a,ht x,?_⟩
  have b := divided h x ζ P x.property s a
  have q : P.val.val x (germ O.ring.obj U x.val x.property s) =
      germ O.ring.obj U x.val x.property t := ht x
  rwa [q,evalG,z] at b

def cut (i : V ≤ U) (P : filtration O U d) : filtration O V d :=
  ⟨OperatorSpec.restrictOp O (homOfLE i) P.val,fun y => P.property (homOfLE i y)⟩

lemma annCut (i : V ≤ U) (x : V) (P : filtration O U d)
    (h : annihilatesGradedAt O F (homOfLE i x) d P) :
    annihilatesGradedAt O F x d (cut i P) :=
  fun W w => h W (w.trans i)

def Test (O : HolomorphicRingSheaf A) {M : Modules (operatorSheaf O)} (F : Pieces O M)
    (e : coordinateChart A n) (x : X) (ζ : Cn n) (V : Opens X) : Prop :=
  ∀ (W : Opens X), W ≤ V → ∀ (hx : x ∈ W) (d : ℕ) (P : filtration O W d),
    annihilatesGradedAt O F ⟨x,hx⟩ d P → symbol O e d P.val ⟨x,hx⟩ ζ = 0

lemma testIff (x : chartDomain e) (ζ : Cn n) (hv : x.val ∈ V)
    (v : V ≤ B) (ve : V ≤ chartDomain e) :
    (x,ζ) ∈ characteristicSet O F e B ↔ Test O F e x.val ζ V := by
  constructor
  · intro H W w hx d P hp
    exact (vanish (w.trans ve) _ _ P).mp (H.2 W (w.trans v) hx d P hp)
  intro H
  refine ⟨v hv,?_⟩
  intro U u hx d P hp
  have i : U ⊓ V ≤ U := inf_le_left
  have j : U ⊓ V ≤ V := inf_le_right
  let y : ↥(U ⊓ V) := ⟨x.val,hx,hv⟩
  obtain ⟨T,ht,te,t,s,g,a,b,c⟩ := (vanish (j.trans ve) y ζ (cut i P)).mpr
    (H _ j y.property d _ (annCut i y P hp))
  exact ⟨T,ht,te,t.trans i,s,g,a,b,c⟩

lemma symbolPow (h : U ≤ chartDomain e) (P : filtration O U d) (N : ℕ) :
    symbol O e ((N+1)*d) (P.val ^ (N+1)) = symbol O e d P.val ^ (N+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul (N+1),pow_succ P.val (N+1),pow_succ _ (N+1)]
    exact (symMul O e h ⟨_,powOrder P (N+1)⟩ P).trans (congrArg (· * symbol O e d P.val) ih)

lemma testTransfer {c : ℕ} (v : V ≤ chartDomain e) (t : transfers O F G V c)
    {x : X} {ζ : Cn n} (a : Test O G e x ζ V) : Test O F e x ζ V := by
  intro W w hx d P hp
  obtain ⟨Q,eq,hq⟩ := t W w ⟨x,hx⟩ d P hp (2*c+1) le_rfl
  have z := a W w hx _ Q hq
  rw [eq,symbolPow (w.trans v) P (2*c),Pi.pow_apply,Pi.pow_apply] at z
  exact eq_zero_of_pow_eq_zero z

lemma independent (hf : goodOn O F B) (hg : goodOn O G C)
    (x : chartDomain e) (ζ : Cn n) (hb : x.val ∈ B) (hc : x.val ∈ C) :
    (x,ζ) ∈ characteristicSet O F e B ↔ (x,ζ) ∈ characteristicSet O G e C := by
  obtain ⟨V,hv,v,c,_,f,g⟩ := compareGood O M F G B C hf hg ⟨x.val,hb,hc⟩
  let W := V ⊓ chartDomain e
  have w : W ≤ V := inf_le_left
  have we : W ≤ chartDomain e := inf_le_right
  have hw : x.val ∈ W := ⟨hv,x.property⟩
  rw [testIff x ζ hw (w.trans (v.trans inf_le_left)) we,
      testIff x ζ hw (w.trans (v.trans inf_le_right)) we]
  exact ⟨testTransfer (c := c) we (fun T t => g T (t.trans w)),
    testTransfer (c := c) we (fun T t => f T (t.trans w))⟩

lemma scaleSymbol (h : U ≤ chartDomain e) (P : filtration O U d) (x : U)
    (ζ : Cn n) (c : ℂ) :
    symbol O e d P.val x (c • ζ) = c ^ d * symbol O e d P.val x ζ := by
  obtain ⟨a,ha,-⟩ := Jets.normalForm O e U h d P
  rw [symNormal O e h P a ha,topValue,topValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  split
  · rename_i eq
    simp only [multiPow,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,eq]
    ring
  · rw [mul_zero]

lemma conic (x : chartDomain e) (ζ : Cn n)
    (a : (x,ζ) ∈ characteristicSet O F e B) (c : ℂ) :
    (x,c • ζ) ∈ characteristicSet O F e B := by
  have h : x.val ∈ B ⊓ chartDomain e := ⟨a.1,x.property⟩
  apply (testIff x _ h inf_le_left inf_le_right).mpr
  intro W w hx d P hp
  rw [scaleSymbol (w.trans inf_le_right) P,
    (testIff x ζ h inf_le_left inf_le_right).mp a W w hx d P hp,mul_zero]

lemma transition (f : coordinateChart A m) (x : ↥(chartDomain e ⊓ chartDomain f))
    (ζ : Cn m) (hb : x.val ∈ B) :
    (⟨x.val,x.property.1⟩,cotangentChange e f x ζ) ∈ characteristicSet O F e B ↔
    (⟨x.val,x.property.2⟩,ζ) ∈ characteristicSet O F f B := by
  let V := B ⊓ (chartDomain e ⊓ chartDomain f)
  have hv : x.val ∈ V := ⟨hb,x.property⟩
  have v : V ≤ chartDomain e ⊓ chartDomain f := inf_le_right
  rw [testIff _ _ hv inf_le_left (v.trans inf_le_left),
    testIff _ _ hv inf_le_left (v.trans inf_le_right)]
  constructor <;> intro a W w hx d P hp
  · exact (changeSymbol O e ⟨x.val,hx⟩ f (w.trans v) P ζ).symm.trans (a W w hx d P hp)
  · exact (changeSymbol O e ⟨x.val,hx⟩ f (w.trans v) P ζ).trans (a W w hx d P hp)

end CharProof

theorem goodFiltrations : characteristicType.{u} := by
  refine ⟨goodSupport,compareGood,?_⟩
  intro X A O M hM
  constructor
  · intro x
    obtain ⟨U,hx,r,s,hs⟩ := hM.1 x
    exact ⟨U,hx,_,(generatedGood O M (fun _ => 0) s hs).1⟩
  let S : ∀ {n : ℕ} (e : coordinateChart A n), Set (↥(chartDomain e) × Cn n) :=
    fun {_} e => {z | ∃ (B : Opens X) (F : Pieces O M), goodOn O F B ∧
      z ∈ characteristicSet O F e B}
  refine ⟨@S,?_,?_,?_⟩
  · intro F B hf n e
    ext ⟨x,ζ⟩
    constructor
    · exact fun h => ⟨h.1,B,F,hf,h⟩
    rintro ⟨hb,C,G,hg,h⟩
    exact (independent hf hg x ζ hb h.1).mpr h
  · rintro n e x ζ ⟨B,F,hf,a⟩ c
    exact ⟨B,F,hf,conic x ζ a c⟩
  · intro n m e f x ζ
    constructor
    · rintro ⟨B,F,hf,a⟩
      exact ⟨B,F,hf,(transition (e := e) f x ζ a.1).mp a⟩
    · rintro ⟨B,F,hf,a⟩
      exact ⟨B,F,hf,(transition (e := e) f x ζ a.1).mpr a⟩

end JointExpansions.AN19
