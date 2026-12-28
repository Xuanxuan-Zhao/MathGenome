import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RankDrop
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TraceDescent
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.NoDefect
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoarseTame
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointFoundations.FND03.Valued
open RankOne IntermediateField
universe u
open private projection fvMem fvInv resLift liftUnit coarseLift refineLift square embMem
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Coarsening
open private residueComposite from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.NoDefect
open private zeroMaximal immediateFactors from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.WildTower
namespace Drop
variable {K H : Type u} [Field K] [Field H]
  {A W : ValuationSubring K} {B T : ValuationSubring H} {f : K →+* H}

lemma topValue (x : Kˣ) : finiteValue (⊤ : ValuationSubring K) x = 0 := by
  apply le_antisymm _ ((fvMem _ x).mp (ValuationSubring.mem_top _))
  rw [← neg_nonneg, ← fvInv, ← fvMem]
  exact ValuationSubring.mem_top _

lemma trivialSurj (h : IsValuedEmbedding A B f) (ha : A = ⊤) (hi : Immediate h) :
    Function.Surjective f := by
  subst A
  have z (x : H) (hx : x ≠ 0) : value B x = 0 := by
    let y := Units.mk0 x hx
    obtain ⟨g,e⟩ := hi.1 (finiteValue B y)
    obtain ⟨a,rfl⟩ := finiteValue_surjective _ g
    rw [topValue,(side_embeddings h).2.2.1] at e
    change value B y = 0
    rw [value_unit,← e]
    rfl
  intro x
  by_cases hx : x = 0
  · exact ⟨0,(map_zero _).trans hx.symm⟩
  obtain ⟨a,lt⟩ := immediate_improve h hi x hx
  refine ⟨a,by_contra fun ne => ?_⟩
  rw [z x hx,z _ (sub_ne_zero.mpr (Ne.symm ne))] at lt
  exact lt_irrefl _ lt

lemma bound {n : ℕ} (C : Fin (n+1) → ValuationSubring K)
    (base : ∀ i, A ≤ C i) (inc : StrictMono C) : (n : ℕ∞) ≤ valuationRank A := by
  choose p ps pm pe using fun i => projection (base i)
  have ker (i) (x : Kˣ) : finiteValue A x ∈ (p i).ker ↔
      (x : K) ∈ C i ∧ ((x⁻¹ : Kˣ) : K) ∈ C i := by
    rw [AddMonoidHom.mem_ker,pe,fvMem,fvMem,fvInv,neg_nonneg,eq_comm,le_antisymm_iff]
  unfold valuationRank
  apply le_iSup_of_le n
  refine le_iSup_of_le (show ∃ c : Fin (n+1) → AddSubgroup (Gamma A),
    StrictMono c ∧ ∀ i, Set.OrdConnected (c i : Set (Gamma A)) from
      ⟨fun i => (p i).ker,?_,?_⟩) le_rfl
  · intro i j ij
    have lt := inc ij
    constructor
    · intro g hg
      obtain ⟨x,rfl⟩ := finiteValue_surjective A g
      exact (ker j x).mpr (And.imp (fun e => lt.le e) (fun e => lt.le e) ((ker i x).mp hg))
    · intro ge
      apply lt.not_ge
      intro x hx
      by_cases z : x = 0
      · exact z.symm ▸ (C i).zero_mem
      rcases (C i).mem_or_inv_mem x with a|a
      · exact a
      exact ((ker i (Units.mk0 x z)).mp
        (ge ((ker j (Units.mk0 x z)).mpr ⟨hx,lt.le a⟩))).1
  · intro i
    constructor
    intro a ha b hb t ht
    exact le_antisymm ((pm i ht.2).trans_eq (AddMonoidHom.mem_ker.mp hb))
      ((AddMonoidHom.mem_ker.mp ha).symm.trans_le (pm i ht.1))

lemma extremum {X : Type*} [PartialOrder X] (hr : valuationRank A < ⊤)
    (F : X → ValuationSubring K) (base : ∀ x, A ≤ F x)
    (ord : StrictMono F ∨ StrictAnti F) (a : X) : ∃ x : X, ∀ y, ¬ x < y := by
  by_contra! bad
  choose g hg using bad
  let c : ℕ → X := Nat.rec a (fun _ x => g x)
  have cm : StrictMono c := strictMono_nat_of_lt_succ fun i => hg (c i)
  obtain ⟨n,hn⟩ := ENat.exists_nat_gt hr.ne
  apply hn.not_ge
  rcases ord with m|m
  · exact bound (fun i => F (c i.val)) (fun _ => base _) (fun _ _ h => m (cm h))
  · exact bound (fun i => F (c (n - i.val))) (fun _ => base _)
      (fun i j h => m (cm (by omega)))

end Drop
open Drop

theorem rankZero : Laws.rankZero.{u} := by
  intro K H _ _ _ A B h hr hi
  refine trivialSurj h ?_ hi
  by_contra ne
  have m : StrictMono (![A,⊤] : Fin (1+1) → ValuationSubring K) := by
    intro i j lt
    fin_cases i <;> fin_cases j <;> first | exact lt_top_iff_ne_top.mpr ne | contradiction
  have t := bound (A := A) _ (fun i => by fin_cases i <;> simp) m
  simp [hr] at t

namespace Drop
variable {K H : Type u} [Field K] [Field H]
  {A W : ValuationSubring K} {B T : ValuationSubring H} {f : K →+* H}
  {U : ValuationSubring (Residue W)} {V : ValuationSubring (Residue T)}

lemma splitImmediate (h : IsValuedEmbedding A B f) (hi : Immediate h)
    (c : Composite A W U) (d : Composite B T V) (a : IsValuedEmbedding W T f)
    (b : IsValuedEmbedding U V (residueMap a)) :
    Function.Surjective (valueMap a) ∧ Immediate b := by
  obtain ⟨p,i,_,_,_,ik,_,pe,ie⟩ := compositionValues c
  obtain ⟨q,j,qs,_,jm,jk,_,qe,je⟩ := compositionValues d
  have sq := square h a pe qe
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := qs x
    obtain ⟨z,rfl⟩ := hi.1 y
    exact ⟨p z,(sq z).symm⟩
  · intro x
    obtain ⟨z,hz⟩ := hi.1 (j x)
    have m : z ∈ i.range := by
      rw [ik,AddMonoidHom.mem_ker]
      apply (side_embeddings a).1
      rw [(side_embeddings a).2.2.1]
      change valueHom a (p z) = 0
      rw [← sq,show valueHom h z = j x from hz]
      exact AddMonoidHom.mem_ker.mp (jk ▸ (show j x ∈ j.range from ⟨x,rfl⟩))
    obtain ⟨g,rfl⟩ := m
    refine ⟨g,jm.injective ?_⟩
    obtain ⟨y,rfl⟩ := finiteValue_surjective U g
    obtain ⟨t,ht⟩ := liftUnit W y
    rw [← hz,valueMap_finiteValue,ie t y ht,valueMap_finiteValue]
    apply je
    exact (residueMap_residue a t).symm.trans (congrArg (residueMap a) ht)
  · obtain ⟨r,_,re⟩ := residueComposite c
    obtain ⟨s,ss,se⟩ := residueComposite d
    intro x
    obtain ⟨y,rfl⟩ := ss x
    obtain ⟨z,rfl⟩ := hi.2 y
    refine ⟨r z,?_⟩
    obtain ⟨t,rfl⟩ := IsLocalRing.residue_surjective z
    change _ = s (IsLocalRing.ResidueField.map (integralMap h) _)
    rw [IsLocalRing.ResidueField.map_residue,se,re,residueMap_residue,residueMap_residue]
    rfl

lemma rankOneOfMax (ne : A ≠ ⊤) (mx : ∀ W : ValuationSubring K, A < W → W = ⊤) :
    IsRankOne (Gamma A) := by
  constructor
  · by_contra! sub
    apply ne
    apply top_unique
    intro x _
    by_cases z : x = 0
    · exact z.symm ▸ A.zero_mem
    exact (fvMem A (Units.mk0 x z)).mpr (Subsingleton.elim _ _).le
  intro D hc hn
  obtain ⟨W,l,e,_,eq⟩ := coarsen A D (fun a x b ha hb ax xb => hc.out ha hb ⟨ax,xb⟩)
  have ker (x : Kˣ) : finiteValue A x ∈ D ↔ finiteValue W x = 0 := by
    rw [← QuotientAddGroup.eq_zero_iff,← e.map_eq_zero_iff,← eq x]
    rfl
  rcases l.eq_or_lt with rfl|lt
  · apply (hn _).elim
    apply eq_bot_iff.mpr
    intro g hg
    obtain ⟨x,rfl⟩ := finiteValue_surjective _ g
    exact AddSubgroup.mem_bot.mpr ((ker x).mp hg)
  apply top_unique
  intro g _
  obtain ⟨x,rfl⟩ := finiteValue_surjective _ g
  apply (ker x).mpr
  rw [mx W lt]
  exact topValue x

lemma refines (c : Composite A W U) {S : ValuationSubring (Residue W)}
    {R : ValuationSubring K} (d : Composite R W S) :
    A ≤ R ↔ U ≤ S := by
  constructor
  · intro l y hy
    obtain ⟨x,hx,rfl⟩ := resLift W y
    exact ((d x).mp (l ((c x).mpr ⟨hx,hy⟩))).2
  · intro l x hx
    obtain ⟨m,n⟩ := (c x).mp hx
    exact (d x).mpr ⟨m,l n⟩

lemma nextStage (c : Composite A W U) (hr : valuationRank A < ⊤) (ne : U ≠ ⊤) :
    ∃ S : ValuationSubring (Residue W), U ≤ S ∧ S ≠ ⊤ ∧ IsRankOne (Gamma S) := by
  let X := {S : ValuationSubring (Residue W) // U ≤ S ∧ S ≠ ⊤}
  choose F hF using fun x : X => (compose W x.val).exists
  have mono : StrictMono F := by
    intro x y lt
    exact ⟨(refines (hF x) (hF y)).mpr lt.le,
      fun le => lt.not_ge ((refines (hF y) (hF x)).mp le)⟩
  obtain ⟨x,hx⟩ := extremum hr F (fun x => (refines c (hF x)).mpr x.property.1)
    (.inl mono) ⟨U,le_rfl,ne⟩
  refine ⟨x.val,x.property.1,x.property.2,rankOneOfMax x.property.2 ?_⟩
  intro S lt
  by_contra ns
  exact hx ⟨S,x.property.1.trans lt.le,ns⟩ lt


lemma small {a b : Cardinal} (h : a + b ≤ 1) (ne : b ≠ 0) : a + b = 1 ∧ b = 1 := by
  have l := Cardinal.one_le_iff_ne_zero.mpr ne
  exact ⟨le_antisymm h (l.trans le_add_self),le_antisymm (le_add_self.trans h) l⟩

open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy

lemma generator [Algebra K H] {M : Type u} [Field M] [Algebra H M] [Algebra K M]
    [IsScalarTower K H M] {Z : ValuationSubring M}
    (h : IsValuedEmbedding A B (algebraMap K H)) (ht : Tame A)
    (hr : IsRankOne (Gamma A)) (hi : Immediate h) (fg : ValuedFunctionField h)
    (tr : Algebra.trdeg K H = 1) (hh : IsHenselization.{u,u,u} B Z) :
    ∃ x : M, Transcendental K x ∧ GeneratedHensel Z K x := by
  obtain ⟨p,hp⟩ := CharP.exists (Residue A)
  rcases CharP.char_is_prime_or_zero (Residue A) p with pr|rfl
  · exact traceDescent h ht hr p pr hp hi fg tr hh
  have hz := CharP.charP_to_charZero (Residue A)
  obtain ⟨i,im⟩ := Descent.immH hi hr hh
  have := hh.1
  have tm : Algebra.trdeg K M = 1 := by
    rw [← trdeg_add_eq K H,trdeg_eq_zero (R := H),add_zero,tr]
  have := trdeg_ne_zero_iff.mp (tm.trans_ne one_ne_zero)
  obtain ⟨x,hx⟩ := Algebra.Transcendental.transcendental (R := K) (A := M)
  refine ⟨x,hx,IK.generated_of_minimal hh.2.2.1 x ?_⟩
  intro N hn xm
  have tn : Algebra.trdeg K N ≠ 0 := by
    intro e
    have := trdeg_eq_zero_iff.mp e
    exact hx ((Algebra.IsIntegral.isIntegral (R := K) (⟨x,xm⟩ : N)).map N.val).isAlgebraic
  have alg : Algebra.IsAlgebraic N M := by
    apply trdeg_eq_zero_iff.mp
    by_contra nz
    have bad := (add_le_add (Cardinal.one_le_iff_ne_zero.mpr tn)
      (Cardinal.one_le_iff_ne_zero.mpr nz)).trans_eq ((trdeg_add_eq K N).trans tm)
    norm_num at bad
  have j := restrict_extension i N
  have k : IsValuedEmbedding (Z.comap (algebraMap N M)) Z (algebraMap N M) :=
    extends_iff_comap.mpr rfl
  have cz := charZero_of_injective_ringHom (residueMap j).injective
  intro y
  obtain ⟨a,rfl⟩ := zeroMaximal k hn cz (immediateFactors j k im).2 y
  exact a.property

lemma oneVariable [Algebra K H] (h : IsValuedEmbedding A B (algebraMap K H))
    (ht : Tame A) (hi : Immediate h) (fg : ValuedFunctionField h)
    (tr : Algebra.trdeg K H = 1) (c : Composite A W U) (d : Composite B T V)
    (a : IsValuedEmbedding W T (algebraMap K H)) (b : IsValuedEmbedding U V (residueMap a))
    (ns : ¬ Function.Surjective (residueMap a)) :
    letI := (residueMap a).toAlgebra
    ValuedFunctionField b ∧ Algebra.trdeg (Residue W) (Residue T) = 1 := by
  let := (residueMap a).toAlgebra
  have ne : Algebra.trdeg (Residue W) (Residue T) ≠ 0 := fun z =>
    ns (TraceDescent.maximal (tame_composite c ht).2 _ _ b
      (trdeg_eq_zero_iff.mp z) (splitImmediate h hi c d a b).2)
  have ineq : rationalRank a + Algebra.trdeg (Residue W) (Residue T) ≤ 1 :=
    (Gauss.inequality a).trans_eq tr
  obtain ⟨e,t⟩ := small ineq ne
  exact ⟨(finiteSides a fg (tr.trans e.symm)).2,t⟩

def Bad (A : ValuationSubring K) (B : ValuationSubring H) (f : K →+* H)
    (W : ValuationSubring K) : Prop :=
  A ≤ W ∧ ∃ T : ValuationSubring H, B ≤ T ∧ ∃ a : IsValuedEmbedding W T f,
    ¬ Function.Surjective (residueMap a)

lemma initial (ns : ¬ Function.Surjective f) : Bad A B f ⊤ := by
  have a : IsValuedEmbedding ⊤ ⊤ f := embMem (fun _ => iff_of_true
    (ValuationSubring.mem_top _) (ValuationSubring.mem_top _))
  refine ⟨le_top,⊤,le_top,a,fun s => ns (trivialSurj a rfl ⟨?_,s⟩)⟩
  intro x
  obtain ⟨y,rfl⟩ := finiteValue_surjective _ x
  exact ⟨0,(side_embeddings a).2.2.1.trans (topValue y).symm⟩

lemma minimum (hr : valuationRank A < ⊤) (ns : ¬ Function.Surjective f) :
    ∃ W, Bad A B f W ∧ ∀ R, R < W → ¬ Bad A B f R := by
  let X := {W // Bad A B f W}
  obtain ⟨x,m⟩ := extremum (X := Xᵒᵈ) hr (fun x => (OrderDual.ofDual x).val)
    (fun x => (OrderDual.ofDual x).property.1) (.inr (fun _ _ h => h))
    (OrderDual.toDual ⟨⊤,initial ns⟩)
  exact ⟨_,(OrderDual.ofDual x).property,fun R lt bad =>
    m (OrderDual.toDual ⟨R,bad⟩) lt⟩

lemma afterDrop (c : Composite A W U) (d : Composite B T V)
    (a : IsValuedEmbedding W T f) (mn : ∀ R, R < W → ¬ Bad A B f R)
    {S : ValuationSubring (Residue W)} {J : ValuationSubring (Residue T)}
    (us : U ≤ S) (vj : V ≤ J) (ne : S ≠ ⊤)
    (k : IsValuedEmbedding S J (residueMap a)) :
    Function.Surjective (residueMap k) := by
  obtain ⟨R,r⟩ := (compose W S).exists
  obtain ⟨P,p⟩ := (compose T J).exists
  have l : R < W := by
    refine lt_of_le_of_ne r.le ?_
    intro e
    apply ne
    apply top_unique
    intro y _
    obtain ⟨x,hx,rfl⟩ := resLift W y
    exact ((r x).mp (e.symm ▸ hx)).2
  have j := (refineLift r p a).mpr k
  have js : Function.Surjective (residueMap j) := by
    by_contra n
    exact mn R l ⟨(refines c r).mpr us,P,(refines d p).mpr vj,j,n⟩
  obtain ⟨m,_,me⟩ := residueComposite r
  obtain ⟨n,ns,nt⟩ := residueComposite p
  intro y
  obtain ⟨z,rfl⟩ := ns y
  obtain ⟨x,rfl⟩ := js z
  obtain ⟨t,rfl⟩ := IsLocalRing.residue_surjective x
  refine ⟨m (IsLocalRing.residue R t),?_⟩
  change _ = n (IsLocalRing.ResidueField.map (integralMap j) _)
  rw [IsLocalRing.ResidueField.map_residue,nt,me,residueMap_residue,residueMap_residue]
  rfl

end Drop

set_option maxHeartbeats 1000000 in
theorem rankDrop : Laws.rankDrop.{u} := by
  intro K H _ _ _ A B h ht hr _ _ _ hi fg tr
  have ns : ¬ Function.Surjective (algebraMap K H) := by
    intro s
    have : Module.Finite K H := Module.Finite.of_surjective (Algebra.linearMap K H) s
    exact zero_ne_one (trdeg_eq_zero.symm.trans tr)
  obtain ⟨W,⟨aw,T,bt,a,n⟩,mn⟩ := minimum (B := B) hr ns
  obtain ⟨U,c⟩ := (induce A W aw).exists
  obtain ⟨V,d⟩ := (induce B T bt).exists
  have b := (refineLift c d a).mp h
  obtain ⟨va,ib⟩ := splitImmediate h hi c d a b
  have tu := (tame_composite c ht).2
  let := (residueMap a).toAlgebra
  obtain ⟨fg',tr'⟩ := oneVariable h ht hi fg tr c d a b n
  obtain ⟨S,us,ne,rs⟩ := nextStage c hr (fun e => n (trivialSurj b e ib))
  obtain ⟨D,e⟩ := (induce U S us).exists
  obtain ⟨J,vj,k⟩ := coarseLift e b
  obtain ⟨E,g⟩ := (induce V J vj).exists
  have j := (refineLift e g k).mp b
  have ik : Immediate k := ⟨(splitImmediate b ib e g k j).1,afterDrop c d a mn us vj ne k⟩
  have ts := (tame_composite e tu).1
  refine ⟨W,U,⟨T,a,V,b⟩,c,d,va,tu,S,D,⟨J,k,E,j⟩,e,g,ts,rs,
    immediate_rank k ik rs,ik,fg',tr',?_⟩
  intro M _ _ _ _ Z hh
  exact generator k ts rs ik fg' tr' hh

end JointFoundations.FND03.Valued
