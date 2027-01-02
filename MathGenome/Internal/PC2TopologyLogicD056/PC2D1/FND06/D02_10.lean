import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D02_10
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Infinitary
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PermutationSpace
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_03
import Mathlib.Logic.Equiv.Fintype

namespace PC2D1.FND06.Infinitary
open PermutationSpace Filter Topology Set
universe u v w z
variable {R : Type u} {F : Type v} {a : R → ℕ} {b : F → ℕ} {n k : ℕ}

namespace OrbitProof
variable {D : Type w} {E : Type z}

theorem conjunction {I : Type*} [Countable I] (p : I → Formula a b n) :
    ∃ q : Formula a b n, ∀ {D : Type w} (M : Model a b D) x,
      Sat M q x ↔ ∀ i, Sat M (p i) x := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨.top, fun M x => by simp [Sat]⟩
  | inr h =>
    obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
    exact ⟨.conj (p ∘ Function.invFun f), fun M x => by
      rw [Sat]
      constructor
      · intro H i
        obtain ⟨j,rfl⟩ := Function.invFun_surjective hf i
        exact H j
      · exact fun H j => H _⟩

noncomputable def signed (c : Prop) (p : Formula a b n) : Formula a b n := by
  classical
  exact if c then p else .neg p

theorem sat_signed (c : Prop) (p : Formula a b n) (M : Model a b D) x :
    Sat M (signed c p) x ↔ (c ↔ Sat M p x) := by
  by_cases h : c <;> simp [signed, h, Sat]

def Fits (t x : Fin n → ℕ) (g : SInf) := ∀ i, g (t i) = x i

theorem fits_open (t x : Fin n → ℕ) : IsOpen {g | Fits t x g} := by
  simp only [Fits, ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_discrete ({x i} : Set ℕ)).preimage (coordinate (t i))

theorem fits_append (s y : Fin k → ℕ) (t x : Fin n → ℕ) (g : SInf) :
    Fits (Fin.append s t) (Fin.append y x) g ↔ Fits s y g ∧ Fits t x g := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (i.castAdd n), fun i => by simpa using h (i.natAdd k)⟩
  · rintro ⟨h,l⟩ i
    cases i using Fin.addCases <;> simp [h _, l _]

theorem pattern (t x : Fin n → ℕ) :
    (∃ g, Fits t x g) ↔ ∀ i j, (t i = t j ↔ x i = x j) := by
  constructor
  · rintro ⟨g,h⟩ i j
    rw [← h i, ← h j, g.injective.eq_iff]
  · intro h
    choose r hr using (fun z : range t => z.property)
    have he : Function.Injective (x ∘ r) := by
      intro i j hij
      exact Subtype.ext ((hr i).symm.trans (((h _ _).mpr hij).trans (hr j)))
    obtain ⟨g,hg⟩ := Equiv.Perm.exists_extending_pair Subtype.val _ Subtype.val_injective he
    exact ⟨g, fun i => (hg ⟨t i,i,rfl⟩).trans ((h _ _).mp (hr _))⟩

theorem neighborhood {U : Set SInf} (ho : IsOpen U) {g : SInf} (hg : g ∈ U) :
    ∃ k, ∃ s : Fin k → ℕ, ∀ h, Fits s (g ∘ s) h → h ∈ U := by
  have hu := ho.mem_nhds hg
  rw [forward.isInducing.nhds_eq_comap, mem_comap] at hu
  obtain ⟨V,hV,sub⟩ := hu
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I,hI,T,hT,hsub⟩ := hV
  letI := hI.fintype
  let e := Fintype.equivFin I
  refine ⟨_, fun i => (e.symm i).val, fun h hh => sub (hsub ?_)⟩
  intro i hi
  have he : h i = g i := by simpa using hh (e ⟨i,hi⟩)
  change h i ∈ T i
  rw [he]
  exact mem_of_mem_nhds (hT i)

theorem witness {P : SInf → Prop} (hP : ∀ᶠ g in residual SInf, P g)
    {t x : Fin n → ℕ} {g} (hg : Fits t x g) : ∃ h, Fits t x h ∧ P h :=
  (dense_of_mem_residual hP).inter_open_nonempty _ (fits_open t x) ⟨g,hg⟩


def pair (p q : Formula a b n) : Formula a b n :=
  .conj fun i => if i = 0 then p else q

theorem sat_pair (M : Model a b D) (p q : Formula a b n) x :
    Sat M (pair p q) x ↔ Sat M p x ∧ Sat M q x := by
  rw [pair, Sat]
  exact ⟨fun h => ⟨h 0,h 1⟩, fun h i => by split <;> simp [h]⟩

theorem guard (t : Fin n → ℕ) (p : Formula a noFunc n) :
    ∃ q : Formula a noFunc n, ∀ (M : Str a) x,
      Sat (relational M) q x ↔ ((∃ g, Fits t x g) → Sat (relational M) p x) := by
  obtain ⟨r,hr⟩ := conjunction.{_,_,0} (a := a) (b := noFunc)
    (fun ij : Fin n × Fin n => signed (t ij.1 = t ij.2) (.eq (.var ij.1) (.var ij.2)))
  refine ⟨.neg (pair r (.neg p)), fun M x => ?_⟩
  rw [Sat, sat_pair, hr, Sat, pattern]
  simp only [Prod.forall, sat_signed, Sat, eval]
  tauto

local instance : MeasurableSpace SInf := borel _
local instance : BorelSpace SInf := ⟨rfl⟩

def Star (A : Set (Str a)) (M : Str a) (t x : Fin n → ℕ) :=
  ∀ᶠ g in residual SInf, Fits t x g → g⁻¹ • M ∈ A

def Good (A : Set (Str a)) := MeasurableSet A ∧
  ∀ n (t : Fin n → ℕ), ∃ p : Formula a noFunc n, ∀ M x,
    Sat (relational M) p x ↔ Star A M t x

variable [Countable R]

theorem complement {A : Set (Str a)} (ha : Good A) : Good Aᶜ := by
  refine ⟨ha.1.compl, fun n t => ?_⟩
  have aux (i : Σ k, Fin k → ℕ) : ∃ q : Formula a noFunc n, ∀ M x,
      Sat (relational M) q x ↔ ∀ y, (∃ g, Fits (Fin.append i.2 t) (Fin.append y x) g) →
        ¬ Star A M (Fin.append i.2 t) (Fin.append y x) := by
    obtain ⟨p,hp⟩ := ha.2 _ (Fin.append i.2 t)
    obtain ⟨r,hr⟩ := guard (Fin.append i.2 t) (.neg p)
    exact ⟨.all i.1 r, fun M x => by simp only [Sat, hr, hp]⟩
  choose q hq using aux
  obtain ⟨p,hp⟩ := conjunction.{_,_,0} q
  refine ⟨p, fun M x => ?_⟩
  simp only [hp,hq]
  constructor
  · intro H
    have hm : MeasurableSet {g : SInf | g⁻¹ • M ∈ A} :=
      ha.1.preimage (continuous_inv.smul continuous_const).measurable
    obtain ⟨U,ho,he⟩ := hm.residualEq_isOpen
    rw [eventuallyEqSet_iff] at he
    apply he.mono
    intro g hg hgx hmem
    obtain ⟨k,s,hs⟩ := neighborhood ho (hg.mp hmem)
    apply H ⟨k,s⟩ (g ∘ s) ⟨g,(fits_append ..).mpr ⟨fun _ => rfl,hgx⟩⟩
    exact he.mono fun h hh hf => hh.mpr (hs h ((fits_append ..).mp hf).1)
  · rintro H ⟨k,s⟩ y ⟨g,hg⟩ h
    obtain ⟨l,hl,h1,h2⟩ := witness (H.and h) hg
    exact h1 ((fits_append ..).mp hl).2 (h2 hl)

theorem intersection (A : ℕ → Set (Str a)) (h : ∀ i, Good (A i)) : Good (⋂ i, A i) := by
  refine ⟨MeasurableSet.iInter fun i => (h i).1, fun n t => ?_⟩
  choose p hp using fun i => (h i).2 n t
  refine ⟨.conj p, fun M x => ?_⟩
  simp only [Sat,hp,Star,mem_iInter]
  constructor
  · intro H
    exact (eventually_countable_forall.mpr H).mono fun g hg hf i => hg i hf
  · exact fun H i => H.mono fun g hg hf => hg hf i

theorem cylinder (r : R) (s : Fin (a r) → ℕ) (c : Bool) :
    Good {M : Str a | M r s = c} := by
  refine ⟨(measurableSet_singleton c).preimage
    ((measurable_pi_apply s).comp (measurable_pi_apply r)), fun n t => ?_⟩
  let p : Formula a noFunc (a r + n) :=
    signed (c = true) (.rel r fun i => .var (i.castAdd n))
  have hp (M : Str a) (y : Fin (a r) → ℕ) (x : Fin n → ℕ) :
      Sat (relational M) p (Fin.append y x) ↔ M r y = c := by
    simp only [p,sat_signed,Sat,eval,Fin.append_left,relational]
    cases c <;> simp
  obtain ⟨q,hq⟩ := guard (Fin.append s t) p
  refine ⟨.all _ q, fun M x => ?_⟩
  simp only [Sat,hq,hp]
  constructor
  · intro H
    exact Eventually.of_forall fun g hg =>
      H (g ∘ s) ⟨g,(fits_append ..).mpr ⟨fun _ => rfl,hg⟩⟩
  · rintro H y ⟨g,hg⟩
    obtain ⟨l,hl,hm⟩ := witness H hg
    obtain ⟨h1,h2⟩ := (fits_append ..).mp hl
    rw [← show l ∘ s = y from funext h1]
    exact hm h2

theorem good_of_borel {A : Set (Str a)} (ha : MeasurableSet A) : Good A := by
  have hu : Good (univ : Set (Str a)) := by
    refine ⟨MeasurableSet.univ, fun n t => ⟨.top, fun M x => ?_⟩⟩
    simp [Sat, Star]
  let m : MeasurableSpace (Str a) := {
    MeasurableSet' := Good
    measurableSet_empty := by simpa using complement hu
    measurableSet_compl := fun _ => complement
    measurableSet_iUnion := by
      intro f h
      simpa only [compl_iInter, compl_compl] using
        complement (intersection (fun i => (f i)ᶜ) (fun i => complement (h i))) }
  have h : @Measurable (Str a) (Str a) m MeasurableSpace.pi id := by
    apply measurable_pi_iff.mpr
    intro r
    apply measurable_pi_iff.mpr
    intro s
    apply measurable_to_countable'
    exact fun c => cylinder r s c
  exact h ha

theorem defineClass {A : Set (Str a)} (ha : MeasurableSet A)
    (hi : ∀ M ∈ A, ∀ g : SInf, g • M ∈ A) :
    ∃ p : Sentence a noFunc, ∀ M, M ∈ A ↔ Sat (relational M) p Fin.elim0 := by
  obtain ⟨p,hp⟩ := (good_of_borel ha).2 0 Fin.elim0
  refine ⟨p,fun M => ?_⟩
  rw [hp]
  constructor
  · exact fun h => Eventually.of_forall fun g _ => hi M h _
  · intro h
    obtain ⟨g,hg,hm⟩ := witness h (show Fits (n := 0) Fin.elim0 Fin.elim0 1 from fun i => i.elim0)
    simpa using hi _ (hm hg) g

theorem orbitSentence (M : Str a) :
    ∃ p : Sentence a noFunc, ∀ N, Sat (relational N) p Fin.elim0 ↔
      ∃ g : SInf, IsIso g M N := by
  have hm : Measurable (fun q : SInf × Str a => q.1 • q.2) :=
    continuous_smul.measurable
  have hb := (D02_01.borel_orbits hm).2.1 M
  obtain ⟨p,hp⟩ := defineClass hb (by
    rintro _ ⟨g,rfl⟩ h
    exact ⟨h*g,mul_smul ..⟩)
  exact ⟨p,fun N => (hp N).symm.trans (orbit_iff M N)⟩

end OrbitProof
open OrbitProof

theorem lopezEscobar : OrbitSpec.lopezEscobar.{u,v} := by
  intro R F a b _ _ A hi
  constructor
  · intro ha
    have hb := (coding a b).measurableSet_image' ha
    obtain ⟨p,hp⟩ := defineClass hb (by
      rintro _ ⟨M,hM,rfl⟩ g
      have hg := (smul_eq_iff g (graph M) _).mp rfl
      obtain ⟨N,hN⟩ := invariant a b g _ _ hg ⟨M,rfl⟩
      refine ⟨N,hi M N hM g ((isomorphism a b g M N).mpr ?_),hN⟩
      rw [hN]
      exact hg)
    exact ⟨back a b p,fun M => by rw [translation, ← hp, graph_injective.mem_set_image]⟩
  · rintro ⟨p,hp⟩
    rw [show A = {M | Sat M p Fin.elim0} from Set.ext hp]
    exact truthBorel a b p _

namespace OrbitProof
variable {D : Type w} {E : Type z} {T : Type*}

def Preserves (g : D → E) (M : Model a b D) (N : Model a b E) :=
  (∀ r t, M.1 r t = N.1 r (g ∘ t)) ∧
  (∀ f t, g (M.2 f t) = N.2 f (g ∘ t))

variable {M : Model a b D} {N : Model a b E} {g : D ≃ E}

theorem Preserves.trans {L : Model a b T} {e : E ≃ T} (h : Preserves g M N)
    (k : Preserves e N L) : Preserves (g.trans e) M L :=
  ⟨fun r t => (h.1 r t).trans (k.1 r _),
    fun f t => (congrArg e (h.2 f t)).trans (k.2 f _)⟩

theorem Preserves.symm (h : Preserves g M N) : Preserves g.symm N M := by
  constructor
  · intro r t
    simpa [← Function.comp_assoc] using (h.1 r (g.symm ∘ t)).symm
  · intro f t
    apply g.symm_apply_eq.mpr
    simpa [← Function.comp_assoc] using (h.2 f (g.symm ∘ t)).symm

theorem Preserves.term (h : Preserves g M N) (x : Fin n → D) (t : Term b n) :
    g (eval M x t) = eval N (g ∘ x) t := by
  induction t with
  | var i => rfl
  | app f ts ih =>
    rw [eval,eval,h.2]
    exact congrArg (N.2 f) (funext ih)

theorem Preserves.sat (h : Preserves g M N) (p : Formula a b n) (x : Fin n → D) :
    Sat M p x ↔ Sat N p (g ∘ x) := by
  induction p with
  | top => simp [Sat]
  | eq s t => rw [Sat,Sat,← h.term,← h.term,g.injective.eq_iff]
  | rel r ts => simp only [Sat,h.1,Function.comp_def,h.term]
  | neg p ih => rw [Sat,Sat,ih]
  | conj ps ih => simp only [Sat,ih]
  | all k p ih =>
    rw [Sat,Sat]
    have he (y : Fin k → D) : g ∘ Fin.append y x = Fin.append (g ∘ y) (g ∘ x) := by
      funext i
      cases i using Fin.addCases <;> simp
    simp only [ih,he]
    constructor
    · intro H y
      simpa [← Function.comp_assoc] using H (g.symm ∘ y)
    · exact fun H y => H _
  | one p ih =>
    rw [Sat,Sat]
    apply g.existsUnique_congr
    intro y
    rw [ih]
    have he : g ∘ Fin.cons y x = Fin.cons (g y) (g ∘ x) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he]

theorem Preserves.sentence (h : Preserves g M N) (p : Sentence a b) :
    Sat M p Fin.elim0 ↔ Sat N p Fin.elim0 := by
  rw [h.sat,show g ∘ (Fin.elim0 : Fin 0 → D) = Fin.elim0 from funext fun i => i.elim0]

theorem copy (M : Model a b D) (g : D ≃ E) : ∃ N, Preserves g M N := by
  refine ⟨(fun r t => M.1 r (g.symm ∘ t),fun f t => g (M.2 f (g.symm ∘ t))),?_⟩
  simp [Preserves,← Function.comp_assoc]

def someTuple (p : Formula a b n) : Sentence a b := .neg (.all n (.neg p))

theorem sat_someTuple (p : Formula a b n) (N : Model a b E) :
    Sat N (someTuple p) Fin.elim0 ↔ ∃ x, Sat N p x := by
  have he (x : Fin n → E) : Fin.append x Fin.elim0 = x := by
    funext i
    exact Fin.append_left x Fin.elim0 i
  simp [someTuple,Sat,he]

theorem distinct (a : R → ℕ) (b : F → ℕ) (n : ℕ) :
    ∃ p : Formula a b n, ∀ {E : Type z} (N : Model a b E) x,
      Sat N p x ↔ Function.Injective x := by
  obtain ⟨p,hp⟩ := conjunction.{u,v,z} (a := a) (b := b)
    (fun ij : Fin n × Fin n => signed (ij.1 = ij.2) (.eq (.var ij.1) (.var ij.2)))
  refine ⟨p, fun N x => ?_⟩
  simp only [hp,Prod.forall,sat_signed,Sat,eval]
  exact ⟨fun h i j => (h i j).mpr, fun h i j => h.eq_iff.symm⟩

theorem infinity (a : R → ℕ) (b : F → ℕ) :
    ∃ p : Sentence a b, ∀ {E : Type z} (N : Model a b E),
      Sat N p Fin.elim0 ↔ Infinite E := by
  choose p hp using distinct.{u,v,z} a b
  refine ⟨.conj fun n => someTuple (p n),fun {E} N => ?_⟩
  simp only [Sat,sat_someTuple,hp]
  constructor
  · intro h
    refine ⟨fun hf => ?_⟩
    letI := Fintype.ofFinite E
    obtain ⟨x,hx⟩ := h (Fintype.card E + 1)
    simpa using Fintype.card_le_of_injective x hx
  · intro h n
    exact ⟨_,(Infinite.natEmbedding E).injective.comp (Fin.val_injective (n := n))⟩

theorem onto (a : R → ℕ) (b : F → ℕ) (n : ℕ) :
    ∃ p : Formula a b n, ∀ {E : Type z} (N : Model a b E) x,
      Sat N p x ↔ Function.Surjective x := by
  obtain ⟨p,hp⟩ := conjunction.{u,v,z} (a := a) (b := b)
    (fun i : Fin n => Formula.neg (.eq (.var (i.natAdd 1)) (.var (Fin.castAdd n (0 : Fin 1)))))
  refine ⟨.all 1 (.neg p),fun N x => ?_⟩
  simp only [Sat,hp,eval,Fin.append_right,Fin.append_left,not_forall,not_not]
  exact ⟨fun H y => H (fun _ => y),fun H y => H _⟩

theorem diagram [Countable R] [Countable F] [Countable D]
    (M : Model a b D) (e : D ≃ Fin n) :
    ∃ p : Formula a b n, ∀ {E : Type z} (N : Model a b E) x,
      Sat N p x ↔ Preserves (x ∘ e) M N := by
  obtain ⟨p,hp⟩ := conjunction.{u,v,z} (a := a) (b := b)
    (fun i : Σ r, Fin (a r) → D =>
      signed (M.1 i.1 i.2 = true) (.rel i.1 fun j => .var (e (i.2 j))))
  obtain ⟨q,hq⟩ := conjunction.{u,v,z} (a := a) (b := b)
    (fun i : Σ f, Fin (b f) → D =>
      Formula.eq (.var (e (M.2 i.1 i.2))) (.app i.1 fun j => .var (e (i.2 j))))
  refine ⟨pair p q,fun N x => ?_⟩
  simp only [sat_pair,hp,hq,Sigma.forall,sat_signed,Sat,eval,Preserves,Function.comp_def]
  apply and_congr _ Iff.rfl
  refine forall_congr' fun r => forall_congr' fun t => ?_
  cases M.1 r t <;> simp

theorem finiteScott [Countable R] [Countable F] [Finite D] (M : Model a b D) :
    ∃ p : Sentence a b, ∀ {E : Type z} (N : Model a b E),
      Sat N p Fin.elim0 ↔ ∃ g : D ≃ E, Preserves g M N := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin D
  obtain ⟨p,hp⟩ := distinct.{u,v,z} a b n
  obtain ⟨q,hq⟩ := onto.{u,v,z} a b n
  obtain ⟨r,hr⟩ := diagram.{u,v,w,z} M e
  refine ⟨someTuple (pair (pair p q) r),fun {E} N => ?_⟩
  simp only [sat_someTuple,sat_pair,hp,hq,hr]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨e.trans (Equiv.ofBijective x hx),h⟩
  · rintro ⟨g,hg⟩
    refine ⟨g ∘ e.symm,(e.symm.trans g).bijective,?_⟩
    simpa [Function.comp_assoc] using hg

theorem infiniteScott [Countable R] [Countable F] [Countable D] [Infinite D]
    (M : Model a b D) :
    ∃ p : Sentence a b, ∀ {E : Type z} [Countable E] (N : Model a b E),
      Sat N p Fin.elim0 ↔ ∃ g : D ≃ E, Preserves g M N := by
  obtain ⟨_⟩ := nonempty_denumerable D
  obtain ⟨M',hm⟩ := copy M (Denumerable.eqv D)
  obtain ⟨p,hp⟩ := orbitSentence (graph M')
  obtain ⟨q,hq⟩ := infinity.{u,v,z} a b
  refine ⟨pair q (back a b p),fun {E} _ N => ?_⟩
  rw [sat_pair,hq]
  by_cases he : Infinite E
  · obtain ⟨_⟩ := nonempty_denumerable E
    obtain ⟨N',hn⟩ := copy N (Denumerable.eqv E)
    rw [and_iff_right he,hn.sentence,translation,hp]
    constructor
    · rintro ⟨g,hg⟩
      have h : Preserves g M' N' := (isomorphism a b g M' N').mpr hg
      exact ⟨_,(hm.trans h).trans hn.symm⟩
    · rintro ⟨g,hg⟩
      exact ⟨_,(isomorphism a b _ M' N').mp ((hm.symm.trans hg).trans hn)⟩
  · exact iff_of_false (fun h => he h.1) (fun ⟨g,_⟩ => he (Infinite.of_injective g g.injective))

end OrbitProof

theorem scott : OrbitSpec.scott.{u,v,w,z} := by
  intro R F a b _ _ D _ M
  cases finite_or_infinite D with
  | inl h =>
    obtain ⟨p,hp⟩ := finiteScott.{u,v,w,z} M
    exact ⟨p,fun N => hp N⟩
  | inr h => exact infiniteScott M

end PC2D1.FND06.Infinitary
