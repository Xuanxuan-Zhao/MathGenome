import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.AngularRetraction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PureExtension
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValuedInterpret

set_option linter.style.haveILetI false
noncomputable section
open FirstOrder FirstOrder.Language Cardinal
namespace JointFoundations.FND03.AngularRetraction
open ValuedSyntax Interpret RingTranslation
universe u v w z
variable {K : Type u} [Field K] {L : Type v} [Field L]
  {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}

private def ag : Code divLanguage addGroupLanguage 1 where
  dom := Atoms.uc.dom
  eq := Atoms.uc.eq
  op := fun {n} o => match n,o with
    | _, AddGroupFunc.zero => Atoms.uc.op GroupOp.zero
    | _, AddGroupFunc.neg => Atoms.uc.op GroupOp.neg
    | _, AddGroupFunc.add => Atoms.uc.op GroupOp.add
  rel := fun r => Empty.elim r

private lemma unitSat (s : Sat A) :
    IsSaturated addGroupLanguage (Additive Aˣ) (ℵ_ 1 : Cardinal.{0}) := by
  letI := divStructure A
  letI := groupModel Aˣ
  have h := Atoms.unitsCode A
  apply saturatedPresentation (K := divLanguage) (M := K) (c := ag)
    (C := fun x (a : Additive Aˣ) => unitRep A x a.toMul) s
  refine ⟨fun a => h.onto _,fun x => h.domain x,fun hx hy => h.equal hx hy,?_,
    fun r => Empty.elim r⟩
  intro n o x a y b hx hy
  change AddGroupFunc n at o
  cases o with
  | zero => exact h.func GroupOp.zero x (fun i => (a i).toMul) hx hy
  | neg => exact h.func GroupOp.neg x (fun i => (a i).toMul) hx hy
  | add => exact h.func GroupOp.add x (fun i => (a i).toMul) hx hy

private lemma extendMap (s : Sat B) {P : Type w} [CommGroup P] (m : P →* Lˣ) (t : P →* Bˣ)
    (ht : ∀ x y, m x = m y → t x = t y)
    (hp : ∀ (n : ℕ), 0 < n → ∀ x : Lˣ, x^n ∈ m.range → x ∈ m.range) :
    ∃ r : Lˣ →* Bˣ, ∀ a, r (m a) = t a := by
  let D := m.range.toAddSubgroup
  have hd : JointFoundations.FND03.Pure D := by
    intro n hn x hx
    exact ⟨⟨x,hp n hn x.toMul hx⟩,rfl⟩
  choose a ha using fun x : D => (show ∃ p, m p = x.val.toMul from x.property)
  let g : D →+ Additive Bˣ := {
    toFun := fun x => .ofMul (t (a x))
    map_zero' := by
      change t (a 0) = 1
      rw [← map_one t]
      apply ht
      rw [ha, map_one]
      rfl
    map_add' := by
      intro x y
      change t (a (x+y)) = t (a x) * t (a y)
      rw [← map_mul]
      apply ht
      rw [ha, map_mul, ha, ha]
      rfl }
  obtain ⟨r,hr⟩ := pureExtension D hd (unitSat s) g
  refine ⟨{ toFun := fun x => (r (.ofMul x)).toMul
            map_one' := r.map_zero
            map_mul' := fun x y => r.map_add (.ofMul x) (.ofMul y) }, fun p => ?_⟩
  let x : D := ⟨.ofMul (m p),p,rfl⟩
  exact (congrArg Additive.toMul (hr x)).trans (ht _ p (ha x))

private abbrev inc (A : ValuationSubring K) := Units.map A.subtype.toMonoidHom
private lemma zeroVal (A : ValuationSubring K) (x : Kˣ) :
    Valued.finiteValue A x = 0 ↔ ∃ u, inc A u = x := by
  have e : Valued.finiteValue A 1 = 0 := by
    exact Units.ext (map_one A.valuation)
  rw [← e, Valued.finiteValue_eq_iff]
  simp only [Units.val_one, div_one]
  exact exists_congr fun _ => ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩

private def valHom (A : ValuationSubring K) : Additive Kˣ →+ Valued.Gamma A where
  toFun x := Valued.finiteValue A x.toMul
  map_zero' := (zeroVal A 1).mpr ⟨1,map_one _⟩
  map_add' x y := Valued.finiteValue_mul A x.toMul y.toMul

private lemma angular (r : Kˣ →* Aˣ) (hr : ∀ u, r (inc A u) = u) :
    ∃ c : Angular A, Retracts A r c := by
  classical
  let c : K → Residue A := fun x => if h : x = 0 then 0 else
    IsLocalRing.residue A (r (Units.mk0 x h) : A)
  have hc (x : Kˣ) : c x = IsLocalRing.residue A (r x : A) := by
    simp [c,x.ne_zero]
  refine ⟨⟨c,?_,?_,by simp [c]⟩,hr,hc⟩
  · intro x y hx hy
    let a := Units.mk0 x hx
    let b := Units.mk0 y hy
    change c ↑(a*b) = c ↑a * c ↑b
    rw [hc,hc,hc,map_mul,Units.val_mul,map_mul]
  · intro x
    change c ↑(inc A x) = _
    rw [hc,hr]

theorem single : singleType.{u} := by
  intro K _ A s
  obtain ⟨r,hr⟩ := extendMap s (inc A) (MonoidHom.id Aˣ)
    (fun _ _ h => Units.ext (Subtype.ext (congrArg Units.val h))) (by
      intro n hn x hx
      apply (zeroVal A x).mp
      apply nsmul_right_injective hn.ne'
      dsimp only
      rw [nsmul_zero]
      change n • valHom A (.ofMul x) = _
      rw [← map_nsmul]
      exact (zeroVal A (x^n)).mpr hx)
  exact ⟨r,angular r hr⟩

private def times : ℕ → orderedGroup.Term (Fin 1 ⊕ Fin 1)
  | 0 => .func GroupOp.zero Fin.elim0
  | n+1 => .func GroupOp.add ![times n,.var (.inr 0)]

private lemma division (G : Type*) [AddCommGroup G] [LE G] (n : ℕ) (x : Fin 1 → G) :
    letI := orderedModel G
    (Formula.iExs (Fin 1) ((times n).equal (.var (.inl 0)))).Realize x ↔
      ∃ y, n • y = x 0 := by
  letI := orderedModel G
  have e (a : Fin 1 ⊕ Fin 1 → G) : (times n).realize a = n • a (.inr 0) := by
    induction n with
    | zero => rw [zero_smul]; rfl
    | succ n ih =>
      change (times n).realize a + a (.inr 0) = _
      rw [ih,succ_nsmul]
  rw [Formula.realize_iExs]
  simp only [Formula.realize_equal,e,Term.realize_var,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨a,h⟩ => ⟨a 0,h⟩,fun ⟨y,h⟩ => ⟨fun _ => y,h⟩⟩

theorem torsion : torsionType.{u,v} := by
  intro K _ L _ A B f h hs n hn g hg
  obtain ⟨a,ha⟩ := hg
  letI := orderedModel (Valued.Gamma A)
  letI := orderedModel (Valued.Gamma B)
  have e := hs.1 1 (Formula.iExs (Fin 1) ((times n).equal (.var (.inl 0)))) (fun _ => a)
  obtain ⟨b,hb⟩ := (division _ n _).mp (e.mpr ((division _ n _).mpr ⟨g,ha.symm⟩))
  let m : Valued.Gamma A →+ Valued.Gamma B := ⟨⟨Valued.valueMap h,(Valued.side_embeddings h).2.2.1⟩,
    Valued.valueMap_add h⟩
  refine ⟨b,nsmul_right_injective hn.ne' ?_⟩
  change n • m b = n • g
  rw [← map_nsmul,hb]
  exact ha

private lemma splitVal (h : Valued.IsValuedEmbedding A B f) (x : Lˣ) :
    Valued.finiteValue B x ∈ Set.range (Valued.valueMap h) ↔
      ∃ (u : Bˣ) (a : Kˣ), inc B u * Units.map f.toMonoidHom a = x := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨a,rfl⟩ := Valued.finiteValue_surjective A g
    rw [Valued.valueMap_finiteValue] at hg
    obtain ⟨u,hu⟩ := (Valued.finiteValue_eq_iff B _ _).mp hg.symm
    exact ⟨u,a,Units.ext ((eq_div_iff (Units.ne_zero _)).mp hu)⟩
  · rintro ⟨u,a,rfl⟩
    refine ⟨Valued.finiteValue A a,?_⟩
    rw [Valued.valueMap_finiteValue,Valued.finiteValue_mul,(zeroVal B _).mpr ⟨u,rfl⟩,zero_add]

theorem compatible : compatibleType.{u,v} := by
  intro K _ L _ A B f h hs s r c hr
  let i := Units.map f.toMonoidHom
  let j := Units.map (Valued.integralMap h).toMonoidHom
  let m : Bˣ × Kˣ →* Lˣ := ((inc B).comp (MonoidHom.fst _ _)) * (i.comp (MonoidHom.snd _ _))
  let t : Bˣ × Kˣ →* Bˣ := MonoidHom.fst _ _ * ((j.comp r).comp (MonoidHom.snd _ _))
  have ker (p) (e : m p = 1) : t p = 1 := by
    obtain ⟨u,a⟩ := p
    change inc B u * i a = 1 at e
    have ea : i a = inc B (u⁻¹) := by
      rw [map_inv]; exact eq_inv_of_mul_eq_one_right e
    have hv : Valued.finiteValue A a = 0 := by
      apply (Valued.side_embeddings h).1
      rw [Valued.valueMap_finiteValue,(Valued.side_embeddings h).2.2.1]
      exact (zeroVal B _).mpr ⟨_,ea.symm⟩
    obtain ⟨b,rfl⟩ := (zeroVal A _).mp hv
    change u * j (r (inc A b)) = 1
    rw [hr.1]
    apply Units.ext
    apply Subtype.ext
    exact congrArg Units.val e
  have ht (x y) (e : m x = m y) : t x = t y := by
    have k := ker (x/y) (by rw [map_div,e,div_self'])
    rwa [map_div,div_eq_one] at k
  have mem (x : Lˣ) : x ∈ m.range ↔ Valued.finiteValue B x ∈ Set.range (Valued.valueMap h) := by
    rw [splitVal h]
    exact ⟨fun ⟨p,hp⟩ => ⟨p.1,p.2,hp⟩,fun ⟨u,a,e⟩ => ⟨(u,a),e⟩⟩
  obtain ⟨q,hq⟩ := extendMap s m t ht (by
    intro n hn x hx
    apply (mem x).mpr
    apply torsion h hs n hn
    change n • valHom B (.ofMul x) ∈ _
    rw [← map_nsmul]
    exact (mem _).mp hx)
  have ext (u : Bˣ) (a : Kˣ) : q (inc B u * i a) = u * j (r a) := hq (u,a)
  obtain ⟨d,hd⟩ := angular q (fun u => by simpa using ext u 1)
  refine ⟨q,d,hd,ext,?_⟩
  intro x
  by_cases hx : x = 0
  · rw [hx,map_zero,d.property.2.2,c.property.2.2,map_zero]
  let a := Units.mk0 x hx
  have e : q (i a) = j (r a) := by simpa using ext 1 a
  change d.val ↑(i a) = Valued.residueMap h (c.val ↑a)
  rw [hd.2,hr.2,e]
  exact (IsLocalRing.ResidueField.map_residue (Valued.integralMap h) (r a : A)).symm

/- Interpret both fields in the pair, using one coordinate per element. -/
private abbrev PT (α : Type) := pairLang.Term α
private def small {α : Type} (t : PT α) : pairLang.Formula α :=
  .rel PairRel.small (fun _ => t.relabel Sum.inl)

private def fieldCode (dom : pairLang.Formula (Fin 1)) : Code pairLang divLanguage 1 where
  dom := dom
  eq := (Term.var (.inl 0)).equal (.var (.inr 0))
  op := fun o => (Term.func o (fun j => .var (.inl (j,0))) : PT _).equal (.var (.inr 0))
  rel := fun {n} r => match n,r with
    | _, Binary.symbol => .rel PairRel.div (fun j => .var (.inl (j,0)))

private abbrev subCode := fieldCode (small (.var 0))
private abbrev fullCode := fieldCode ((Term.var 0).equal (.var 0))
private def rep (f : K →+* L) (x : Fin 1 → L) (a : K) := x 0 = f a

private lemma present {E : Type w} [Field E] {C : ValuationSubring E}
    {g : E →+* L} (h : Valued.IsValuedEmbedding C B g) (f : K →+* L)
    (dom : pairLang.Formula (Fin 1))
    (hd : letI := pairModel B f
          ∀ x, dom.Realize x ↔ ∃ a, rep g x a) :
    letI := pairModel B f
    letI := divStructure C
    Presents (fieldCode dom) (rep g) := by
  letI := pairModel B f
  letI := divStructure C
  refine ⟨fun a => ⟨fun _ => g a,rfl⟩,hd,?_,?_,?_⟩
  · intro x y a b hx hy
    change x 0 = y 0 ↔ a = b
    rw [show x 0 = g a from hx, show y 0 = g b from hy,g.injective.eq_iff]
  · intro n o x a y b hx hy
    change Structure.funMap (L := pairLang) o (fun j => x j 0) = y 0 ↔ _
    unfold rep at hx hy
    rw [hy,show (fun j => x j 0) = g ∘ a from funext hx]
    refine Iff.trans ?_ (g.injective.eq_iff (a := Structure.funMap o a) (b := b))
    apply iff_of_eq
    apply congrArg (· = g b)
    change ringFunc n at o
    symm
    cases o
    · exact map_add g (a 0) (a 1)
    · exact map_mul g (a 0) (a 1)
    · exact map_neg g (a 0)
    · exact map_zero g
    · exact map_one g
  · intro n r x a hx
    change Binary n at r
    cases r
    change Valued.Divides B (x 0 0) (x 1 0) ↔ Valued.Divides C (a 0) (a 1)
    unfold rep at hx
    rw [hx,hx,h]

private lemma subPresent (h : Valued.IsValuedEmbedding A B f) :
    letI := pairModel B f
    letI := divStructure A
    Presents subCode (rep f) :=
  present h f _ fun _ => exists_congr fun _ => eq_comm

private lemma fullPresent (B : ValuationSubring L) (f : K →+* L) :
    letI := pairModel B f
    letI := divStructure B
    Presents fullCode (rep (RingHom.id L)) :=
  present (Valued.embedding_id B) f _ fun x => ⟨fun _ => ⟨x 0,rfl⟩,fun _ => rfl⟩

private def tr {J H : Language.{0,0}} (c : Code J H 1) {n : ℕ}
    (p : H.Formula (Fin n)) : J.Formula (Fin n) :=
  (c.formula p).relabel Prod.fst

private lemma tr_iff {J H : Language.{0,0}} {X : Type u} {Y : Type v}
    [J.Structure X] [H.Structure Y] {c : Code J H 1} {R : (Fin 1 → X) → Y → Prop}
    (hc : Presents c R) {n : ℕ} (p : H.Formula (Fin n)) (x : Fin n → X) (a : Fin n → Y)
    (hx : ∀ j, R (fun _ => x j) (a j)) :
    (tr c p).Realize x ↔ p.Realize a :=
  Formula.realize_relabel.trans (Code.formula_spec hc p (fun j _ => x j) a hx)

private def allOf {n : ℕ} (p : pairLang.Formula (Fin n)) : pairLang.Sentence :=
  (BoundedFormula.relabel Sum.inr p).alls

private lemma allOf_iff {F : Type*} [pairLang.Structure F] {n : ℕ}
    (p : pairLang.Formula (Fin n)) : F ⊨ allOf p ↔ ∀ x : Fin n → F, p.Realize x := by
  simp only [allOf, Sentence.Realize, BoundedFormula.realize_alls]
  exact forall_congr' fun _ => Formula.realize_relabel_sumInr p

private def agreement {H : Language.{0,0}} (c : Code divLanguage H 1) {n : ℕ}
    (p : H.Formula (Fin n)) : pairLang.Sentence :=
  allOf ((Formula.iInf fun j : Fin n => small (.var j)).imp
    ((tr subCode (Formula.iInf fun j : Fin n => c.dom.relabel (fun _ => j))).imp
      ((tr subCode (tr c p)).iff (tr fullCode (tr c p)))))

private lemma agreement_iff {H : Language.{0,0}} {c : Code divLanguage H 1}
    {X : Type w} {Y : Type z} [H.Structure X] [H.Structure Y]
    {R : (Fin 1 → K) → X → Prop} {T : (Fin 1 → L) → Y → Prop}
    (h : Valued.IsValuedEmbedding A B f)
    (a : letI := divStructure A; Presents c R)
    (b : letI := divStructure B; Presents c T)
    (m : X → Y) (hm : ∀ x y, R x y → T (f ∘ x) (m y)) :
    letI := pairModel B f
    (∀ n (p : H.Formula (Fin n)), L ⊨ agreement c p) ↔ Preserves H m := by
  letI := pairModel B f
  letI := divStructure A
  letI := divStructure B
  have step {n : ℕ} (p : H.Formula (Fin n)) :
      L ⊨ agreement c p ↔ ∀ x : Fin n → K, (∀ j, ∃ y, R (fun _ => x j) y) →
        ((tr c p).Realize x ↔ (tr c p).Realize (f ∘ x)) := by
    unfold agreement
    rw [allOf_iff]
    simp only [Formula.realize_imp, Formula.realize_iInf, Formula.realize_iff]
    have e (x : Fin n → K) (q : divLanguage.Formula (Fin n)) :
        (tr subCode q).Realize (f ∘ x) ↔ q.Realize x :=
      tr_iff (subPresent h) q _ x (fun _ => rfl)
    have d (x : Fin n → K) :
        (tr subCode (Formula.iInf fun j : Fin n => c.dom.relabel (fun _ => j))).Realize (f ∘ x)
          ↔ ∀ j, ∃ y, R (fun _ => x j) y := by
      rw [e,Formula.realize_iInf]
      exact forall_congr' fun j => Formula.realize_relabel.trans (a.domain _)
    have l (x : Fin n → L) : (tr fullCode (tr c p)).Realize x ↔ (tr c p).Realize x :=
      tr_iff (fullPresent B f) _ _ x (fun _ => rfl)
    constructor
    · intro H x hx
      exact (e x _).symm.trans ((H (f ∘ x) (fun j => ⟨x j,rfl⟩) ((d x).mpr hx)).trans (l _))
    · intro H y hy
      change ∀ j, ∃ x, f x = y j at hy
      choose x hx using hy
      rw [← show f ∘ x = y from funext hx,d,e,l]
      exact H x
  simp_rw [step]
  constructor
  · intro E n p y
    choose x hx using fun j => a.onto (y j)
    have hr (j) : R (fun _ => x j 0) (y j) := by
      rw [show (fun _ : Fin 1 => x j 0) = x j from funext fun k => congrArg (x j) (Subsingleton.elim _ _)]
      exact hx j
    exact (tr_iff a p _ y hr).symm.trans ((E n p _ (fun j => ⟨_,hr j⟩)).trans
      (tr_iff b p _ (m ∘ y) (fun j => hm _ _ (hr j))))
  · intro E n p x hx
    choose y hy using hx
    exact (tr_iff a p x y hy).trans ((E n p y).trans
      (tr_iff b p (f ∘ x) (m ∘ y) (fun j => hm _ _ (hy j))).symm)

private lemma sides_iff (h : Valued.IsValuedEmbedding A B f) :
    letI := pairModel B f
    Sides h ↔ (∀ n (p : orderedGroup.Formula (Fin n)), L ⊨ agreement Atoms.gc p) ∧
      (∀ n (p : pureRing.Formula (Fin n)), L ⊨ agreement Atoms.rc p) := by
  letI := pairModel B f
  letI := orderedModel (Valued.Gamma A)
  letI := orderedModel (Valued.Gamma B)
  letI := pureModel (Valued.Residue A)
  letI := pureModel (Valued.Residue B)
  obtain ⟨_,_,_,_,_,_,hv,hr⟩ := Valued.side_embeddings h
  symm
  refine and_congr (agreement_iff h (Atoms.gammaCode A) (Atoms.gammaCode B)
    (Valued.valueMap h) ?_) (agreement_iff h (Atoms.residueCode A) (Atoms.residueCode B)
    (Valued.residueMap h) ?_)
  · intro x a ha
    unfold gammaRep at *
    rw [Function.comp_apply,← hv,ha]
    rfl
  · intro x a ha
    exact ⟨(h.mem_iff _).mp ha.1,(hr _).symm.trans (congrArg _ ha.2)⟩

private def forget : divLanguage →ᴸ pairLang where
  onFunction := fun {_} => id
  onRelation := fun {n} r => match n,r with
    | _, Binary.symbol => PairRel.div

private def closed : pairLang.Sentence :=
  let x : PT (Fin 2) := .var 0
  let y : PT (Fin 2) := .var 1
  let o : PT (Fin 2) := .func ringFunc.one Fin.elim0
  let z : PT (Fin 2) := .func ringFunc.zero Fin.elim0
  let xy : PT (Fin 2) := .func ringFunc.mul ![x,y]
  allOf (small z ⊓ (small o ⊓ (small x).imp
    (small (.func ringFunc.neg (fun _ => x)) ⊓
      ((small y).imp (small (.func ringFunc.add ![x,y]) ⊓ small xy) ⊓
        (xy.equal o).imp (small y)))))

private def Closed (P : Set L) :=
  0 ∈ P ∧ 1 ∈ P ∧ ∀ x y : L, x ∈ P →
    -x ∈ P ∧ (y ∈ P → x+y ∈ P ∧ x*y ∈ P) ∧ (x*y = 1 → y ∈ P)

private lemma closed_iff (P : Set L) [S : pairLang.Structure L]
    (hf : forget.reduct L = divStructure B)
    (hp : ∀ x : Fin 1 → L, S.RelMap PairRel.small x ↔ x 0 ∈ P) :
    L ⊨ closed ↔ Closed P := by
  have ef {n} (o : ringFunc n) (x : Fin n → L) :
      S.funMap o x = (divStructure B).funMap o x :=
    congrArg (fun s : divLanguage.Structure L => s.funMap o x) hf
  have hs (t : PT (Fin 2)) (a : Fin 2 → L) :
      (small t).Realize a ↔ t.realize a ∈ P := by
    change S.RelMap PairRel.small (fun _ => (t.relabel Sum.inl).realize (Sum.elim a default)) ↔ _
    rw [hp,Term.realize_relabel]
    rfl
  unfold closed
  dsimp only
  rw [allOf_iff]
  simp only [Formula.realize_inf,Formula.realize_imp,hs,Formula.realize_equal,
    Term.realize, Structure.funMap,ef]
  change (∀ a : Fin 2 → L, 0 ∈ P ∧ 1 ∈ P ∧ (a 0 ∈ P → -(a 0) ∈ P ∧
    (a 1 ∈ P → a 0 + a 1 ∈ P ∧ a 0 * a 1 ∈ P) ∧ (a 0 * a 1 = 1 → a 1 ∈ P))) ↔ _
  exact ⟨fun h => ⟨(h 0).1,(h 0).2.1,fun x y => (h ![x,y]).2.2⟩,
    fun h _ => ⟨h.1,h.2.1,h.2.2 _ _⟩⟩

private lemma pairClosed (B : ValuationSubring L) (f : K →+* L) :
    letI := pairModel B f
    L ⊨ closed := by
  letI := pairModel B f
  apply (closed_iff (B := B) (Set.range f) (by
    apply Structure.ext
    · rfl
    · funext n r
      change Binary n at r
      cases r
      rfl) (fun _ => Iff.rfl)).mpr
  refine ⟨⟨0,map_zero f⟩,⟨1,map_one f⟩,?_⟩
  rintro _ y ⟨a,rfl⟩
  refine ⟨⟨-a,map_neg f a⟩,?_,?_⟩
  · rintro ⟨b,rfl⟩
    exact ⟨⟨a+b,map_add f a b⟩,⟨a*b,map_mul f a b⟩⟩
  · intro e
    exact ⟨a⁻¹,(map_inv₀ f a).trans (inv_eq_of_mul_eq_one_right e)⟩

private lemma recoverPair (B : ValuationSubring L) (f : K →+* L)
    {F : Type v} [S : pairLang.Structure F]
    (e : letI := pairModel B f; L ↪ₑ[pairLang] F) :
    ∃ (_ : Field F) (D : ValuationSubring F) (E : Subfield F), S = pairModel D E.subtype := by
  letI := pairModel B f
  letI := divStructure B
  letI := forget.reduct F
  haveI : forget.IsExpansionOn L := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro n r x
    change Binary n at r
    cases r
    rfl
  have hv : F ⊨ Axioms.vf := by
    rw [Theory.model_iff]
    intro p hp
    apply (forget.realize_onSentence F p).mp
    apply (e.map_sentence _).mp
    exact (forget.realize_onSentence L p).mpr ((Axioms.canonicalField B).realize_of_mem p hp)
  obtain ⟨H,D,hD⟩ := Axioms.vf_iff.mp hv
  let P : Set F := {x | S.RelMap PairRel.small (fun _ => x)}
  have hp (x : Fin 1 → F) : S.RelMap PairRel.small x ↔ x 0 ∈ P := by
    change _ ↔ S.RelMap PairRel.small (fun _ => x 0)
    rw [show (fun _ : Fin 1 => x 0) = x from funext fun i => congrArg x (Subsingleton.elim _ _)]
  have hc := (closed_iff P hD hp).mp ((e.map_sentence closed).mp (pairClosed B f))
  let E : Subfield F := {
    carrier := P
    zero_mem' := hc.1
    one_mem' := hc.2.1
    add_mem' := fun {x y} hx hy => ((hc.2.2 x y hx).2.1 hy).1
    mul_mem' := fun {x y} hx hy => ((hc.2.2 x y hx).2.1 hy).2
    neg_mem' := fun {x} hx => (hc.2.2 x x hx).1
    inv_mem' := by
      intro x hx
      by_cases h : x = 0
      · rw [h,inv_zero]; exact hc.1
      exact (hc.2.2 x _ hx).2.2 (mul_inv_cancel₀ h) }
  refine ⟨H,D,E,?_⟩
  apply Structure.ext
  · exact congrArg (fun s : divLanguage.Structure F => @Structure.funMap _ _ s) hD
  · funext n r x
    change PairRel n at r
    cases r with
    | div => exact congrArg (fun s : divLanguage.Structure F => s.RelMap Binary.symbol x) hD
    | small =>
      apply propext
      refine (hp x).trans ?_
      change x 0 ∈ E ↔ ∃ a : E, (a : F) = x 0
      exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨a,h⟩ => h ▸ a.property⟩

private lemma finishPair (h : Valued.IsValuedEmbedding A B f) (hs : Sides h)
    {F : Type v} [Field F] (D : ValuationSubring F) (E : Subfield F)
    (e : letI := pairModel B f; letI := pairModel D E.subtype; L ↪ₑ[pairLang] F)
    (s : letI := pairModel D E.subtype
         IsSaturated pairLang F (ℵ_ 1 : Cardinal.{0})) :
    let g := E.subtype
    let C := D.comap g
    ∃ (i : K →+* E) (j : L →+* F) (k : Valued.IsValuedEmbedding C D g),
      letI := pairModel B f
      letI := pairModel D g
      Preserves pairLang j ∧
      Specs.JointFoundations.FND03.IsSaturated_value pairLang F (ℵ_ 1 : Cardinal.{0}) ∧
      g.comp i = j.comp f ∧ Elementary A C i ∧ Elementary B D j ∧
      Sat C ∧ Sat D ∧ Sides k ∧
      ∃ (c : Angular C) (d : Angular D), ∀ x, d.val (g x) = Valued.residueMap k (c.val x) := by
  let g := E.subtype
  let C := D.comap g
  letI := pairModel B f
  letI := pairModel D g
  letI := divStructure A
  letI := divStructure B
  letI := divStructure C
  letI := divStructure D
  let j : L →+* F := {
    toFun := e
    map_zero' := e.map_fun ringFunc.zero Fin.elim0
    map_one' := e.map_fun ringFunc.one Fin.elim0
    map_mul' := fun x y => e.map_fun ringFunc.mul ![x,y]
    map_add' := fun x y => e.map_fun ringFunc.add ![x,y] }
  have hj : Valued.IsValuedEmbedding B D j :=
    fun x y => (e.map_rel PairRel.div ![x,y]).symm
  have k : Valued.IsValuedEmbedding C D g := Valued.extends_iff_comap.mpr rfl
  let i : K →+* E := (j.comp f).codRestrict E (by
    intro x
    have hm : j (f x) ∈ Set.range g :=
      (e.map_rel PairRel.small (fun _ => f x)).mpr ⟨x,rfl⟩
    obtain ⟨a,ha⟩ := hm
    exact show j (f x) ∈ E from ha ▸ a.property)
  have hi : Valued.IsValuedEmbedding A C i := fun x y =>
    (h x y).trans ((hj _ _).trans (k (i x) (i y)).symm)
  have hj' : Preserves pairLang j := fun _ p x => (e.map_formula p x).symm
  have sc : Sat C := saturatedPresentation s (subPresent k)
  have sd : Sat D := saturatedPresentation s (fullPresent D g)
  have sk : Sides k := by
    obtain ⟨hg,hr⟩ := (sides_iff h).mp hs
    exact (sides_iff k).mpr ⟨fun n p => (e.map_sentence _).mp (hg n p),
      fun n p => (e.map_sentence _).mp (hr n p)⟩
  obtain ⟨r,c,hc⟩ := single C sc
  obtain ⟨_,d,_,_,hd⟩ := compatible k sk sd r c hc
  refine ⟨i,j,k,hj',s,rfl,⟨hi,?_⟩,⟨hj,?_⟩,sc,sd,sk,c,d,hd⟩
  · exact sideMap (subPresent h) (subPresent k) hj' i (fun _ _ ha => congrArg j ha)
  · exact sideMap (fullPresent B f) (fullPresent D g) hj' j (fun _ _ ha => congrArg j ha)

theorem pair : pairType.{u,v} := by
  intro K _ L _ A B f h hs
  letI := pairModel B f
  obtain ⟨F,S,_,⟨e⟩,s⟩ := saturatedExtension pairLang L (ℵ_ 1 : Cardinal.{0}) (aleph0_le_aleph _)
  obtain ⟨H,D,E,he⟩ := recoverPair B f e
  subst S
  obtain ⟨i,j,k,hk⟩ := finishPair h hs D E e s
  exact ⟨E,F,inferInstance,H,D.comap E.subtype,D,i,j,E.subtype,k,hk⟩

end JointFoundations.FND03.AngularRetraction
