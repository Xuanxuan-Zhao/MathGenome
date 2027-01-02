import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RelativeMeager
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ConstrainedBaire
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_03

namespace PC2D1.FND06.RelativeMeager
open EffectiveBases SmoothEnvelope ConstrainedBaire FND05 SequenceTrees Lightface
open scoped Topology symmDiff
noncomputable section
set_option maxHeartbeats 1200000
variable {s : Set Baire} {z : Base} {E : Setoid (Point s)} {A B : Set (Point s)}

lemma interB {k} (hd : domain z s) {U V : Set (Power s k)}
    (u : basic z U) (v : basic z V) : basic z (U ∩ V) :=
  (EffectiveBases.topology z s hd k).2.2.1 _ _ u v

lemma projB {U : Set (Power s 2)} (i : Fin 2) (u : basic z U) :
    basic z ((fun v => coord v i) '' U) :=
  projectCoordinates (fun _ : Fin 1 => i) U u

lemma relates (t : Triple z E) (i : Fin 2) :
    envelope z E (coord (t.val false) i) (t.val true) := by
  have e : atSlot t.val ⟨true,(0 : Fin 1)⟩ = t.val true :=
    funext fun j => congrArg (t.val true) (Subsingleton.elim (α := Fin 1) _ _)
  rw [← e]
  exact t.property ⟨false,i⟩ trivial ⟨true,(0 : Fin 1)⟩ trivial

def joinBlocks (v : Power s 2) (w : Point s) : Blocks s widths
  | false => v
  | true => w

lemma liftTriple (eq : Equivalence (envelope z E)) (v : Power s 2) (w : Point s)
    (i : Fin 2) (hv : v ∈ pairs (envelope z E)) (hw : envelope z E (coord v i) w) :
    joinBlocks v w ∈ constrained z E widths Set.univ := by
  have h (j : Fin 2) : envelope z E (coord v j) (coord v 0) := by
    fin_cases j
    · exact eq.refl _
    · exact eq.symm hv
  have g : ∀ a : Slot widths, envelope z E (atSlot (joinBlocks v w) a) (coord v 0) := by
    rintro ⟨(_|_),j⟩
    · exact h j
    · have e : atSlot (joinBlocks v w) ⟨true,j⟩ = w :=
        funext fun l => congrArg w (Subsingleton.elim _ _)
      rw [e]
      exact eq.trans (eq.symm hw) (h i)
  exact fun a _ b _ => eq.trans (g a) (eq.symm (g b))

lemma evalBlock (z : Base) (s : Set Baire) (b : Bool) :
    @Continuous _ _ (blockTopology z s widths) (tau z s (widths b))
      (fun x : Blocks s widths => x b) :=
  @continuous_apply Bool (fun i => Power s (widths i)) (fun i => tau z s (widths i)) b

lemma evalPair (z : Base) (s : Set Baire) :
    @Continuous _ (Power s 2) (blockTopology z s widths) (tau z s 2)
      (fun x : Blocks s widths => x false) := evalBlock z s false

lemma evalLast (z : Base) (s : Set Baire) :
    @Continuous _ (Point s) (blockTopology z s widths) (tau z s 1)
      (fun x : Blocks s widths => x true) := evalBlock z s true

lemma contCoord (hd : domain z s) (i : Fin 2) :
    @Continuous _ _ (tau z s 2) (tau z s 1) (fun v : Power s 2 => coord v i) := by
  let : TopologicalSpace (Power s 2) := tau z s 2
  exact continuous_generateFrom_iff.mpr fun _ h =>
    (EffectiveBases.topology z s hd 2).2.1.isOpen (coordinateBasic hd i h)

lemma openWindow (hd : domain z s) (ha : basic z A) (hb : basic z B) :
    letI : TopologicalSpace (Blocks s widths) := blockTopology z s widths
    IsOpen (window (z := z) (E := E) A B) := by
  let : TopologicalSpace (Blocks s widths) := blockTopology z s widths
  let : TopologicalSpace (Point s) := tau z s 1
  let : TopologicalSpace (Power s 2) := tau z s 2
  have t := (EffectiveBases.topology z s hd 1).2.1
  change IsOpen ({x : Triple z E | ∀ i, coord (x.val false) i ∈ A} ∩
    {x | x.val true ∈ B})
  rw [Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun i => (t.isOpen ha).preimage
    ((contCoord hd i).comp ((evalPair z s).comp continuous_subtype_val))).inter
    ((t.isOpen hb).preimage ((evalLast z s).comp continuous_subtype_val))

theorem projections : Expected.projections := by
  intro s z E hs hd he A B ha hb i
  obtain ⟨eq,_⟩ := smooth z E hs hd he
  let : TopologicalSpace (Point s) := tau z s 1
  let : TopologicalSpace (Power s 2) := tau z s 2
  let : TopologicalSpace (Blocks s widths) := blockTopology z s widths
  let W := window (z := z) (E := E) A B
  let f : W → ↥(rect z E A B) := fun t =>
    ⟨project i t.val, relates t.val i,t.property.1 i,t.property.2⟩
  refine ⟨f,fun _ => rfl,?_,?_,?_⟩
  · have c : Continuous (fun t : W => t.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (((contCoord hd i).comp ((evalPair z s).comp c)).prodMk
      ((evalLast z s).comp c)).subtype_mk _
  · intro U hu
    have op := (openWindow (E := E) hd ha hb).isOpenMap_subtype_val U hu
    have du : SmoothEnvelope.effective z (Set.univ : Set (Point s)) := by
      unfold SmoothEnvelope.effective
      rw [Set.image_univ]
      exact hd 1
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨V,hV,sub⟩ := boxAt hd op t.val ⟨t,ht,rfl⟩ du
    let C := V false ∩ pairs (envelope z E)
    have hc : basic z C := interB hd (hV false).1 (SmoothEnvelope.analytic z E hd he)
    let D := (fun v => coord v i) '' C
    have b := (EffectiveBases.topology z s hd 1).2.1
    refine ⟨Subtype.val ⁻¹' (D ×ˢ V true),?_,
      ((b.isOpen (projB i hc)).prod (b.isOpen (hV true).1)).preimage continuous_subtype_val,
      ⟨⟨t.val.val false,⟨(hV false).2.1,
        t.val.property ⟨false,(0 : Fin 2)⟩ trivial ⟨false,(1 : Fin 2)⟩ trivial⟩,rfl⟩,(hV true).2.1⟩⟩
    rintro p ⟨⟨v,hv,e⟩,hw⟩
    have h : envelope z E (coord v i) p.val.2 := by change coord v i = p.val.1 at e; rw [e]; exact p.property.1
    let u : Triple z E := ⟨_,liftTriple eq v p.val.2 i hv.2 h⟩
    obtain ⟨a,ha,ea⟩ := sub u (by rintro (_|_); exact hv.1; exact hw)
    exact ⟨a,ha,Subtype.ext (show project i a.val = p.val by
      rw [ea]; exact Prod.ext e rfl)⟩
  · intro p
    let v := cat p.val.1 p.val.1
    have a (j : Fin 2) : coord v j = p.val.1 := by fin_cases j <;> simp [v]
    have h : v ∈ pairs (envelope z E) := by
      change envelope z E (coord v 0) (coord v 1)
      rw [a,a]; exact eq.refl _
    let u : Triple z E := ⟨_,liftTriple eq v p.val.2 i h (by rw [a]; exact p.property.1)⟩
    exact ⟨⟨u,fun j => (a j).symm ▸ p.property.2.1,p.property.2.2⟩,Subtype.ext (Prod.ext (a i) rfl)⟩

lemma fineEval (hd : domain z s) :
    @Continuous _ _ (tau z s 1) (inferInstance : TopologicalSpace s)
      (fun x : Point s => x 0) := by
  let : TopologicalSpace (Point s) := tau z s 1
  obtain ⟨F⟩ := fusion z hd 1
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro j
  apply continuous_def.mpr
  intro U _
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have r (n : ℕ) : ∃ a : F.State n, x ∈ F.region a := by
    induction n with
    | zero => exact ⟨F.start,by rw [F.initial]; trivial⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,_,hb,_⟩ := F.refineAt a _ (F.isBasic a) x ⟨ha,ha⟩
      exact ⟨b,hb⟩
  obtain ⟨a,ha⟩ := r (j+1)
  refine ⟨F.region a,?_,(EffectiveBases.topology z s hd 1).2.1.isOpen (F.isBasic a),ha⟩
  intro y hy
  change (y 0).val j ∈ U
  rw [F.small a y x hy ha 0 j (Nat.lt_succ_self j)]
  exact hx

lemma packedBorel (hd : domain z s) (he : basic z (pairs E.r))
    (hn : basic z (pairs E.r)ᶜ) : MeasurableSet (pack '' pairs E.r) := by
  have neg : Sigma11 z (C05_02.reals (pack '' pairs E.r)ᶜ) := by
    apply FastCodes.sigmaEq (C05_01.finite z _ _ hn (hd 2).2).2
    intro a x
    change (x 0 ∈ pack '' (pairs E.r)ᶜ ∨ x 0 ∉ Set.range (@pack s 2)) ↔
      x 0 ∉ pack '' pairs E.r
    constructor
    · rintro (⟨v,hv,e⟩|h) ⟨w,hw,g⟩
      · exact hv (inj (g.trans e.symm) ▸ hw)
      · exact h ⟨w,g⟩
    · intro h
      by_cases q : x 0 ∈ Set.range (@pack s 2)
      · obtain ⟨v,hv⟩ := q
        exact .inl ⟨v,fun g => h ⟨v,g,hv⟩,hv⟩
      · exact .inr q
  rw [BorelSpace.measurable_eq (α := Baire)]
  exact (D03_01.borelTest _).mpr ⟨ordinary he,ordinary neg⟩

lemma packPairContinuous (hd : domain z s) :
    letI : TopologicalSpace (Point s) := tau z s 1
    Continuous (fun p : Point s × Point s => pack (cat p.1 p.2)) := by
  have c := cont (s := s) (k := 2)
  let : TopologicalSpace (Point s) := tau z s 1
  apply c.comp (f := fun p : Point s × Point s => cat p.1 p.2)
  apply continuous_pi
  intro i
  fin_cases i
  · exact (fineEval hd).comp continuous_fst
  · exact (fineEval hd).comp continuous_snd

lemma bp (hd : domain z s) (he : basic z (pairs E.r)) (hn : basic z (pairs E.r)ᶜ)
    (P : Set (Point s × Point s)) :
    letI : TopologicalSpace (Point s) := tau z s 1
    BaireMeasurableSet {p : P | E.r p.val.1 p.val.2} := by
  let : TopologicalSpace (Point s) := tau z s 1
  let := borel (↥P)
  let : BorelSpace (↥P) := ⟨rfl⟩
  have c : Continuous (fun p : P => pack (cat p.val.1 p.val.2)) :=
    (packPairContinuous hd).comp continuous_subtype_val
  have h := (packedBorel hd he hn).preimage c.measurable
  have e : (fun p : P => pack (cat p.val.1 p.val.2)) ⁻¹' (pack '' pairs E.r) =
      {p : P | E.r p.val.1 p.val.2} := by
    ext p
    change pack (cat p.val.1 p.val.2) ∈ pack '' pairs E.r ↔ _
    constructor
    · rintro ⟨v,hv,eq⟩
      rw [inj eq] at hv
      simpa [pairs] using hv
    · intro hp
      exact ⟨_,by simpa [pairs] using hp,rfl⟩
  rw [e] at h
  exact h.baireMeasurableSet

lemma subF (hd : domain z s) {x y : Point s} (h : E.r x y) : envelope z E x y :=
  (rectangles hd x y).mpr fun _ _ _ _ hx hy => ⟨x,hx,y,hy,h⟩

lemma restrictBasic (hd : domain z s) (ha : basic z A) (hb : basic z B)
    {R : Point s → Point s → Prop} (hr : basic z (pairs R)) :
    basic z {x | x ∈ A ∧ ∃ y ∈ B, R x y} := by
  have g := projB 0 (interB hd (coordinateBasic hd 0 ha)
    (interB hd (coordinateBasic hd 1 hb) hr))
  convert g using 1
  ext x
  constructor
  · rintro ⟨hx,y,hy,h⟩
    refine ⟨cat x y,⟨?_,?_,?_⟩,leftCat x y⟩
    · change coord (cat x y) 0 ∈ A
      simpa using hx
    · change coord (cat x y) 1 ∈ B
      simpa using hy
    · simpa [pairs] using h
  · rintro ⟨v,⟨a,b,c⟩,rfl⟩
    exact ⟨a,coord v 1,b,c⟩

lemma diffBasic (hd : domain z s) (he : basic z (pairs E.r)) (hn : basic z (pairs E.r)ᶜ) :
    basic z (pairs (fun x y => envelope z E x y ∧ ¬ E.r x y)) :=
  interB hd (SmoothEnvelope.analytic z E hd he) hn

lemma saturation (hd : domain z s) (he : basic z (pairs E.r)) (hn : basic z (pairs E.r)ᶜ)
    (eq : Equivalence (envelope z E)) (ha : basic z A) (aZ : A ⊆ bad z E) (ne : A.Nonempty)
    (collapse : ∀ x ∈ A, ∀ y ∈ A, envelope z E x y → E.r x y) : False := by
  let H := sat E A
  have hH : basic z H := satBasic he ha
  have ch : ∀ x ∈ H, ∀ y ∈ H, envelope z E x y → E.r x y := by
    rintro x ⟨u,hu,ux⟩ y ⟨v,hv,vy⟩ xy
    have uv := eq.trans (subF hd ux) (eq.trans xy (eq.symm (subF hd vy)))
    exact E.trans (E.symm ux) (E.trans (collapse u hu v hv uv) vy)
  let D := {x | x ∈ (Set.univ : Set (Point s)) ∧ ∃ y ∈ H, envelope z E x y ∧ ¬ E.r x y}
  have d : basic z D := restrictBasic hd (univBasic hd) hH (diffBasic hd he hn)
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb,nb⟩ := aZ ha
  have ah : a ∈ H := ⟨a,ha,E.refl a⟩
  have bd : b ∈ D := ⟨trivial,a,ah,eq.symm hb,fun e => nb (E.symm e)⟩
  obtain ⟨u,⟨_,v,hv,f,n⟩,w,⟨t,ht,tw⟩,e⟩ :=
    (rectangles hd b a).mp (eq.symm hb) D H d hH bd ah
  exact n (ch u ⟨t,ht,E.trans tw (E.symm e)⟩ v hv f)

lemma collapseTriple (hs : IsClosed s) (hd : domain z s) (he : basic z (pairs E.r))
    (hn : basic z (pairs E.r)ᶜ) (ha : basic z A) (hb : basic z B)
    (m : letI : TopologicalSpace (Point s) := tau z s 1
         IsMeagre {p : ↥(rect z E A B) | ¬ E.r p.val.1 p.val.2}) :
    ∀ t : ↥(window (z := z) (E := E) A B), t.val.val false ∈ pairs E.r := by
  let : TopologicalSpace (Point s) := tau z s 1
  let : TopologicalSpace (Power s 2) := tau z s 2
  let : TopologicalSpace (Blocks s widths) := blockTopology z s widths
  let W := window (z := z) (E := E) A B
  have : BaireSpace (Triple z E) := baire z E hd he widths Set.univ
  have : BaireSpace (↥W) := (openWindow hd ha hb).baireSpace
  have small (i : Fin 2) :
      IsMeagre {t : W | ¬ E.r (project i t.val).1 (project i t.val).2} := by
    obtain ⟨f,hf,c,o,_⟩ := projections z E hs hd he A B ha hb i
    apply (m.preimage_of_isOpenMap c o).mono
    intro t h
    change ¬ E.r (f t).val.1 (f t).val.2
    rw [hf]; exact h
  have c : @Continuous W (Power s 2) _ (tau z s 2) (fun t : W => (t.val.val false : Power s 2)) :=
    (evalPair z s).comp (continuous_subtype_val.comp continuous_subtype_val)
  have o := ((EffectiveBases.topology z s hd 2).2.1.isOpen hn).preimage c
  intro t
  by_contra n
  apply not_isMeagre_of_isOpen o ⟨t,n⟩
  apply ((small 0).union (small 1)).mono
  intro u h
  by_cases e : E.r (coord (u.val.val false) 0) (u.val.val true)
  · exact .inr (fun e' => h (E.trans e (E.symm e')))
  · exact .inl e

lemma includeOpen {X : Type} [TopologicalSpace X] {P Q O : Set X}
    (h : Q ⊆ P) (ho : IsOpen O) (sub : O ∩ P ⊆ Q) (le : Q ⊆ O) :
    IsOpenMap (fun q : Q => (⟨q.val,h q.property⟩ : P)) := by
  rintro _ ⟨V,hv,rfl⟩
  refine ⟨V ∩ O,hv.inter ho,?_⟩
  ext p
  constructor
  · rintro ⟨v,o⟩
    exact ⟨⟨p.val,sub ⟨o,p.property⟩⟩,v,rfl⟩
  · rintro ⟨q,v,rfl⟩
    exact ⟨v,le q.property⟩

lemma impossible (hs : IsClosed s) (hd : domain z s) (he : basic z (pairs E.r))
    (hn : basic z (pairs E.r)ᶜ) (ha : basic z A) (hb : basic z B)
    (az : A ⊆ bad z E) (ne : (rect z E A B).Nonempty)
    (m : letI : TopologicalSpace (Point s) := tau z s 1
         IsMeagre {p : ↥(rect z E A B) | ¬ E.r p.val.1 p.val.2}) : False := by
  obtain ⟨eq,_⟩ := smooth z E hs hd he
  have g := collapseTriple hs hd he hn ha hb m
  obtain ⟨p,f,a,b⟩ := ne
  apply saturation hd he hn eq (restrictBasic hd ha hb (SmoothEnvelope.analytic z E hd he))
    (fun _ h => az h.1) ⟨p.1,a,p.2,b,f⟩
  rintro x ⟨hx,w,hw,xw⟩ y ⟨hy,_⟩ xy
  let t : Triple z E := ⟨_,liftTriple eq (cat x y) w 0
    (by simpa [pairs] using xy) (by simpa using xw)⟩
  have tw : t ∈ window A B := by
    refine ⟨?_,hw⟩
    intro i
    change coord (cat x y) i ∈ A
    fin_cases i
    · simpa using hx
    · simpa using hy
  have h : cat x y ∈ pairs E.r := g ⟨t,tw⟩
  simpa [pairs] using h

theorem relative : Expected.relative := by
  intro s z E hs hd he hn neq
  obtain ⟨eq,_⟩ := smooth z E hs hd he
  let Z := bad z E
  have bz : basic z Z := by
    simpa [Z,bad] using restrictBasic hd (univBasic hd) (univBasic hd) (diffBasic hd he hn)
  have step (x y : Point s) (h : envelope z E x y) (hx : x ∈ Z) : y ∈ Z := by
    by_cases e : E.r x y
    · obtain ⟨w,f,n⟩ := hx
      exact ⟨w,eq.trans (eq.symm h) f,fun g => n (E.trans e g)⟩
    · exact ⟨x,eq.symm h,fun g => e (E.symm g)⟩
  refine ⟨?_,bz,fun x y f => ⟨step x y f,step y x (eq.symm f)⟩,?_⟩
  · by_contra n
    apply neq
    funext x y
    exact propext ⟨fun h => by
      by_contra g
      exact n ⟨x,y,h,g⟩,fun e => subF hd e⟩
  let : TopologicalSpace (Point s) := tau z s 1
  let P := rect z E Z Z
  let S := {p : P | E.r p.val.1 p.val.2}
  change IsMeagre S
  obtain ⟨U,ou,m⟩ := (CategoryInProduct.baireProperty S).mp (bp hd he hn P)
  by_contra n
  have ne : U.Nonempty := by
    by_contra e
    exact n (m.mono fun p h => .inl ⟨h,fun g => e ⟨p,g⟩⟩)
  obtain ⟨p,hp⟩ := ne
  obtain ⟨V,ov,rfl⟩ := ou
  have b := (EffectiveBases.topology z s hd 1).2.1
  obtain ⟨_,⟨A,ha,B,hb,rfl⟩,mem,sub⟩ :=
    (b.prod b).exists_subset_of_mem_open (show p.val ∈ V from hp) ov
  let Q := rect z E (A ∩ Z) (B ∩ Z)
  have h : Q ⊆ P := fun _ q => ⟨q.1,q.2.1.2,q.2.2.2⟩
  let f : Q → P := fun q => ⟨q.val,h q.property⟩
  have c : Continuous f := continuous_subtype_val.subtype_mk _
  have o : IsOpenMap f := includeOpen h ((b.isOpen ha).prod (b.isOpen hb))
    (fun _ q => ⟨q.2.1,⟨q.1.1,q.2.2.1⟩,q.1.2,q.2.2.2⟩)
    (fun _ q => ⟨q.2.1.1,q.2.2.1⟩)
  apply impossible hs hd he hn (interB hd ha bz) (interB hd hb bz) (fun _ g => g.2)
    ⟨p.val,p.property.1,⟨mem.1,p.property.2.1⟩,mem.2,p.property.2.2⟩
  exact (m.preimage_of_isOpenMap c o).mono fun q g =>
    .inr ⟨sub ⟨q.property.2.1.1,q.property.2.2.1⟩,g⟩

end
end PC2D1.FND06.RelativeMeager
