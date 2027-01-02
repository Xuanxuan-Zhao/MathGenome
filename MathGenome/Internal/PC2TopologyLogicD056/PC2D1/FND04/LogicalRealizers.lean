import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.LogicalRealizers
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D01_02

namespace PC2D1.FND04.Realizability
open FirstOrder Arithmetic Deductions FOL Formula SubProof Function Kleene PairData Programs
local notation "Fm" => HA.Form []
local notation "Cx" => Context (lang []) true
local notation "Tr" => Tree (lang []) true
local notation "V" => Language.Term.var

private def unbindCode (z : Nat) : Nat → Fm → Fm
  | n, .equal h s t =>
    let f := fun k => if k = 2*n+1 then 2*z else k
    .equal h (s.relabel f) (t.relabel f)
  | _, .atom r _ => Fin.elim0 r.val
  | _, .bot => .bot
  | n, .imp A B => .imp (unbindCode z n A) (unbindCode z n B)
  | n, .conj A B => .conj (unbindCode z n A) (unbindCode z n B)
  | n, .disj A B => .disj (unbindCode z n A) (unbindCode z n B)
  | n, .all x A => .all x (unbindCode z (n+1) A)
  | n, .ex x A => .ex x (unbindCode z (n+1) A)

private theorem unbind (z : Nat) (A : Fm) (L : List Nat) :
    unbindCode z L.length (A.alphaCode (L++[z])) = A.alphaCode L := by
  induction A generalizing L with
  | atom r _ => exact Fin.elim0 r.val
  | equal h s t =>
    have eq : (fun k => if k = 2*L.length+1 then 2*z else k) ∘ leafCode (L++[z]) =
        leafCode L := by
      funext x
      by_cases hx : x ∈ L
      · have := List.idxOf_lt_length_iff.mpr hx
        simp [leafCode,hx,List.idxOf_append_of_mem hx]
        omega
      by_cases e : x = z
      · subst x
        simp [leafCode,hx,List.idxOf_append_of_notMem hx]
      simp [leafCode,hx,e]
      omega
    simp only [alphaCode,unbindCode,Language.Term.relabel_relabel,eq]
  | all x A ih | ex x A ih =>
    simp only [alphaCode,unbindCode]
    congr 1
    exact ih (x::L)
  | _ => simp_all only [alphaCode,unbindCode]

private theorem agree {A : Fm} {ρ η : Nat → Nat} {p e}
    (h : ∀ x ∈ A.fv, ρ x = η x) : realizes p ρ e A ↔ realizes p η e A := by
  simpa only [identity] using realizes_subst_of_agree p ρ η e A V h

private theorem eigenReal (A : Fm) (x z : Nat) (hz : z ∉ A.fv.erase x)
    (p : Bool) (ρ : Nat → Nat) (n e : Nat) :
    realizes p (update ρ z n) e (A.inst x (V z)) ↔ realizes p (update ρ x n) e A := by
  rw [substitution]
  apply agree
  intro y hy
  by_cases h : y = x
  · simp [h,value]
  have ne : y ≠ z := fun he => hz (he ▸ Finset.mem_erase.mpr ⟨h,hy⟩)
  simp [h,ne]

private theorem freshCommon {A B : Fm} {x y : Nat}
    (h : A.alphaCode [x] = B.alphaCode [y]) :
    ∃ z, z ∉ A.fv.erase x ∧ z ∉ B.fv.erase y ∧
      (A.inst x (V z)).Alpha (B.inst y (V z)) := by
  let S := A.fv ∪ B.fv
  let z := S.sup id + 1
  have hz : z ∉ S := fun e => Nat.not_succ_le_self _ (Finset.le_sup (f := id) e)
  have l : z ∉ A.fv.erase x := fun e => hz (Finset.mem_union_left _ (Finset.mem_of_mem_erase e))
  have r : z ∉ B.fv.erase y := fun e => hz (Finset.mem_union_right _ (Finset.mem_of_mem_erase e))
  have u := (SubProof.rename A x z l).1
  have v := (SubProof.rename B y z r).1
  simp only [Alpha,alphaCode,Formula.all.injEq] at u v
  refine ⟨z,l,r,?_⟩
  unfold Alpha
  rw [← unbind z _ [], ← unbind z (B.inst y (V z)) [] ]
  simp only [List.nil_append,← u.2,h,v.2]

private theorem haAlpha {A B : Fm} (h : A.Alpha B) (ρ : Nat → Nat) :
    HA.HA ∅ (instanceAt ρ A) → HA.HA ∅ (instanceAt ρ B) := by
  rintro ⟨Γ,g,⟨⟨d,l,t⟩⟩⟩
  exact ⟨Γ,g,⟨⟨d,l,.alpha t (congruence _ _ _ _ h (fun _ _ => rfl))⟩⟩⟩

private theorem alphaReal (p : Bool) (k : Nat) (A B : Fm) (ρ : Nat → Nat) (e : Nat)
    (hk : A.rank < k) (h : A.Alpha B) :
    realizes p ρ e A ↔ realizes p ρ e B := by
  induction k generalizing A B ρ e with
  | zero => omega
  | succ k ih =>
    have he : HA.HA ∅ (instanceAt ρ A) ↔ HA.HA ∅ (instanceAt ρ B) :=
      ⟨haAlpha h ρ,haAlpha (Eq.symm h) ρ⟩
    rw [realizes.eq_def p ρ e A,realizes.eq_def p ρ e B,he]
    apply and_congr_right
    intro dummy
    clear dummy he
    cases A <;> cases B <;> simp only [Alpha,alphaCode,Formula.rank] at h hk <;> try contradiction
    case atom.atom r _ _ _ _ => exact Fin.elim0 r.val
    case equal.equal a b c d =>
      have I : Injective (Language.Term.relabel (L := lang []) (leafCode [])) := by
        intro s t eq
        have q := congrArg (Language.Term.relabel (fun n : Nat => n / 2)) eq
        have f : (fun n : Nat => n / 2) ∘ leafCode [] = id := by funext n; simp [leafCode]
        simpa only [Language.Term.relabel_relabel,f,Language.Term.relabel_id] using q
      simp only [Formula.equal.injEq] at h
      rw [I h.1,I h.2]
    case bot.bot => rfl
    case conj.conj a b c d | disj.disj a b c d | imp.imp a b c d =>
      simp only [Formula.conj.injEq,Formula.disj.injEq,Formula.imp.injEq] at h
      have l := fun w => ih a c ρ w (by omega) h.1
      have r := fun w => ih b d ρ w (by omega) h.2
      simp only [l,r]
    case all.all x a y b | ex.ex x a y b =>
      simp only [Formula.all.injEq,Formula.ex.injEq] at h
      obtain ⟨z,l,r,g⟩ := freshCommon h.2
      have u (n w : Nat) : realizes p (update ρ x n) w a ↔ realizes p (update ρ y n) w b := by
        rw [← eigenReal a x z l, ← eigenReal b y z r]
        exact ih _ _ _ _ (by rw [inst,SubProof.rank]; omega) g
      simp only [u]

private def AxCtx (Γ : Cx) := ∀ h ∈ Γ, h.2 ∈ HA.axioms [] ∪ (∅ : Set Fm)

/-- Discharge the first label and move the support of its proof above
all current labels. The suffix contains only arithmetic axioms. -/
private theorem closeProof (Γ : Cx) {A : Fm}
    (allPr : ∀ h ∈ Γ, HA.HA ∅ h.2) (Δ : Cx) (ax : AxCtx Δ)
    (d : Tr) (t : Typed false (Γ ++ Δ) d A) : HA.HA ∅ A := by
  induction Γ generalizing Δ d with
  | nil => exact ⟨Δ,ax,⟨⟨d,t⟩⟩⟩
  | cons h Γ ih =>
    obtain ⟨i,B⟩ := h
    obtain ⟨Θ,v,⟨⟨q,hq⟩⟩⟩ := allPr _ (.head _)
    let L := ((Γ ++ Δ).map Prod.fst)
    let n := L.toFinset.sup id + 1
    let g := fun j : Nat => n+j
    let R : Cx := Θ.map fun a => (g a.1,a.2)
    have dt : Distinct (Γ ++ (Δ ++ R)) := by
      unfold Distinct
      rw [← List.append_assoc,List.map_append]
      apply List.nodup_append.mpr
      have eq : R.map Prod.fst = (Θ.map Prod.fst).map g := by simp [R,Function.comp_def]
      rw [eq]
      refine ⟨(List.nodup_cons.mp t.1).2,hq.1.map (by unfold g; intro a b; exact Nat.add_left_cancel),?_⟩
      intro a ha b hb
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
      have lt : a < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) (List.mem_toFinset.mpr ha))
      unfold g
      omega
    obtain ⟨_,_,r,hr⟩ := Insertion.insertion t (i := i) (A := B) (.head _) hq dt id g
      (by
        intro j C hj ne
        rcases List.mem_cons.mp hj with e | e
        · exact (ne (Prod.mk.inj e).1).elim
        rw [← List.append_assoc]
        exact List.mem_append_left _ e)
      (fun j C hj => List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_,hj,rfl⟩))) 0
    refine ih (fun _ u => allPr _ (.tail _ u)) (Δ ++ R) ?_ _ (hr r le_rfl)
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact ax _ h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact v b hb

private abbrev EnvOK (ρ : Nat → Nat → Nat) := ∀ x, Computable fun u => ρ u x
private abbrev Inputs (Γ : Cx) (ρ : Nat → Nat → Nat) (G : Bool → Nat → Prop) :=
  ∀ h ∈ Γ, Uniform ρ G h.2

variable {Γ : Cx} {d : Tr} {A B C : Fm} {ρ : Nat → Nat → Nat} {G : Bool → Nat → Prop}

private theorem proofAt (t : Typed false Γ d A) (env : Inputs Γ ρ G)
    {p u} (hu : G p u) (hp : p = true) : HA.HA ∅ (instanceAt (ρ u) A) := by
  obtain ⟨_,_,q⟩ := Insertion.parameters t (fun x => numeral (ρ u x)) 0
  apply closeProof _ _ [] (by simp [AxCtx]) _ (by rw [List.append_nil]; exact q)
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,f⟩ := env b hb
  obtain ⟨v,_,r⟩ := f p u hu
  rw [realizes.eq_def] at r
  exact r.1 hp

private theorem evalComp (h : EnvOK ρ) (t : Tm []) :
    Computable fun u => value (ρ u) t := by
  induction t with
  | var x => exact h x
  | @func n f ts ih =>
    change Op n at f
    cases f with
    | zero => exact Computable.const 0
    | succ => exact Primrec.succ.to_comp.comp (ih 0)
    | add => exact Primrec.nat_add.to_comp.comp (ih 0) (ih 1)
    | mul => exact Primrec.nat_mul.to_comp.comp (ih 0) (ih 1)

private theorem total {f : Nat → Nat} (hf : Computable f)
    (h : ∀ p u, G p u → realizes p (ρ u) (f u) A) : Uniform ρ G A := by
  obtain ⟨e,he⟩ := totalCode hf
  exact ⟨e,fun p u hu => ⟨_,by rw [he]; exact Part.mem_some _,h p u hu⟩⟩

private def liftEnv (ρ : Nat → Nat → Nat) (w : Nat) := ρ (fstT w)
private def extendG (ρ : Nat → Nat → Nat) (G : Bool → Nat → Prop) (A : Fm)
    (p : Bool) (w : Nat) := G p (fstT w) ∧ realizes p (ρ (fstT w)) (sndT w) A

private theorem pull (env : Inputs Γ ρ G) {H : Bool → Nat → Prop}
    (h : ∀ p w, H p w → G p (fstT w)) : Inputs Γ (liftEnv ρ) H := by
  intro j hj
  obtain ⟨e,he⟩ := env j hj
  obtain ⟨r,hr⟩ := (representation _).mp
    ((show Partrec₂ app from universal).comp (Computable.const e) Pair.fstT_pr.to_comp)
  exact ⟨r,fun p w hw => by rw [hr]; exact he p _ (h p w hw)⟩

private theorem push (env : Inputs Γ ρ G) (i : Nat) (A : Fm) :
    Inputs ((i,A)::Γ) (liftEnv ρ) (extendG ρ G A) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | h
  · exact total Pair.sndT_pr.to_comp (fun _ _ u => u.2)
  exact pull env (fun _ _ u => u.1) _ h

private theorem bindMajor (m : Uniform ρ G A)
    (k : Uniform (liftEnv ρ) (extendG ρ G A) B) : Uniform ρ G B := by
  obtain ⟨d,hd⟩ := m
  obtain ⟨e,he⟩ := k
  obtain ⟨i,hi⟩ := totalCode (Computable.id (α := Nat))
  obtain ⟨b,_,hb⟩ := pairing
  obtain ⟨c,_,hc⟩ := Programs.composition
  refine ⟨c e (b i d),?_⟩
  intro p u hu
  obtain ⟨v,hv,r⟩ := hd p u hu
  obtain ⟨y,hy,s⟩ := he p (pairT u v) (by
    simp only [extendG,(Pair.projections _ _).1,(Pair.projections _ _).2]
    exact ⟨hu,r⟩)
  refine ⟨y,?_,by simpa only [liftEnv,(Pair.projections _ _).1] using s⟩
  rw [hc,hb,hi]
  exact Part.mem_bind_iff.mpr ⟨_,Part.mem_bind_iff.mpr ⟨_,Part.mem_some _,
    Part.mem_bind_iff.mpr ⟨_,hv,Part.mem_some _⟩⟩,hy⟩

private theorem mapMajor (m : Uniform ρ G A) {f : Nat → Nat → Nat}
    (hf : Computable₂ f) (h : ∀ p u v, G p u → realizes p (ρ u) v A →
      realizes p (ρ u) (f u v) B) : Uniform ρ G B :=
  bindMajor m (total (hf.comp Pair.fstT_pr.to_comp Pair.sndT_pr.to_comp)
    (fun p _ hw => h p _ _ hw.1 hw.2))

private def shiftEnv (ρ : Nat → Nat → Nat) (a : Nat) (f : Nat → Nat) (w : Nat) :=
  update (ρ (fstT w)) a (f w)

private theorem shiftOK (h : EnvOK ρ) (a : Nat) {f : Nat → Nat} (hf : Computable f) :
    EnvOK (shiftEnv ρ a f) := by
  intro x
  by_cases e : x = a
  · simpa [shiftEnv,e] using hf
  simpa [shiftEnv,e] using (h x).comp Pair.fstT_pr.to_comp

private theorem shiftInputs (env : Inputs Γ ρ G) {a : Nat} (fresh : Fresh a Γ)
    (f : Nat → Nat) {H : Bool → Nat → Prop} (h : ∀ p w, H p w → G p (fstT w)) :
    Inputs Γ (shiftEnv ρ a f) H := by
  intro j hj
  obtain ⟨e,he⟩ := pull env h j hj
  refine ⟨e,?_⟩
  intro p w hw
  obtain ⟨v,hv,r⟩ := he p w hw
  exact ⟨v,hv,(agree (fun x hx => update_of_ne
    (show x ≠ a from fun ex => fresh j hj (ex ▸ hx)) _ _)).mpr r⟩

private theorem casesReal (m : Uniform ρ G (.disj A B))
    (l : Uniform (liftEnv ρ) (extendG ρ G A) C)
    (r : Uniform (liftEnv ρ) (extendG ρ G B) C) : Uniform ρ G C := by
  apply bindMajor m
  obtain ⟨t,ht⟩ := totalCode (Pair.fstT_pr.comp Pair.sndT_pr).to_comp
  obtain ⟨b,_,hb⟩ := branching
  have adapt (D : Fm) (s : Uniform (liftEnv ρ) (extendG ρ G D) C) :
      ∃ e, ∀ p w, G p (fstT w) → realizes p (ρ (fstT w)) (sndT (sndT w)) D →
        ∃ y ∈ app e w, realizes p (liftEnv ρ w) y C := by
    obtain ⟨e,he⟩ := s
    obtain ⟨i,hi⟩ := totalCode (Pair.pairT_pr.comp Pair.fstT_pr
      (Pair.sndT_pr.comp Pair.sndT_pr)).to_comp
    obtain ⟨c,_,hc⟩ := Programs.composition
    refine ⟨c e i,?_⟩
    intro p w hw h
    obtain ⟨v,hv,q⟩ := he p (pairT (fstT w) (sndT (sndT w))) (by
      simp only [extendG,(Pair.projections _ _).1,(Pair.projections _ _).2]
      exact ⟨hw,h⟩)
    rw [hc,hi]
    exact ⟨v,Part.mem_bind_iff.mpr ⟨_,Part.mem_some _,hv⟩,
      by simpa only [liftEnv,(Pair.projections _ _).1] using q⟩
  obtain ⟨i,hi⟩ := adapt A l
  obtain ⟨j,hj⟩ := adapt B r
  refine ⟨b (t,i,j),?_⟩
  rintro p w ⟨hw,h⟩
  rw [hb,ht,Part.bind_some]
  rw [realizes.eq_def] at h
  rcases h.2 with ⟨e,q⟩ | ⟨e,q⟩
  · rw [ite_eq_left e]
    exact hi p w hw q
  · rw [ite_eq_right (by omega)]
    exact hj p w hw q

private theorem applyReal (m : Uniform ρ G A) {f : Bool → Nat → Nat → Prop}
    (a : ∃ e, ∀ p u, G p u → ∃ v ∈ app e u, f p u v)
    (h : ∀ p u v w, G p u → realizes p (ρ u) v A → f p u w →
      ∃ y ∈ app v w, realizes p (ρ u) y B) : Uniform ρ G B := by
  obtain ⟨d,hd⟩ := m
  obtain ⟨e,he⟩ := a
  obtain ⟨c,_,hc⟩ := application
  refine ⟨c d e,?_⟩
  intro p u hu
  obtain ⟨v,hv,r⟩ := hd p u hu
  obtain ⟨w,hw,s⟩ := he p u hu
  obtain ⟨y,hy,q⟩ := h p u v w hu r s
  rw [hc]
  exact ⟨y,Part.mem_bind_iff.mpr ⟨_,hv,Part.mem_bind_iff.mpr ⟨_,hw,hy⟩⟩,q⟩

private theorem compileTree (t : Checks false Γ d A) :
    Distinct Γ → ∀ ρ, EnvOK ρ → ∀ G, Inputs Γ ρ G → Uniform ρ G A := by
  induction t with
  | hyp h =>
    intro _ _ _ _ env
    exact env _ h
  | pair l r ih jh =>
    intro hd ρ h G env
    obtain ⟨i,hi⟩ := ih hd ρ h G env
    obtain ⟨j,hj⟩ := jh hd ρ h G env
    obtain ⟨c,_,hc⟩ := pairing
    refine ⟨c i j,?_⟩
    intro p u hu
    obtain ⟨v,hv,q⟩ := hi p u hu
    obtain ⟨w,hw,s⟩ := hj p u hu
    rw [hc]
    refine ⟨pairT v w,Part.mem_bind_iff.mpr ⟨_,hv,Part.mem_bind_iff.mpr
      ⟨_,hw,Part.mem_some _⟩⟩,?_⟩
    rw [realizes.eq_def]
    refine ⟨proofAt ⟨hd,.pair l r⟩ env hu,?_⟩
    simp only [(Pair.projections _ _).1,(Pair.projections _ _).2]
    exact ⟨q,s⟩
  | fst _ ih =>
    intro hd ρ h G env
    apply mapMajor (ih hd ρ h G env) (f := fun _ v => fstT v)
      (Pair.fstT_pr.to_comp.comp .snd)
    intro p u v _ r
    rw [realizes.eq_def] at r
    exact r.2.1
  | snd _ ih =>
    intro hd ρ h G env
    apply mapMajor (ih hd ρ h G env) (f := fun _ v => sndT v)
      (Pair.sndT_pr.to_comp.comp .snd)
    intro p u v _ r
    rw [realizes.eq_def] at r
    exact r.2.2
  | @inl Γ d A B l ih =>
    intro hd ρ h G env
    apply mapMajor (ih hd ρ h G env) (f := fun _ v => pairT 0 v)
      (Pair.pairT_pr.to_comp.comp (.const _) .snd)
    intro p u v hu r
    rw [realizes.eq_def]
    refine ⟨proofAt (A := .disj A B) ⟨hd,.inl l⟩ env hu,?_⟩
    simp only [(Pair.projections _ _).1,(Pair.projections _ _).2]
    exact Or.inl ⟨trivial,r⟩
  | @inr Γ d A B l ih =>
    intro hd ρ h G env
    apply mapMajor (ih hd ρ h G env) (f := fun _ v => pairT 1 v)
      (Pair.pairT_pr.to_comp.comp (.const _) .snd)
    intro p u v hu r
    rw [realizes.eq_def]
    refine ⟨proofAt (A := .disj A B) ⟨hd,.inr l⟩ env hu,?_⟩
    simp only [(Pair.projections _ _).1,(Pair.projections _ _).2]
    exact Or.inr ⟨trivial,r⟩
  | @split Γ d i l j r A B C _ hi _ hj _ ih jh kh =>
    intro hd ρ h G env
    have ok : EnvOK (liftEnv ρ) := fun x => (h x).comp Pair.fstT_pr.to_comp
    exact casesReal (ih hd ρ h G env)
      (jh (List.nodup_cons.mpr ⟨hi,hd⟩) _ ok _ (push env i A))
      (kh (List.nodup_cons.mpr ⟨hj,hd⟩) _ ok _ (push env j B))
  | @lam Γ i A d B hi t ih =>
    intro hd ρ h G env
    have ok : EnvOK (liftEnv ρ) := fun x => (h x).comp Pair.fstT_pr.to_comp
    obtain ⟨e,he⟩ := ih (List.nodup_cons.mpr ⟨hi,hd⟩) _ ok _ (push env i A)
    obtain ⟨s,hs,es⟩ := specialization
    apply total (hs.comp (.const e) Computable.id)
    intro p u hu
    rw [realizes.eq_def]
    refine ⟨proofAt ⟨hd,.lam hi t⟩ env hu,?_⟩
    intro v r
    rw [(es _ _ _).1]
    simpa only [id_eq,liftEnv,(Pair.projections _ _).1] using he p (pairT u v) (by
      simp only [extendG,(Pair.projections _ _).1,(Pair.projections _ _).2]
      exact ⟨hu,r⟩)
  | @app Γ d q A B _ _ ih jh =>
    intro hd ρ h G env
    apply applyReal (ih hd ρ h G env) (f := fun p u v => realizes p (ρ u) v A)
      (jh hd ρ h G env)
    intro p u v w _ r s
    rw [realizes.eq_def] at r
    exact r.2 w s
  | abort _ ih =>
    intro hd ρ h G env
    apply total (Computable.const 0)
    intro p u hu
    obtain ⟨_,f⟩ := ih hd ρ h G env
    obtain ⟨_,_,r⟩ := f p u hu
    rw [realizes.eq_def] at r
    exact False.elim r.2
  | @gen Γ x B a d ha hb t ih =>
    intro hd ρ h G env
    let H := fun (p : Bool) w => G p (fstT w)
    obtain ⟨e,he⟩ := ih hd _ (shiftOK h a Pair.sndT_pr.to_comp) H
      (shiftInputs env ha sndT (fun _ _ hw => hw))
    obtain ⟨s,hs,es⟩ := specialization
    apply total (hs.comp (.const e) Computable.id)
    intro p u hu
    rw [realizes.eq_def]
    refine ⟨proofAt ⟨hd,.gen ha hb t⟩ env hu,?_⟩
    intro n
    obtain ⟨v,hv,r⟩ := he p (pairT u n) (by simpa only [H,(Pair.projections _ _).1])
    simp only [shiftEnv,(Pair.projections _ _).1,(Pair.projections _ _).2] at r
    rw [(es _ _ _).1]
    exact ⟨v,hv,(eigenReal B x a hb p (ρ u) n v).mp r⟩
  | @spec Γ d x B t _ ih =>
    intro hd ρ h G env
    obtain ⟨i,hi⟩ := totalCode (evalComp h t)
    apply applyReal (ih hd ρ h G env) (f := fun _ u w => w = value (ρ u) t)
      ⟨i,fun _ u _ => ⟨_,by rw [hi]; exact Part.mem_some _,rfl⟩⟩
    rintro p u v _ _ r rfl
    rw [realizes.eq_def] at r
    obtain ⟨y,hy,q⟩ := r.2 (value (ρ u) t)
    exact ⟨y,hy,(substitution _ _ _ _ _ _).mpr q⟩
  | @pack Γ x B t d l ih =>
    intro hd ρ h G env
    apply mapMajor (ih hd ρ h G env) (f := fun u v => pairT (value (ρ u) t) v)
      (Pair.pairT_pr.to_comp.comp ((evalComp h t).comp .fst) .snd)
    intro p u v hu r
    rw [realizes.eq_def]
    refine ⟨proofAt (A := .ex x B) ⟨hd,.pack (t := t) l⟩ env hu,?_⟩
    simp only [(Pair.projections _ _).1,(Pair.projections _ _).2]
    exact (substitution _ _ _ _ _ _).mp r
  | @unpack Γ d x B a i q C _ ha hb hc hi _ ih jh =>
    intro hd ρ h G env
    apply bindMajor (ih hd ρ h G env)
    let H := extendG ρ G (.ex x B)
    let f := fun w => fstT (sndT w)
    have old : Inputs Γ (shiftEnv ρ a f) H :=
      shiftInputs env ha f (fun _ _ hw => hw.1)
    have new : Inputs ((i,B.inst x (V a))::Γ) (shiftEnv ρ a f) H := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | m
      · apply total (Pair.sndT_pr.comp Pair.sndT_pr).to_comp
        rintro p w ⟨_,r⟩
        rw [realizes.eq_def] at r
        exact (eigenReal B x a hb p (ρ (fstT w)) (f w) _).mpr r.2
      exact old _ m
    obtain ⟨e,he⟩ := jh (List.nodup_cons.mpr ⟨hi,hd⟩) _
      (shiftOK h a (Pair.fstT_pr.comp Pair.sndT_pr).to_comp) H new
    refine ⟨e,?_⟩
    intro p w hw
    obtain ⟨v,hv,r⟩ := he p w hw
    exact ⟨v,hv,(agree (fun z hz => update_of_ne
      (show z ≠ a from fun ez => hc (ez ▸ hz)) _ _)).mp r⟩
  | raa hk => contradiction
  | refl en t =>
    intro hd ρ _ G env
    apply total (Computable.const 0)
    intro p u hu
    rw [realizes.eq_def]
    exact ⟨proofAt ⟨hd,.refl en t⟩ env hu,rfl⟩
  | @replace Γ x B d q t s en _ _ ih jh =>
    intro hd ρ h G env
    obtain ⟨e,he⟩ := ih hd ρ h G env
    obtain ⟨i,hi⟩ := jh hd ρ h G env
    refine ⟨i,?_⟩
    intro p u hu
    obtain ⟨v,_,r⟩ := he p u hu
    obtain ⟨w,hw,l⟩ := hi p u hu
    rw [realizes.eq_def] at r
    exact ⟨w,hw,(replacement p (ρ u) w B x t s r.2).mp l⟩
  | @alpha Γ d A B _ eq ih =>
    intro hd ρ h G env
    obtain ⟨i,hi⟩ := ih hd ρ h G env
    refine ⟨i,?_⟩
    intro p u hu
    obtain ⟨w,hw,r⟩ := hi p u hu
    exact ⟨w,hw,(alphaReal p _ A B _ _ (Nat.lt_succ_self _) eq).mp r⟩

theorem logicalRealizers : LogicalRealizersExpected := by
  intro Γ d A t
  exact compileTree t.2 t.1

end PC2D1.FND04.Realizability
