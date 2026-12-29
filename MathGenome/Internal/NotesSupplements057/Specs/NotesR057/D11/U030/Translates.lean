import MathGenome.Internal.RealAnalysis.D11.Ch03.Vitali

/-! R057-D11-030. First-axis translates of the selector in the closed cube. -/
open Set D11.Ch03

namespace NotesR057.D11.U030

def cube (d : ℕ) : Set (Point d) :=
  closedBox (fun _ => 0) (fun _ => 1)

def selectorSet (d : ℕ) [NeZero d] (V : Set ℝ) : Set (Point d) :=
  {x ∈ cube d | x 0 ∈ V}

def shift (d : ℕ) [NeZero d] (q : Vitali.BoundedRational) : Point d :=
  WithLp.toLp 2 (fun j => if j = 0 then (q.val : ℝ) else 0)

def translated (d : ℕ) [NeZero d] (V : Set ℝ) (q : Vitali.BoundedRational) :
    Set (Point d) :=
  (fun x => shift d q + x) '' selectorSet d V

end NotesR057.D11.U030

namespace Specs.NotesR057.D11.U030
open _root_.NotesR057.D11.U030

def translates : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Set ℝ), Vitali.IsSelector V →
    Countable Vitali.BoundedRational ∧ Infinite Vitali.BoundedRational ∧
    (selectorSet d V).Nonempty ∧ selectorSet d V ⊆ cube d ∧
    Pairwise (fun q r => Disjoint (translated d V q) (translated d V r)) ∧
    cube d ⊆ ⋃ q, translated d V q ∧
    (⋃ q, translated d V q) ⊆ closedBox (fun _ => -1) (fun _ => 2)

end Specs.NotesR057.D11.U030
