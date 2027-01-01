import U68Cluster
import U68Request
import U68Defect

namespace Erdos366.Product
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

variable {T : ℝ} {Y : Type} {q : D → Y} {s : ℝ}
    {Q : ℝ → Read Z.series (fun _ => Env.atom I D)}

/-- One request, with all overlaps on a shared lift kept in one term. -/
theorem extend_request (ht : 0 ≤ T) (h : Request Z I D T Y q Q s) :
    ∃ R, Entry Z I D T Y q R ∧
      (Q 0).UB ⊥ (Asymptotic.const Z.U (I.mass * s)) ∧
      (R 0 T).UB (Q 0) (Asymptotic.const Z.U (I.mass * T * Real.log (Nat.card Y)) -
        Asymptotic.const Z.U (I.mass * s)) := by
  cases h with
  | tap q hs hst =>
    refine ⟨_,Entry.tap q,?_⟩
    simpa only [mul_assoc,add_zero] using tap_bounds Z I (fun _ => q) hs hst
  | jet ι σ hκ hJ hn hl hm hj hb hi hu he q w hw S o F ho hf hs hd =>
    refine ⟨_,Entry.jet ι σ hκ hJ hn hl hm hj hb hi hu he q w hw,?_⟩
    obtain ⟨⟨hQ,hPQ⟩,cl,ch⟩ :=
      cluster Z I ι σ hκ hJ hn hl hm hj hb hi hu ht he S o F ho hf hs hd
    have e := probe_bounds Z I _ _ w hPQ hQ
    rw [ch,cl,read_stack] at e
    exact e

end
end Erdos366.Product
